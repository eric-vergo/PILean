/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Raster.SvgRender

/-!
# Redrawing the part of a picture that changed

Two consecutive frames of an animation often differ in a small part of the page. `Redraw.render`
draws SVG nodes, and when it is given the nodes and the image of the frame before, it draws only
the rectangle of pixels that a changed node can reach and keeps the other pixels of that image.

## Why this gives the image of a full draw

A pixel of `Svg.rasterize` depends only on the shapes whose ink reaches it: the coverage of a
pixel is computed from the whole path (`coverage`, which clips to a rectangle only after it has
computed), a paint is a function of the pixel's place, and groups and clips act pixel by pixel.
So a pixel that no changed node reaches, neither as it was nor as it is, keeps its value, and a
pixel inside the rectangle has the value that the draw clipped to the rectangle gives it. The
tests compare the two on sample scenes byte for byte (`PILeanTest.SceneOutput`); this is a
tested property, not a proved one.

## Main definitions

* `Redraw.sameNode`: two node trees are equal.
* `Redraw.damage`: what of the page a change of nodes can reach.
* `Redraw.render`: the image of the nodes, drawn from the frame before when there is one.
-/

namespace PILean.Raster.Redraw

open PILean.Svg PILean.Raster.Svg

/-- The depth of nodes that is compared and bounded, as `Svg.rasterize` follows them. -/
def depth : Nat := 64

/-- True if the trees are equal to the depth `fuel`; a deeper tree is not equal to anything. -/
def sameNode : Nat → Node → Node → Bool
  | 0, _, _ => false
  | _ + 1, .text a, .text b => a == b
  | fuel + 1, .element n as cs, .element m bs ds =>
    n == m && as == bs && cs.size == ds.size && (cs.zip ds).all fun (c, d) => sameNode fuel c d
  | _, _, _ => false

/-- True if the arrays of trees are equal. -/
def sameNodes (a b : Array Node) : Bool :=
  a.size == b.size && (a.zip b).all fun (c, d) => sameNode depth c d

/-- What of the page a change can reach. -/
inductive Damage where
  /-- Nothing. -/
  | none
  /-- The pixels inside a box, in the coordinates of the page. -/
  | box (b : Box)
  /-- Perhaps everything. -/
  | all
  deriving Inhabited

/-- The damage of two changes. -/
def Damage.union : Damage → Damage → Damage
  | .all, _ => .all
  | _, .all => .all
  | .none, d => d
  | d, .none => d
  | .box a, .box b => .box (a.union b)

/-- The nodes that define what other nodes refer to. A change of one can reach any pixel. -/
def isDefinition (name : String) : Bool :=
  name == "defs" || name == "clipPath" || name == "linearGradient" || name == "radialGradient"

/-- What the ink of a node can reach, under the inherited style `s`: the box of each shape, made
larger by the farthest that a line reaches from its outline (half the width times the miter
limit, and at least three quarters of the width, which holds a square cap at a slanted end). A
definition reaches `.all`. -/
def reach : Nat → Style → Node → Damage
  | 0, _, _ => .all
  | _ + 1, _, .text _ => .none
  | fuel + 1, s, .element name attrs children =>
    if isDefinition name then .all
    else
      let s := s.apply attrs
      if name == "g" then
        children.foldl (fun acc c => acc.union (reach fuel s c)) .none
      else
        match shapeOf name attrs with
        | Option.none => .none
        | some p =>
          match p.bounds with
          | Option.none => .none
          | some b =>
            let h := if s.stroke.isSome then
                s.st.width / 2 * max s.st.miterLimit 1.5 else 0
            .box ⟨b.x0 - h, b.y0 - h, b.x1 + h, b.y1 + h⟩

/-- What the change from the node `a` to the node `b`, under the inherited style `s`, can reach.
Equal trees reach nothing. Two groups with equal attributes are compared child by child, after
the equal children at their two ends; else both trees are reached whole. -/
def damageNode : Nat → Style → Node → Node → Damage
  | 0, _, _, _ => .all
  | fuel + 1, s, a, b =>
    if sameNode (fuel + 1) a b then .none
    else
      let whole := (reach (fuel + 1) s a).union (reach (fuel + 1) s b)
      match a, b with
      | .element n as cs, .element m bs ds =>
        if n == "g" && m == "g" && as == bs then
          damageList (fuel := fuel) (s.apply as) cs ds
        else whole
      | _, _ => whole
where
  /-- What the change between two lists of children can reach. -/
  damageList (fuel : Nat) (s : Style) (cs ds : Array Node) : Damage := Id.run do
    let n := min cs.size ds.size
    let mut pre := 0
    for i in [0:n] do
      if sameNode fuel cs[i]! ds[i]! then pre := i + 1 else break
    let mut suf := 0
    for i in [0:n - pre] do
      if sameNode fuel cs[cs.size - 1 - i]! ds[ds.size - 1 - i]! then suf := i + 1 else break
    let mid := cs.extract pre (cs.size - suf)
    let mid' := ds.extract pre (ds.size - suf)
    let mut out : Damage := .none
    if mid.size == mid'.size then
      for (c, d) in mid.zip mid' do out := out.union (damageNode fuel s c d)
    else
      for c in mid do out := out.union (reach fuel s c)
      for d in mid' do out := out.union (reach fuel s d)
    return out

/-- What the change from the nodes `old` to the nodes `new` (the children of an `svg` root) can
reach. -/
def damage (old new : Array Node) : Damage :=
  damageNode.damageList depth {} old new

/-- The pixels of a `w × h` image that hold the box, with two pixels of room. `none` when a side
of the box is not a finite number. -/
def pixelRect (w h : Nat) (b : Box) : Option IRect :=
  if !(b.x0.isFinite && b.y0.isFinite && b.x1.isFinite && b.y1.isFinite) then Option.none
  else
    let lo := fun (v : Float) (n : Nat) => min n (v - 2).floor.toUInt64.toNat
    let hi := fun (v : Float) (n : Nat) => min n (v + 2).ceil.toUInt64.toNat
    some ⟨lo b.x0 w, lo b.y0 h, hi b.x1 w, hi b.y1 h⟩

/-- A clear canvas of `w × h` pixels, which every draw starts from. Made once and shared. -/
def blank (w h : Nat) : Canvas := Canvas.new w h ⟨0, 0, 0, 0⟩ .linear

/-- The nodes drawn on `ground`, clipped to the pixels of `r`. -/
def draw (ground : Canvas) (r : IRect) (nodes : Array Node) : Canvas :=
  let clips := nodes.foldl (fun acc n => acc ++ clipPaths depth n) #[]
  let grads := nodes.foldl (fun acc n => acc ++ gradients depth n) #[]
  (drawNodes clips grads depth { canvas := ground, clip := r } {} nodes).canvas

/-- The RGBA image `base` with the pixels of `r` taken from the canvas. -/
def patch (base : ByteArray) (c : Canvas) (r : IRect) : ByteArray := Id.run do
  let mut out := base
  for y in [r.y0:r.y1] do
    for x in [r.x0:r.x1] do
      let v := (c.get x y).toRgba c.space
      let i := (y * c.width + x) * 4
      out := (((out.set! i v.r).set! (i + 1) v.g).set! (i + 2) v.b).set! (i + 3) v.a
  return out

/-- The image of the nodes on a clear ground of the size of `ground` (`blank`). It is the image
that `Svg.rasterize` gives. With `before`, the nodes and the image of another frame of the same
size, only the pixels that the change can reach are drawn, when they are at most three quarters
of the image. -/
def render (ground : Canvas) (nodes : Array Node) (before : Option (Array Node × Image) := .none) :
    Image :=
  let w := ground.width
  let h := ground.height
  let full := fun (_ : Unit) => (draw ground ⟨0, 0, w, h⟩ nodes).toImage .rgba
  match before with
  | .none => full ()
  | some (old, im) =>
    if im.width != w || im.height != h || im.mode != .rgba || im.data.size != w * h * 4 then
      full ()
    else match damage old nodes with
      | .none => im
      | .all => full ()
      | .box b =>
        match pixelRect w h b with
        | .none => full ()
        | some r =>
          if 4 * ((r.x1 - r.x0) * (r.y1 - r.y0)) > 3 * (w * h) then full ()
          else { im with data := patch im.data (draw ground r nodes) r }

end PILean.Raster.Redraw
