/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Marks
import PILean.Picture.Theme

/-!
# What can hide a mark, or add one

A picture with exact marks can still be drawn so that an exact mark is not seen, or so that a
thing is seen that no mark has. Each such route is data of the picture: a feature of a style, of a
scope, or of the picture itself. `Picture.hidden` lists every use of such a feature, with the
place and the route. The trust package refuses a theorem of the class `linked` for a picture with
one (`PILean.Trust.unconditionalProblem?`), and the kernel decides the list
(`Picture.hidden pic = []`), so the rule depends on no compiled code.

The rules are conservative: a feature is refused where it can hide or add something, also when in
this picture it does not. The thresholds are named below; a picture that needs more is an
illustration, or its theorem is linked with `figure_links_weak`.

| Route | Refused |
|---|---|
| 1 `clip` | every clip of a scope |
| 2 `clipOut` | every inverse clip |
| 3 `opacity` | an opacity of a scope, or `opacity`, `strokeOpacity`, `fillOpacity`, `textOpacity`, below `minOpacity` |
| 4 `pageInk` | an ink, a fill, a text ink, a tip's ink or fill, a shadow's ink or a stop of a shading that is the role `page`, a fixed color equal to the page of the light or the dark theme, or a mixture with either (the middle of a double line is the page by design, route 12) |
| 5 `thin` | a line width below `minLineWidth`; a path that is neither stroked nor filled; a text size below `minTextSize` |
| 6 `dash` | a dash pattern whose gaps are more than three times its dashes, with a gap longer than `maxDashGap`, without a dash, or with a phase |
| 7 `covers` | a filled mark (not a dot or a point) drawn after another mark, unless the filled mark is a path of exact points, of straight segments and Bézier curves only, and every location of the other mark is an exact point outside the box of those points |
| 8 `cut` | a `trim` that keeps less than `minTrim` of the path; a `shorten` longer than `maxShorten` at an end |
| 9 `lineless` | a decoration that replaces the line by marks (`waves`, `expandingWaves`, `crosses`, `triangles`, `shapes`, `text`), and markings without a marking |
| 10 `raise` | a decoration raised off its path |
| 11 `shadow` | every shadow |
| 12 `double` | a double line whose two lines are more than `maxDouble` apart (its middle is the color of the page and covers what is under it, as a wide line does) |
| 13 `halo` | every halo |
| 14 `rounded` | rounded corners of a radius above `maxRounded`, as a style or a node shape |
| 15 `view` | a view that leaves an exact point of a mark outside; a unit below `minUnit`; a width below `minPageWidth` |
| 16 `miter` | a miter limit above `maxMiter` |
| 17 `pic` | a small picture as a pattern tile or as a marking |
| 18 `shapeOffset` | a node shape of the picture with an offset in points |
| 19 `tip` | a tip longer or wider than `maxTipLength`, scaled above `maxTipScale`, or reversed |
| 20 `labelDistance` | a label farther than `maxLabelDistance` from its element |
| 21 `frame` | a frame of the picture with a fill |

The styles checked are the style of every mark (its scopes' changes and its own, as resolution
merged them), every named style of the picture (`Picture.styles`), the style of the frame, and the
styles of the parts of a text. The named styles of a theme are PILean's: a test checks that those
of the light and the dark theme use no such feature.

## Main definitions

* `Hide`, `Hide.word`.
* `StyleDelta.hides`, `Picture.hidden`.
-/

namespace PILean.Picture

/-- A route by which a picture can hide a mark or show a thing that no mark has. -/
inductive Hide where
  /-- A clip of a scope. -/
  | clip
  /-- An inverse clip. -/
  | clipOut
  /-- An opacity below `Hide.minOpacity`. -/
  | opacity
  /-- An ink in the color of the page. -/
  | pageInk
  /-- A line, a text or a mark too thin to see, or drawn neither stroked nor filled. -/
  | thin
  /-- A dash pattern that draws little of its line. -/
  | dash
  /-- A filled mark drawn over another mark. -/
  | covers
  /-- A `trim` or a `shorten` that can cut a line to nothing. -/
  | cut
  /-- A decoration that draws no line. -/
  | lineless
  /-- A decoration raised off its path. -/
  | raise
  /-- A shadow: a second copy at another place. -/
  | shadow
  /-- A double line whose middle, the color of the page, is wide. -/
  | double
  /-- A halo, which paints the color of the page over the marks under it. -/
  | halo
  /-- Rounded corners of a large radius. -/
  | rounded
  /-- A view that leaves a mark outside, or a unit or a width that makes the picture a point. -/
  | view
  /-- A miter limit that lets a corner reach far from its path. -/
  | miter
  /-- A small picture as a pattern tile or a marking. -/
  | pic
  /-- A node shape with an offset in points. -/
  | shapeOffset
  /-- A large or reversed tip. -/
  | tip
  /-- A label far from its element. -/
  | labelDistance
  /-- A frame with a fill. -/
  | frame
  deriving DecidableEq, Repr, Inhabited

namespace Hide

/-- The route's word, as the trust check names it. -/
def word : Hide → String
  | .clip => "clip" | .clipOut => "clipOut" | .opacity => "opacity" | .pageInk => "pageInk"
  | .thin => "thin" | .dash => "dash" | .covers => "covers" | .cut => "cut"
  | .lineless => "lineless" | .raise => "raise" | .shadow => "shadow" | .double => "double"
  | .halo => "halo" | .rounded => "rounded" | .view => "view" | .miter => "miter" | .pic => "pic"
  | .shapeOffset => "shapeOffset" | .tip => "tip" | .labelDistance => "labelDistance"
  | .frame => "frame"

/-- The least opacity of a scope or a style. -/
def minOpacity : Rat := 1 / 4

/-- The least line width, in points. -/
def minLineWidth : Rat := 1 / 5

/-- The least text size, in points. -/
def minTextSize : Rat := 4

/-- The longest gap of a dash pattern, in points. -/
def maxDashGap : Rat := 10

/-- The least part of a path that a `trim` keeps. -/
def minTrim : Rat := 1 / 2

/-- The longest `shorten` at one end, in points. -/
def maxShorten : Rat := 5

/-- The widest middle of a double line, in points. -/
def maxDouble : Rat := 3

/-- The largest radius of rounded corners, in points. -/
def maxRounded : Rat := 10

/-- The least unit, in points to a unit of the picture. -/
def minUnit : Rat := 1

/-- The least width of a picture, in points. -/
def minPageWidth : Rat := 36

/-- The largest miter limit (TikZ's default is 10). -/
def maxMiter : Rat := 10

/-- The longest and widest tip, in points. -/
def maxTipLength : Rat := 10

/-- The largest scale of a tip. -/
def maxTipScale : Rat := 3

/-- The farthest distance of a label from its element, in points. -/
def maxLabelDistance : Rat := 10

end Hide

/-- True if the ink is the page, or mixes in the page: the role `page`, a fixed color equal to the
page of the light or the dark theme (`Theme.page`), or a mixture with one of them. -/
def Ink.isPage : Ink → Bool
  | .role .page => true
  | .role _ => false
  | .rgba c => c == Theme.light.page || c == Theme.dark.page
  | .mix a b _ => a.isPage || b.isPage

/-- The inks of a paint. -/
def Paint.inks : Paint → List Ink
  | .none => []
  | .flat i _ => [i]
  | .pattern _ i => [i]
  | .shade (.axis stops _) => stops.map (·.2)
  | .shade (.radial stops _) => stops.map (·.2)
  | .shade (.ball i) => [i]

/-- True if the paint fills: anything but `Paint.none`. -/
def Paint.fills : Paint → Bool
  | .none => false
  | _ => true

/-- The routes of one tip. -/
def Tip.hides (t : Tip) : List Hide :=
  (if t.length.any (· > Hide.maxTipLength) || t.width.any (· > Hide.maxTipLength) ||
      t.scale > Hide.maxTipScale || t.reversed then [.tip] else []) ++
    (if t.ink.any Ink.isPage || t.fill.any Ink.isPage then [.pageInk] else [])

/-- The routes of a marking. -/
def Marking.hides : Marking → List Hide
  | .tip t => t.hides
  | .pic _ => [.pic]
  | _ => []

/-- The routes of a decoration. -/
def Decoration.hides (d : Decoration) : List Hide :=
  (match d.kind with
    | .waves | .expandingWaves | .crosses | .triangles | .shapes _ | .text _ => [.lineless]
    | .markings [] => [.lineless]
    | .markings ms => ms.flatMap (·.2.hides)
    | _ => []) ++
  (if d.raise != 0 then [.raise] else [])

/-- The routes of a dash pattern. -/
def Dash.hides : Dash → List Hide
  | .pattern ls phase =>
    let on := (ls.zipIdx.filter (·.2 % 2 == 0)).map (·.1)
    let off := (ls.zipIdx.filter (·.2 % 2 == 1)).map (·.1)
    let sum := fun (xs : List Rat) => xs.foldl (· + ·) 0
    if phase != 0 || sum on ≤ 0 || sum off > 3 * sum on || off.any (· > Hide.maxDashGap) then
      [.dash]
    else []
  | _ => []

/-- The routes of a node shape. -/
def NodeShape.hides : NodeShape → List Hide
  | .rounded r => if r > Hide.maxRounded then [.rounded] else []
  | _ => []

/-- The routes of a style (see the module docstring). -/
def StyleDelta.hides (s : StyleDelta) : List Hide :=
  let low := fun (o : Option Rat) => o.any (· < Hide.minOpacity)
  let inks := s.stroke.toList ++ s.textInk.toList ++
    (s.fill.map Paint.inks).getD [] ++ ((s.shadow.bind (·.ink)).toList)
  (if low s.opacity || low s.strokeOpacity || low s.fillOpacity || low s.textOpacity then
      [.opacity] else []) ++
  (if inks.any Ink.isPage then [.pageInk] else []) ++
  (if s.width.any (· < Hide.minLineWidth) || s.textSize.any (· < Hide.minTextSize) ||
      (s.stroked == some false && !(s.fill.any Paint.fills)) then [.thin] else []) ++
  (s.dash.map Dash.hides).getD [] ++
  (if s.trim.any (fun (a, b) => b - a < Hide.minTrim) ||
      s.shorten.any (fun (a, b) => a > Hide.maxShorten || b > Hide.maxShorten) then [.cut]
    else []) ++
  (s.decoration.map Decoration.hides).getD [] ++
  (if s.shadow.isSome then [.shadow] else []) ++
  (if s.double.any (· > Hide.maxDouble) then [.double] else []) ++
  (if s.halo.isSome then [.halo] else []) ++
  (if s.rounded.any (· > Hide.maxRounded) then [.rounded] else []) ++
  (s.shape.map NodeShape.hides).getD [] ++
  (if s.miterLimit.any (· > Hide.maxMiter) then [.miter] else []) ++
  (if s.fill.any (fun p => match p with | .pattern (.tile _) _ => true | _ => false) then [.pic]
    else []) ++
  ((s.tips.map fun ts => (ts.tail ++ ts.head).flatMap Tip.hides).getD [])

variable {K : Type} [Scalar K]

/-- True if `x ≤ y` in the field. -/
def Hide.le (x y : K) : Bool := !Scalar.pos (x - y)

/-- The box of the points of a path when every location is exact, without an offset on the page,
and every segment is a straight segment or a Bézier curve, which stays inside the box of its
points: its least and greatest coordinates. -/
def Hide.exactBox? (p : Path (SLoc K)) : Option ((K × K) × (K × K)) := do
  let .segs ss _ := p | none
  guard (ss.all fun s => match s with
    | .move _ | .line _ | .hv _ | .vh _ | .quad .. | .cubic .. => true
    | _ => false)
  let pts ← (ss.flatMap Seg.coords).mapM fun l => match l with
    | .exact q => if q.page.isZero then some q.world else none
    | _ => none
  let first ← pts.head?
  return pts.foldl (init := (first, first)) fun ((x0, y0), (x1, y1)) (x, y) =>
    ((if Hide.le x x0 then x else x0, if Hide.le y y0 then y else y0),
      (if Hide.le x1 x then x else x1, if Hide.le y1 y then y else y1))

/-- True if the location is an exact point without an offset on the page, strictly outside the
box `b`. -/
def Hide.outside (b : (K × K) × (K × K)) : SLoc K → Bool
  | .exact q =>
    q.page.isZero && (!Hide.le b.1.1 q.world.1 || !Hide.le q.world.1 b.2.1 ||
      !Hide.le b.1.2 q.world.2 || !Hide.le q.world.2 b.2.2)
  | _ => false

/-- True if the plan's mark `mk` is filled: its style fills, and it is not a dot or a point, which
cover only their own place. -/
def Hide.filled (mk : PMark K) : Bool :=
  mk.style.fill.any Paint.fills &&
    match mk.shape with
    | .node _ _ .dot .. | .node _ _ .point .. => false
    | _ => true

/-- True if the filled mark `top` can cover the mark `below`, which is drawn before it (see the
module docstring, route 7). -/
def Hide.mayCover (top below : PMark K) : Bool :=
  match top.shape with
  | .path p => match Hide.exactBox? p with
    | some b =>
      let ls := below.shape.locs
      ls.isEmpty || !ls.all (Hide.outside b)
    | none => true
  | _ => true

/-- The marks that a filled mark at place `j` of `ms` is drawn after: those on a lower layer, and
those before it on its layer. -/
def Hide.drawnBefore (ms : List (PMark K)) (j : Nat) (mk : PMark K) : List (PMark K) :=
  (ms.zipIdx.filter fun (m, i) => i != j && (m.layer.rank < mk.layer.rank ||
    (m.layer.rank == mk.layer.rank && i < j))).map (·.1)

/-- True if the exact points of the marks `ms` lie in the view `v`: each location of each mark that
is an exact point without an offset on the page. -/
def Hide.inView (v : (K × K) × (K × K)) (ms : List (PMark K)) : Bool :=
  let lo : K × K := (if Hide.le v.1.1 v.2.1 then v.1.1 else v.2.1,
    if Hide.le v.1.2 v.2.2 then v.1.2 else v.2.2)
  let hi : K × K := (if Hide.le v.1.1 v.2.1 then v.2.1 else v.1.1,
    if Hide.le v.1.2 v.2.2 then v.2.2 else v.1.2)
  ms.all fun m => m.shape.locs.all fun l => match l with
    | .exact q => !q.page.isZero ||
        (Hide.le lo.1 q.world.1 && Hide.le q.world.1 hi.1 && Hide.le lo.2 q.world.2 &&
          Hide.le q.world.2 hi.2)
    | _ => true

/-- The places of the picture that hide a mark or add a thing that no mark has, each with its
route (see the module docstring): the marks, by id; the scopes, by the id of their group; the
named styles, the shapes and the small pictures, by name; `picture` for the picture's own fields.
A picture whose list is empty has none of these features. -/
def hidden (pic : Picture K) : List (String × Hide) :=
  let plan := pic.plan
  let ms := plan.marks
  let at_ := fun (place : String) (hs : List Hide) => hs.map (place, ·)
  let marks := ms.zipIdx.flatMap fun (m, j) =>
    at_ m.id (m.style.hides ++ m.parts.flatMap (·.2.hides) ++
      (match m.shape with
        | .node _ _ s .. => s.hides
        | .fit _ _ s => s.hides
        | .label _ l => if l.distance.any (· > Hide.maxLabelDistance) then [.labelDistance]
            else []
        | _ => []) ++
      (if Hide.filled m && (Hide.drawnBefore ms j m).any (Hide.mayCover m ·) then [.covers]
        else []))
  let groups := plan.groups.flatMap fun g =>
    at_ g.id ((match g.clip with
        | some _ => if g.clipInverse then [.clipOut] else [.clip]
        | none => []) ++
      (if g.opacity.any (· < Hide.minOpacity) then [.opacity] else []))
  let styles := pic.styles.flatMap fun (n, s) => at_ n s.hides
  let shapes := pic.shapes.flatMap fun (n, d) =>
    at_ n (if d.outline.any (fun s => s.coords.any fun b => b.dx != 0 || b.dy != 0) ||
        d.anchors.any (fun (_, b) => b.dx != 0 || b.dy != 0) then [.shapeOffset] else [])
  let own := at_ "picture" ((match pic.view with
      | some v => if Hide.inView v ms then [] else [.view]
      | none => []) ++
    (if pic.unit.any (· < Hide.minUnit) || pic.width < Hide.minPageWidth then [.view] else []) ++
    (match pic.frame with
      | some st => (if st.fill.any Paint.fills then [.frame] else []) ++ st.hides
      | none => []))
  marks ++ groups ++ styles ++ shapes ++ own

end PILean.Picture
