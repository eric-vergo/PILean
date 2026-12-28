/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Panel.Basic

/-!
# Elements over other numbers

`Elem.mapNum f` applies the function `f` to every number of the field in an element: the points,
the vectors, the lengths of the scope's coordinates and the entries of the transformations. The
names, the texts, the styles, the lengths on the page, the turns and the fractions along a path do
not change. `Panel.over K` is the case `f = Scalar.ofRat`: it puts a panel with rational coordinates
in a picture over a larger field, beside panels that need that field.

```
Panel.row [panel "a" pentagon, panel "b" (chart.over _)]
```

## Main definitions

* `Coord.mapNum`, `Xform.Step.mapNum`, `Xform.mapNum`, `Leaf.mapNum`, `Change.mapNum`,
  `Scope.mapNum`, `Elem.mapNum`, `Elem.mapNumList`.
* `Panel.mapNum`, `Panel.over`.

-/

namespace PILean.Picture

variable {K L M : Type}

/-! ### Coordinates -/

/-- The coordinate with `f` applied to its numbers. -/
def Coord.mapNum (f : K → L) : Coord K → Coord L
  | .pt p => .pt (f p.1, f p.2)
  | .anchor n a => .anchor n a
  | .border n c => .border n (c.mapNum f)
  | .shift c v => .shift (c.mapNum f) (f v.1, f v.2)
  | .nudge c d => .nudge (c.mapNum f) d
  | .between a b t => .between (a.mapNum f) (b.mapNum f) t
  | .corner a b => .corner (a.mapNum f) (b.mapNum f)
  | .polar c r t => .polar (c.mapNum f) (f r) t
  | .foot p a b => .foot (p.mapNum f) (a.mapNum f) (b.mapNum f)
  | .lineMeet a b c d => .lineMeet (a.mapNum f) (b.mapNum f) (c.mapNum f) (d.mapNum f)
  | .meet p q k => .meet p q k
  | .along p t => .along p t

/-! ### Transformations -/

/-- The step with `f` applied to its numbers. -/
def Xform.Step.mapNum (f : K → L) : Xform.Step K → Xform.Step L
  | .shift v => .shift (f v.1, f v.2)
  | .scale sx sy => .scale (f sx) (f sy)
  | .rotate t o => .rotate t (f o.1, f o.2)
  | .reflect a b => .reflect (f a.1, f a.2) (f b.1, f b.2)
  | .matrix a b c d => .matrix (f a) (f b) (f c) (f d)
  | .origin c => .origin (c.mapNum f)

/-- The transformation with `f` applied to its numbers. -/
def Xform.mapNum (f : K → L) (x : Xform K) : Xform L := ⟨x.steps.map (·.mapNum f)⟩

/-! ### Elements -/

/-- The leaf with `f` applied to its numbers. -/
def Leaf.mapNum (f : K → L) : Leaf K → Leaf L
  | .path n p st ls => .path n (p.map (·.mapNum f)) st ls
  | .node n c t a st ls ps => .node n (c.mapNum f) t a st ls ps
  | .coord n c => .coord n (c.mapNum f)
  | .fit n around sep st => .fit n around sep st
  | .annot n a st => .annot n (a.map (·.mapNum f)) st
  | .raster n lo hi image => .raster n (lo.mapNum f) (hi.mapNum f) image
  | .misused m l => .misused m (l.mapNum f)

/-- The change of a part of a text with `f` applied to its numbers. -/
def PartChange.mapNum (f : K → L) (c : PartChange K) : PartChange L :=
  { pose := c.pose.mapNum f, written := c.written }

/-- The change with `f` applied to its numbers. -/
def Change.mapNum (f : K → L) : Change K → Change L
  | .leave key => .leave key
  | .enter key p how => .enter key p how
  | .write p => .write p
  | .parts cs => .parts (cs.map fun c => (c.1, c.2.mapNum f))

/-- The options of a scope with `f` applied to their numbers. -/
def Scope.mapNum (f : K → L) (s : Scope K) : Scope L where
  name := s.name
  xform := s.xform.mapNum f
  clip := s.clip.map (·.map (·.mapNum f))
  clipInverse := s.clipInverse
  opacity := s.opacity
  style := s.style
  styles := s.styles
  illustration := s.illustration
  change := s.change.map (·.mapNum f)
  wrapper := s.wrapper
  misused := s.misused
  claims := s.claims.map (Claim.map fun p => (f p.1, f p.2))

mutual

/-- The element with `f` applied to its numbers. -/
def Elem.mapNum (f : K → L) : Elem K → Elem L
  | .leaf l => .leaf (l.mapNum f)
  | .scope s body => .scope (s.mapNum f) (Elem.mapNumList f body)

/-- The elements with `f` applied to their numbers. -/
def Elem.mapNumList (f : K → L) : List (Elem K) → List (Elem L)
  | [] => []
  | e :: es => e.mapNum f :: Elem.mapNumList f es

end

/-! ### Panels -/

/-- The panel with `f` applied to the numbers of its elements and of its box. -/
def Panel.mapNum (f : K → L) (p : Panel K) : Panel L where
  name := p.name
  body := Elem.mapNumList f p.body
  lo := (f p.lo.1, f p.lo.2)
  hi := (f p.hi.1, f p.hi.2)

/-- A panel with rational coordinates in a picture over the numbers `K`. -/
def Panel.over (K : Type) [Scalar K] (p : Panel Rat) : Panel K := p.mapNum Scalar.ofRat

end PILean.Picture
