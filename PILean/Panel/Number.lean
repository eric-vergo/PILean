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

## Main results

* `Elem.mapNum_id`, `Elem.mapNum_mapNum`: `mapNum` is a functor, with the same statements for the
  parts of an element and for a panel.
* `Elem.mapNumList_eq_map`: on a list, `mapNum` is applied to each element.
* `Elem.name_mapNum`: the name of an element does not change.
* `Panel.over_rat`: over the rationals, `Panel.over` changes nothing.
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

/-- The identity changes no coordinate. -/
@[simp] theorem Coord.mapNum_id (c : Coord K) : c.mapNum id = c := by
  induction c <;> simp_all [Coord.mapNum]

/-- Mapping the numbers of a coordinate twice is mapping the composition. -/
theorem Coord.mapNum_mapNum (f : K → L) (g : L → M) (c : Coord K) :
    (c.mapNum f).mapNum g = c.mapNum (g ∘ f) := by
  induction c <;> simp_all [Coord.mapNum]

/-! ### Transformations -/

/-- The step with `f` applied to its numbers. -/
def Xform.Step.mapNum (f : K → L) : Xform.Step K → Xform.Step L
  | .shift v => .shift (f v.1, f v.2)
  | .scale sx sy => .scale (f sx) (f sy)
  | .rotate t o => .rotate t (f o.1, f o.2)
  | .reflect a b => .reflect (f a.1, f a.2) (f b.1, f b.2)
  | .matrix a b c d => .matrix (f a) (f b) (f c) (f d)
  | .origin c => .origin (c.mapNum f)

/-- The identity changes no step. -/
@[simp] theorem Xform.Step.mapNum_id (s : Xform.Step K) : s.mapNum id = s := by
  cases s <;> simp [Xform.Step.mapNum]

/-- Mapping the numbers of a step twice is mapping the composition. -/
theorem Xform.Step.mapNum_mapNum (f : K → L) (g : L → M) (s : Xform.Step K) :
    (s.mapNum f).mapNum g = s.mapNum (g ∘ f) := by
  cases s <;> simp [Xform.Step.mapNum, Coord.mapNum_mapNum]

/-- The transformation with `f` applied to its numbers. -/
def Xform.mapNum (f : K → L) (x : Xform K) : Xform L := ⟨x.steps.map (·.mapNum f)⟩

/-- The identity changes no transformation. -/
@[simp] theorem Xform.mapNum_id (x : Xform K) : x.mapNum id = x := by
  simp [Xform.mapNum]

/-- Mapping the numbers of a transformation twice is mapping the composition. -/
theorem Xform.mapNum_mapNum (f : K → L) (g : L → M) (x : Xform K) :
    (x.mapNum f).mapNum g = x.mapNum (g ∘ f) := by
  simp [Xform.mapNum, Xform.Step.mapNum_mapNum]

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

/-- Mapping the coordinates of a path by the identity changes nothing. -/
theorem Impl.pathMap_id (p : Path (Coord K)) : p.map (fun c => c) = p := Path.map_id p

/-- Mapping the numbers of a coordinate by `f` and then by `g` is mapping them by `g ∘ f`. -/
theorem Impl.coordMap_comp (f : K → L) (g : L → M) :
    (fun c : Coord L => c.mapNum g) ∘ (fun c : Coord K => c.mapNum f) =
      fun c => c.mapNum (g ∘ f) := funext (Coord.mapNum_mapNum f g)

/-- The identity changes no leaf. -/
@[simp] theorem Leaf.mapNum_id (l : Leaf K) : l.mapNum id = l := by
  induction l with
  | annot n a st => cases a <;> simp [Leaf.mapNum, Annot.map]
  | _ => simp_all [Leaf.mapNum, Impl.pathMap_id]

/-- Mapping the numbers of a leaf twice is mapping the composition. -/
theorem Leaf.mapNum_mapNum (f : K → L) (g : L → M) (l : Leaf K) :
    (l.mapNum f).mapNum g = l.mapNum (g ∘ f) := by
  induction l with
  | annot n a st => cases a <;> simp [Leaf.mapNum, Annot.map, Coord.mapNum_mapNum]
  | _ => simp_all [Leaf.mapNum, Path.map_map, Impl.coordMap_comp, Coord.mapNum_mapNum]

/-- The name of a leaf does not depend on its numbers. -/
@[simp] theorem Leaf.name_mapNum (f : K → L) (l : Leaf K) : (l.mapNum f).name = l.name := by
  induction l <;> simp_all [Leaf.mapNum, Leaf.name]

/-- The identity changes no change. -/
@[simp] theorem Change.mapNum_id (c : Change K) : c.mapNum id = c := by
  cases c <;> simp [Change.mapNum, PartChange.mapNum]

/-- Mapping the numbers of a change twice is mapping the composition. -/
theorem Change.mapNum_mapNum (f : K → L) (g : L → M) (c : Change K) :
    (c.mapNum f).mapNum g = c.mapNum (g ∘ f) := by
  cases c <;> simp [Change.mapNum, PartChange.mapNum, Xform.mapNum_mapNum]

/-- The identity changes no scope. -/
@[simp] theorem Scope.mapNum_id (s : Scope K) : s.mapNum id = s := by
  obtain ⟨_, _, clip, _, _, _, _, _, change, _⟩ := s
  cases clip <;> cases change <;> simp [Scope.mapNum, Impl.pathMap_id]

/-- Mapping the numbers of a scope twice is mapping the composition. -/
theorem Scope.mapNum_mapNum (f : K → L) (g : L → M) (s : Scope K) :
    (s.mapNum f).mapNum g = s.mapNum (g ∘ f) := by
  obtain ⟨_, _, clip, _, _, _, _, _, change, _⟩ := s
  cases clip <;> cases change <;>
    simp [Scope.mapNum, Xform.mapNum_mapNum, Path.map_map, Impl.coordMap_comp,
      Change.mapNum_mapNum]

mutual

/-- The identity changes no element. -/
@[simp] theorem Elem.mapNum_id : (e : Elem K) → e.mapNum id = e
  | .leaf l => by simp [Elem.mapNum]
  | .scope s body => by simp [Elem.mapNum, Elem.mapNumList_id body]

/-- The identity changes no list of elements. -/
@[simp] theorem Elem.mapNumList_id : (es : List (Elem K)) → Elem.mapNumList id es = es
  | [] => rfl
  | e :: es => by simp [Elem.mapNumList, Elem.mapNum_id e, Elem.mapNumList_id es]

end

mutual

/-- Mapping the numbers of an element twice is mapping the composition. -/
theorem Elem.mapNum_mapNum (f : K → L) (g : L → M) :
    (e : Elem K) → (e.mapNum f).mapNum g = e.mapNum (g ∘ f)
  | .leaf l => by simp [Elem.mapNum, Leaf.mapNum_mapNum]
  | .scope s body => by
    simp [Elem.mapNum, Scope.mapNum_mapNum, Elem.mapNumList_mapNumList f g body]

/-- Mapping the numbers of a list of elements twice is mapping the composition. -/
theorem Elem.mapNumList_mapNumList (f : K → L) (g : L → M) :
    (es : List (Elem K)) → Elem.mapNumList g (Elem.mapNumList f es) = Elem.mapNumList (g ∘ f) es
  | [] => rfl
  | e :: es => by
    simp [Elem.mapNumList, Elem.mapNum_mapNum f g e, Elem.mapNumList_mapNumList f g es]

end

/-- On a list, the function is applied to each element. -/
theorem Elem.mapNumList_eq_map (f : K → L) (es : List (Elem K)) :
    Elem.mapNumList f es = es.map (·.mapNum f) := by
  induction es <;> simp_all [Elem.mapNumList]

/-- The name of an element does not depend on its numbers. -/
@[simp] theorem Elem.name_mapNum (f : K → L) (e : Elem K) : (e.mapNum f).name = e.name := by
  cases e <;> simp [Elem.mapNum, Elem.name, Scope.mapNum]

/-! ### Panels -/

/-- The panel with `f` applied to the numbers of its elements and of its box. -/
def Panel.mapNum (f : K → L) (p : Panel K) : Panel L where
  name := p.name
  body := Elem.mapNumList f p.body
  lo := (f p.lo.1, f p.lo.2)
  hi := (f p.hi.1, f p.hi.2)

/-- The identity changes no panel. -/
@[simp] theorem Panel.mapNum_id (p : Panel K) : p.mapNum id = p := by simp [Panel.mapNum]

/-- Mapping the numbers of a panel twice is mapping the composition. -/
theorem Panel.mapNum_mapNum (f : K → L) (g : L → M) (p : Panel K) :
    (p.mapNum f).mapNum g = p.mapNum (g ∘ f) := by
  simp [Panel.mapNum, Elem.mapNumList_mapNumList]

/-- A panel with rational coordinates in a picture over the numbers `K`. -/
def Panel.over (K : Type) [Scalar K] (p : Panel Rat) : Panel K := p.mapNum Scalar.ofRat

/-- Over the rationals nothing changes. -/
@[simp] theorem Panel.over_rat (p : Panel Rat) : p.over Rat = p := p.mapNum_id

end PILean.Picture
