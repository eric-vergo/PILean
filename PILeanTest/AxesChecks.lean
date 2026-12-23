/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean
import PILean.Trust.Attr

/-!
# Axes: places, series, sampled functions and planted defects

* **Places.** The kernel computes where the data, the ticks and the labels of plots are, and that
  such plots have no problem, no floating part and no feature that can hide a mark: a parabola with
  its tangent, two vertical scales with a legend and an inset, bars, reversed axes, a number line.
* **Maps.** The marks of elements of many kinds in the coordinates of data are where the marks of a
  scope with the same map are, in equal, unequal and opposite scales. `AxisMap.locs_elems` states it
  for each picture; `deep` shows that its hypothesis on the depth is needed.
* **Series.** `Axes.cut` ends at the exact crossings, a histogram is one mark with the outlines of
  the bars, and `binCounts` counts each number once.
* **Functions.** `sinPi`, `cosPi` and `decades` are exact where they say so and near the
  floating-point functions elsewhere.
* **Trust.** A theorem about a plot is of the class `linked`.
* **Drawing.** Every mark of the plots is seen in both themes.
* **Planted defects.** A tick at a wrong value, a tick and a datum outside the axes, a bend in
  unequal scales, bars over a text, a region over the grid, a flat axis, a second scale that is not
  there, a legend for no element, a
  histogram with too few edges, a logarithm of zero and a name of the axes used twice are each
  caught.

## Main definitions

* `parabola`, `twoScales`, `checks`, `writeFiles` (`pilean-test --axes-out DIR`).
-/

namespace PILeanTest.AxesChecks

open Lean Meta PILean PILean.Exact PILean.Picture PILean.Trust

/-! ### Fixtures -/

/-- The world point of a named element of a picture. -/
def place {K : Type} [Scalar K] (pic : Picture K) (id : String) : Option (K × K) :=
  (pic.plan.center? id).bind SLoc.world?

/-- The world point where the mark of the element `id` stands: for a text, the point that the author
gave, without the offset on the page. -/
def stand {K : Type} [Scalar K] (pic : Picture K) (id : String) : Option (K × K) :=
  ((pic.plan.marks.find? (·.id == id)).bind fun mk => mk.shape.locs.head?).bind fun
    | .exact p => some p.world
    | .deferred .. => none

/-- The axes of `parabola`. -/
def parabolaAxes : Axes Rat where
  x := { Axis.every (-2) 2 with place := .origin, tip := true, label := "$x$" }
  y := { Axis.every (-1) 4 with place := .origin, tip := true, label := "$y$" }

/-- A parabola and its tangent at `(1, 1)`, in the coordinates of the data. -/
def parabola : Picture Rat :=
  parabolaAxes.plot
    [curve "f" (samples (fun x => x ^ 2) (-2) 2),
     segment at(0, -1) at(2, 3) |>.accent 1 |>.named "tangent",
     dot at(1, 1) |>.named "P",
     node "p" "$(1, 1)$" |>.beside "P" .right 6]
    |>.picture

/-- The parabola near zero. -/
def near0 : Panel Rat :=
  Axes.plot { x := .every 0 1, y := .every 0 1 } [curve "f" (samples (· ^ 2) 0 1)]

/-- Two vertical scales, a legend and an inset. -/
def twoScales : Picture Rat :=
  Axes.plot { x := .every 0 4, y := .every 0 16 4, y2 := some (.every 0 100 25) }
    [curve "sq" (samples (· ^ 2) 0 4)]
    (right := [curve "lin" [(0, 0), (4, 100)] |>.dashed])
    (legend := [("sq", "$x^2$"), ("lin", "$25x$")]) (legendAt := .southEast)
    |>.inset (panel "zoom" near0) (1 / 2, 9 / 5) (7 / 4, 14 / 5)
    |>.picture

/-- The axes of `degrees`. -/
def degreeAxes : Axes Rat where
  x := { Axis.names ["0", "1", "2", "3"] with label := "vertex" }
  y := { Axis.every 0 3 with grid := true, label := "degree" }
  size := (3, 2)

/-- The degrees of the vertices of a graph as bars, with their values. -/
def degrees : Picture Rat :=
  let ps := [(1, 2), (2, 2), (3, 3), (4, 1)]
  degreeAxes.plot [bars "deg" ps, valuesAt "val" ps ratText] |>.picture

/-- A sine and a cosine over a full turn, with a legend at the lower left corner. -/
def waves : Picture Rat :=
  Axes.plot
    { x := { Axis.pi 0 2 with place := .origin, label := "$\\theta$" }
      y := { Axis.every (-1) 1 (1 / 2) with grid := true } }
    [sampled "sin" sinPi 0 2 |>.accent 1, sampled "cos" cosPi 0 2 |>.accent 2 |>.dashed]
    (legend := [("sin", "$\\sin\\theta$"), ("cos", "$\\cos\\theta$")]) (legendAt := .southWest)
    |>.picture

/-- Points in decades, downward, with short ticks and intervals. -/
def decay : Picture Rat :=
  Axes.plot
    { x := (Axis.every (-1) 5).withMinor (1 / 2)
      y := { Axis.decades (-5) 1 with reversed := true, place := .high } }
    [decadePoints "err" [(0, 1), (1, 1 / 10), (2, 1 / 100), (3, 1 / 1000), (4, 1 / 10000)],
     errorBars "bar" [(1, -1, 1 / 3), (2, -2, 1 / 3), (3, -3, 1 / 3)],
     area "below" [(0, 0), (4, -4)] (base := 0)] |>.picture

/-- A number line with an interval and two points. -/
def line : Picture Rat :=
  numberLine { Axis.every (-1) 3 with label := "$x$", tip := true } 6
    [segment at(1 / 2, 1 / 4) at(2, 1 / 4) |>.accent 1 |>.named "I", dot at(1 / 2, 0) |>.named "a"]
    |>.picture

/-! ### Places, by the kernel -/

/-- Nothing in the parabola is a problem, floating or a feature that can hide a mark. -/
theorem parabola_clean : parabola.problems = [] ∧ parabola.inexact = [] ∧ parabola.hidden = [] := by
  decide +kernel

/-- The data and the ticks of the parabola are where the axes put them. The label of the tick at
zero, where the axes cross, is left out, and its coordinate stays. -/
theorem parabola_places :
    ["P", "x-tick-2"].map (place parabola) ++
        ["x-tick-0", "x-tick-3", "y-tick-0", "y-tick-5"].map (stand parabola) =
      [(1, 1), (0, 0), (-2, 0), (1, 0), (0, -1), (0, 4)].map
        fun p => some (parabolaAxes.map.apply p) := by decide +kernel

/-- Nothing in the picture with two scales is a problem, floating or a feature that can hide a
mark. -/
theorem twoScales_clean :
    twoScales.problems = [] ∧ twoScales.inexact = [] ∧ twoScales.hidden = [] := by decide +kernel

/-- The ticks of the three axes of the picture with two scales. -/
theorem twoScales_places :
    ["x-tick-4", "y-tick-1", "y2-tick-1", "y2-tick-4", "zoom.x-tick-1"].map (stand twoScales) =
      [some (4, 0), some (0, 3 / 4), some (4, 3 / 4), some (4, 3), some (7 / 4, 293 / 160)] ∧
    place twoScales "zoom.box-ne" = some (7 / 4, 443 / 160) := by decide +kernel

/-- Nothing in the bars is a problem, floating or a feature that can hide a mark. -/
theorem degrees_clean : degrees.problems = [] ∧ degrees.inexact = [] ∧ degrees.hidden = [] := by
  decide +kernel

/-- Reversed axes, decades and intervals, and the number line, are clean too. -/
theorem others_clean : decay.problems = [] ∧ decay.inexact = [] ∧ decay.hidden = [] ∧
    line.problems = [] ∧ line.inexact = [] ∧ line.hidden = [] := by decide +kernel

/-- On an axis that is reversed the least number is at the top. -/
theorem decay_places :
    ["err.p0", "err.p4"].map (place decay) ++ ["y-tick-0", "y-tick-5"].map (stand decay) =
      [some (2 / 3, 1 / 2), some (10 / 3, 5 / 2), some (4, 3), some (4, 1 / 2)] := by decide +kernel

/-- The number line keeps ordinates in units of the picture. -/
theorem line_places : place line "a" = some (9 / 4, 0) ∧
    ["x-tick-0", "x-tick-4"].map (stand line) = [some (0, 0), some (6, 0)] := by decide +kernel

/-! ### Elements in the coordinates of data -/

/-- Elements of many kinds: straight and round paths, computed points, offsets, nested scopes with
steps of every kind. -/
def everything : List (Elem Rat) :=
  [segment at(0, 0) at(4, 100) |>.named "s", circle at(1, 2) at(3, 5) |>.named "c",
   coord "X" (.shift "s-w" (1, 1)), node "n" "a" |>.pos (.foot at(1, 1) at(0, 0) at(4, 8)),
   scope [segment at(0, 0) at(1, 1), dot at(2, 3)] |>.shift (1, 2) |>.rotate (1 / 4) (1, 1)
     |>.scale 2 |>.named "in",
   polyline [.between at(0, 0) at(1, 5) (1 / 3), .corner at(1, 2) at(3, 4),
     .lineMeet at(0, 0) at(1, 1) at(0, 1) at(1, 0)]]

/-- The locations of the marks of a picture. -/
def locs (es : List (Elem Rat)) : List (List (Option (Rat × Rat))) :=
  ({ elems := es } : Picture Rat).plan.marks.map fun k => k.shape.locs.map SLoc.world?

/-- True if the elements in the coordinates of data have the locations of the scope. -/
def agrees (m : AxisMap Rat) (es : List (Elem Rat)) : Bool :=
  locs (m.elems es) == locs [scope es |>.xform m.xform]

/-- `AxisMap.locs_elems` applied to the elements of the parabola: the kernel decides its three
hypotheses. -/
theorem parabola_map :
    let es : List (Elem Rat) := [curve "f" (samples (fun x => x ^ 2) (-2) 2), dot at(1, 1)]
    let m := parabolaAxes.map
    ({ elems := m.elems es } : Picture Rat).plan.marks.map (·.shape.locs.map SLoc.world?) =
      ({ elems := [scope es |>.xform m.xform] } : Picture Rat).plan.marks.map
        (·.shape.locs.map SLoc.world?) :=
  AxisMap.locs_elems (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- An element with `n` scopes around it. -/
def deep : Nat → Elem Rat
  | 0 => dot at(1, 1)
  | n + 1 => scope [deep n]

/-! ### Series -/

/-- The parabola from -3 to 3, cut at the ordinates 0 and 4: the ends are the exact crossings with
its chords. -/
theorem cut_exact :
    ({ x := .every (-3) 3, y := .every 0 4 } : Axes Rat).cut
        [(-3, 9), (-1, 1), (0, -1), (1, 1), (3, 9)] =
      [[(-7 / 4, 4), (-1, 1), (-1 / 2, 0)], [(1 / 2, 0), (1, 1), (7 / 4, 4)]] := by
  decide +kernel

/-- A polyline that is outside has no part, one that is inside is itself, and one that touches the
border at a point has no part. -/
theorem cut_cases :
    let A : Axes Rat := { x := .every 0 2, y := .every 0 2 }
    A.cut [(3, 0), (3, 2)] = [] ∧ A.cut [(0, 0), (2, 2), (0, 2)] = [[(0, 0), (2, 2), (0, 2)]] ∧
      A.cut [(-1, 1), (1, 3)] = [] ∧ A.cut [(-1, 1), (3, 1)] = [[(0, 1), (2, 1)]] := by
  decide +kernel

/-- Every point of the parts is inside, for the axes of `parabola` and every polyline. -/
theorem cut_inside {ps l : List (Rat × Rat)} (hl : l ∈ parabolaAxes.cut ps) {p : Rat × Rat}
    (hp : p ∈ l) : (-2 ≤ p.1 ∧ p.1 ≤ 2) ∧ -1 ≤ p.2 ∧ p.2 ≤ 4 :=
  Axes.cut_mem parabolaAxes (by decide +kernel) (by decide +kernel) hl hp

/-- Each number is in one bin, and the last bin has its right edge. -/
theorem bins_count : binCounts [0, 1, 2, 3] [0, 1 / 2, 1, 2, 5 / 2, 3, 4] = [2, 1, 3] := by
  decide +kernel

/-- The axes of the histogram. -/
def binAxes : Axes Rat := { x := .every 0 4, y := .every 0 3 }

/-- A histogram. -/
def histogramPicture : Picture Rat :=
  binAxes.plot [histogram "h" [0, 1, 2, 4] [1, 3, 2]] |>.picture

/-- The same regions as bars. -/
def barsPicture : Picture Rat :=
  binAxes.plot [bars "h" [(1 / 2, 1), (3 / 2, 3)] (width := 1),
    bars "k" [(3, 2)] (width := 2)] |>.picture

/-- A horizontal bar has its base on the left. -/
theorem across_places :
    (binAxes.plot [bars "h" [(3, 1)] (across := true) (width := 1)]).picture.plan.marks.filterMap
      (fun mk => if mk.id == "h.b0" then some (mk.shape.locs.map SLoc.world?) else none) =
    [[some (0, 1 / 2), some (3, 1 / 2), some (3, 3 / 2), some (0, 3 / 2)]] := by decide +kernel

/-- Every place of the axes, with their labels, has no problem and hides nothing: high axes, a
second scale beside a reversed one, axes at a zero that is outside, and axes that are not drawn. -/
theorem places_clean :
    let a (p : AxisPlace) : Axis Rat :=
      { Axis.every 1 3 with place := p, label := "a", grid := true }
    ([.low, .high, .origin, .none].all fun p => [.low, .high, .origin, .none].all fun q =>
      let pic := (Axes.plot { x := a p, y := { a q with reversed := true }, y2 := some (a .low) }
        [curve "c" [(1, 1), (3, 2)]]).picture
      pic.problems == [] && pic.hidden == [] && pic.inexact == []) = true := by decide +kernel

/-- The locations of the filled marks, in one list. -/
def filled (pic : Picture Rat) : List (Option (Rat × Rat)) :=
  (pic.plan.marks.filter (·.style.fill.isSome)).flatMap (·.shape.locs.map SLoc.world?)

/-- A histogram is one mark with the places of the bars. -/
theorem histogram_places : histogramPicture.problems = [] ∧ histogramPicture.hidden = [] ∧
    filled histogramPicture = filled barsPicture ∧
    histogramPicture.plan.marks.length + 2 = barsPicture.plan.marks.length := by decide +kernel

/-! ### Functions -/

/-- The sine and the cosine at the quarter turns, and beyond a full turn. -/
theorem quarters : [0, 1 / 2, 1, 3 / 2, 2, -1 / 2, 9 / 2].map sinPi = [0, 1, 0, -1, 0, -1, 1] ∧
    [0, 1 / 2, 1, 3 / 2, 2].map cosPi = [1, 0, -1, 0, 1] := by decide +kernel

/-- The sine of 30 degrees, by the kernel; a tick at it needs no rounding. -/
theorem sixth : sinPi (1 / 6) = 1 / 2 ∧ cosPi (1 / 3) = 1 / 2 := by decide +kernel

/-- Every power of ten has its exponent, for each exponent. -/
theorem powers (n : Nat) : decades (10 ^ n) = n ∧ decades (1 / 10 ^ n) = -n :=
  ⟨decades_pow n, decades_inv_pow n⟩

/-- True if the rational function `f` is within `eps` of the floating-point one at the numbers. -/
def near (f : Rat → Rat) (g : Float → Float) (eps : Float) (xs : List Rat) : Bool :=
  xs.all fun x => (toFloat (f x) - g (toFloat x)).abs ≤ eps

/-! ### Trust -/

/-- The parabola as a figure. -/
@[figure] def linkedPlot : Picture Rat := parabola

/-- The parabola, written out. -/
theorem linkedPlot_spec : linkedPlot = parabola ∧ figure_pins% linkedPlot :=
  ⟨rfl, by figure_pins⟩

figure_links linkedPlot linkedPlot_spec

/-- info: "linked none none" -/
#guard_msgs in
#eval show MetaM String from do
  let c ← match ← linkClass ``linkedPlot ``linkedPlot_spec {} with
    | .ok .linked => pure "linked"
    | .ok _ => pure "of another class"
    | .error m => m.toString
  return s!"{c} {← compiledPictureProblem? ``parabola} {← compiledPictureProblem? ``twoScales}"

/-! ### Planted defects -/

/-- The texts of the problem `misused` of a picture. -/
def misuses {K : Type} [Scalar K] (pic : Picture K) : List String :=
  pic.problems.filterMap fun | .misused _ m => some m | _ => none

/-- Axes from 0 to 2. -/
def small : Axes Rat := { x := .every 0 2, y := .every 0 2 }

/-- The plot of elements on the small axes. -/
def onSmall (es : List (Elem Rat)) : Picture Rat := small.plot es |>.picture

/-- A tick of the parabola with the text of 1 at the number 3/2. -/
def wrongTick : Picture Rat :=
  let x := { parabolaAxes.x with ticks := parabolaAxes.x.ticks.map fun t =>
    if t.at_ == 1 then { t with at_ := 3 / 2 } else t }
  { parabolaAxes with x }.plot [dot at(1, 1) |>.named "P"] |>.picture

/-- The place of the tick with a wrong value is not that of its text. -/
theorem planted_tick :
    stand wrongTick "x-tick-3" ≠ some (parabolaAxes.map.apply (1, 0)) ∧
      stand wrongTick "x-tick-3" = some (parabolaAxes.map.apply (3 / 2, 0)) ∧
      place wrongTick "P" = place parabola "P" := by decide +kernel

/-- A tick outside its axis, a flat axis and a legend for no element are problems. -/
theorem planted_axes :
    misuses ({ small with x := { small.x with ticks := [⟨3, "3"⟩] } }.plot []).picture =
        [Axes.outsideTick] ∧
      misuses ({ small with x := .every 1 1 }.plot []).picture = [AxisMap.flatText] ∧
      misuses ({ small with y2 := some (.every 1 1) }.plot []).picture = [AxisMap.flatText] ∧
      misuses (small.plot [] (legend := [("f", "f")])).picture = [Axes.legendProblem "f"] := by
  decide +kernel

/-- Data outside the axes: a point, a line, a circle, an ellipse, a datum in a scope, and an element
after a named one that it hangs on. -/
def outsiders : List (List (Elem Rat)) :=
  [[dot at(3, 1)], [segment at(1, 1) at(1, -1 / 100)], [disk at(1, 1) (101 / 100)],
   [ellipse at(1, 1) at(3 / 2, 1) at(1, 21 / 10)],
   [points "p" [(1, 1), (1, 5 / 2)]], [coord "a" at(1, 1), dot (.shift "a" (2, 0))]]

/-- Data inside the axes: up to the border, a text at a place outside, and a named coordinate
outside. -/
def insiders : List (List (Elem Rat)) :=
  [[dot at(2, 0)], [segment at(0, 0) at(2, 2)], [disk at(1, 1) 1],
   [ellipse at(1, 1) at(3 / 2, 1) at(1, 2)],
   [node "t" "$t$" |>.pos at(3, 1)], [coord "a" at(3, 1)]]

/-- Each datum outside is a problem, unless the axes have `overflow`; the border is inside. -/
theorem planted_outside :
    (outsiders.all fun es => misuses (onSmall es) == [Axes.outsideText]) = true ∧
      (outsiders.all fun es =>
        misuses ({ small with overflow := true }.plot es).picture == []) = true ∧
      (insiders.all fun es => misuses (onSmall es) == []) = true := by decide +kernel

/-- An arc that ends outside the axes is refused, also when it is given by its sweep, and one that
ends inside is not. The scales are equal, because an arc has no exact image otherwise. -/
theorem planted_arcs :
    let on (ss : List (Seg (Coord Rat))) :=
      misuses ({ small with size := (4, 4) }.plot [draw (.segs ss)]).picture
    on [.move at(1, 1), .arc at(2, 1) at(3, 1) true] = [Axes.outsideText] ∧
      on [.move at(1, 1), .arcBy at(2, 1) (1 / 2)] = [Axes.outsideText] ∧
      on [.move at(0, 1), .arcBy at(1, 1) (1 / 2), .arcBy at(1, 0) (1 / 2)] =
        [Axes.outsideText] ∧
      on [.move at(1, 1), .arcBy at(3 / 2, 1) (1 / 2)] = [] ∧
      on [.move at(1, 1), .arcBy at(2, 1) (1 / 4), .arcBy at(2, 1) (-1 / 4)] = [] := by
  decide +kernel

/-- An angle of an eighth of a turn, from the first axis to the diagonal. -/
def eighth : List (Elem Rat) := [angleMark at(1, 0) at(0, 0) at(1, 1) |>.named "a"]

/-- The directions of the first and of the second ray of the angle mark `a`, from its vertex. -/
def rays (pic : Picture Rat) : List (Rat × Rat) :=
  match (pic.plan.marks.filter (·.id == "a")).flatMap (·.shape.locs.map SLoc.world?) with
  | [some a, some v, some b] => [Vec.vsub a v, Vec.vsub b v]
  | _ => []

/-- True if the second ray of the angle mark `a` is to the left of the first one: the mark, drawn
counterclockwise from its first ray, is less than half a turn. -/
def acute (pic : Picture Rat) : Bool :=
  match rays pic with
  | [a, b] => decide (0 < Vec.vcross a b)
  | _ => false

/-- An angle mark shows the angle of the data on reversed axes too: with one reversed axis its rays
change places, with two they do not. The map of the axes and the transformation of a scope agree. -/
theorem angle_reversed :
    ([(false, false), (true, false), (false, true), (true, true)].all fun (p, q) =>
      let A : Axes Rat :=
        { x := { small.x with reversed := p }, y := { small.y with reversed := q } }
      acute (A.plot eighth).picture &&
        acute { elems := [scope eighth |>.xform A.map.xform] } &&
        locs (A.map.elems eighth) == locs [scope eighth |>.xform A.map.xform]) = true ∧
      rays ({ small with x := { small.x with reversed := true } }.plot eighth).picture =
        [(-2, 3 / 2), (-2, 0)] := by decide +kernel

/-- Elements of the second vertical axis are a problem without one. -/
theorem planted_right :
    let es : List (Elem Rat) := [segment at(0, 0) at(1, 1) |>.named "s", dot at(9, 9)]
    ({ small with overflow := false }.plot [] (right := es)).picture.problems =
        [.misused "s" Axes.rightText, .misused "#15" Axes.rightText] ∧
      misuses ({ small with y2 := some (.every 0 2) }.plot [] (right := es)).picture =
        [Axes.outsideText] := by decide +kernel

/-- The problems of a point outside the axes and of a wrong name in a legend, in words. -/
def faultTexts : List String :=
  (onSmall [dot at(3, 1) |>.named "P"]).problemTexts ++
    (small.plot [curve "f" [(0, 0), (1, 1)]] (legend := [("g", "$g$")])).picture.problemTexts

/-- An arrow to the value of a bar has no problem and hides nothing; a bar itself is a path, at
which no arrow can end. -/
theorem arrow_to_bar :
    let p (to : String) : Picture Rat := (small.plot
      [bars "b" [(1 / 2, 1), (3 / 2, 3 / 2)], coord "a" at(1 / 2, 7 / 4)]).add
        [arrow "a" to] |>.picture
    (p "b.v1").problems = [] ∧ (p "b.v1").hidden = [] ∧ (p "b.b1").problems ≠ [] ∧
      place (p "b.v1") "b.v1" = some (3, 9 / 4) ∧
      place (small.plot [bars "b" [(3 / 2, 1)] (across := true)]).picture "b.v0" =
        some (3, 3 / 2) := by decide +kernel

/-- Decimal texts: rounded to the nearest, with the zeros of the places. -/
theorem decimals : [1 / 10, 1, -3 / 2, 0, -1 / 1000, 1999 / 1000].map (decimalText 2) =
      ["$0.10$", "$1.00$", "$-1.50$", "$0.00$", "$0.00$", "$2.00$"] ∧
    [5 / 2, -7].map (decimalText 0) = ["$3$", "$-7$"] ∧
    decimalText 3 (1 / 20) = "$0.050$" := by decide +kernel

/-- A bend has no exact image in unequal scales, and has one in equal scales. -/
theorem planted_bend :
    let es : List (Elem Rat) := [segment at(0, 0) at(1, 1) |>.bend]
    misuses (onSmall es) = [AxisMap.inexactText] ∧
      misuses ({ small with size := (3, 3) }.plot es).picture = [] := by decide +kernel

/-- Bars over a text on their layer hide it; bars where `bars` puts them do not. -/
theorem planted_bars :
    let t : Elem Rat := node "t" "$t$" |>.pos at(1, 1 / 2)
    (onSmall [t, bars "b" [(1, 1)] |>.onLayer .main]).hidden ≠ [] ∧
      (onSmall [t, bars "b" [(1, 1)]]).hidden = [] := by decide +kernel

/-- A region that covers whole grid lines hides them; the same region without a grid hides
nothing. -/
theorem planted_area :
    let es : List (Elem Rat) := [area "a" [(0, 2), (2, 2)]]
    (({ small with x := { small.x with grid := true } }.plot es).picture).hidden ≠ [] ∧
      (onSmall es).hidden = [] := by decide +kernel

/-- Too few edges, a value without a logarithm, and a name that the axes have. -/
theorem planted_series :
    misuses (onSmall [histogram "h" [0, 1] [1, 1]]) = [histogramText] ∧
      misuses (onSmall [decadePoints "d" [(1, 0)]]) = [decadeText] ∧
      .duplicateName "x-tick-0" ∈ (onSmall [coord "x-tick-0" at(1, 1)]).problems := by
  decide +kernel

/-! ### Checks of compiled code -/

/-- The pictures to look at. -/
def pictures : List (String × Picture Rat) :=
  [("parabola", parabola), ("two-scales", twoScales), ("degrees", degrees), ("waves", waves),
   ("decay", decay), ("line", line), ("histogram", histogramPicture)]

/-- A line through the stroke of the tick 1 of an axis. -/
def crossedTick : Picture Rat :=
  Axes.plot { x := .every 0 2, y := { Axis.every (-1) 1 with place := .low } }
    [segment at(0, 1) at(2, 1)] |>.add [segment at(2, 0) (.nudge at(2, 0) (0, -3))]
    |>.picture

/-- The checks of this module. -/
def checks : Array (String × Bool) :=
  let xs := (List.range 101).map fun (i : Nat) => (i : Rat) / 25 - 2
  let vs := (List.range 60).map fun (i : Nat) => ((i * i * i + 1 : Nat) : Rat) / 997
  #[("axes: the elements of every kind have the places of the scope, in unequal scales",
      agrees ⟨3 / 7, 1 / 40, 2, -1⟩ (everything.filter (·.name != "X"))),
    ("axes: and in equal scales", agrees ⟨3 / 7, 3 / 7, 2, -1⟩ everything),
    ("axes: and in opposite scales", agrees ⟨3 / 7, -3 / 7, 2, -1⟩ everything),
    ("axes: a scope at the greatest depth has no room for the map, as `locs_elems` supposes",
      agrees ⟨2, 2, 0, 0⟩ [deep (maxDepth - 1)] && !agrees ⟨2, 2, 0, 0⟩ [deep maxDepth]),
    ("axes: the sine is within 1e-11 of the floating-point one",
      near sinPi (fun x => (3.141592653589793 * x).sin) 1e-11 xs),
    ("axes: the cosine is", near cosPi (fun x => (3.141592653589793 * x).cos) 1e-11 xs),
    ("axes: the decades are within 1e-7 of the floating-point logarithm",
      near decades Float.log10 1e-7 vs),
    ("axes: a bound that is too small is seen", !near decades Float.log10 1e-12 vs),
    ("axes: the problems of the axes in words", faultTexts ==
      ["the node P: it has a point outside the axes",
        "the node legend-text-0 (\"$g$\"): the legend names g, which no element of the plot has"]),
    ("axes: a mark that is not seen is told with the element next to it",
      !crossedTick.visibility.isEmpty && crossedTick.visibility.any fun s =>
        (s.splitOn "#3 (path before x-tick-1): ").length == 2),
    ("axes: a floating-point number is read exactly", [0.1, -3.75, 0, 1e-300, 1e300].all fun x =>
      toFloat (Impl.ratOfFloat x) == x),
    ("axes: a curve of a Float function is an illustration, and one with no value a problem",
      misuses (onSmall [sampledFloat "f" Float.sqrt 0 2]) == [] &&
        misuses (onSmall [sampledFloat "f" (fun x => x / x) 0 2]) == [floatText]),
    ("axes: rounded curves are illustrations, and exact ones are not",
      (waves.plan.marks.filter (·.illustration.isSome)).map (·.id) == ["sin", "cos"] &&
        parabola.plan.marks.all (·.illustration.isNone))] ++
  (pictures.map fun (n, p) =>
    (s!"axes: every mark of {n} is seen, in both themes", p.visibility.isEmpty)).toArray ++
  (pictures.map fun (n, p) =>
    (s!"axes: {n} has no problem", p.problems.isEmpty)).toArray

/-- Writes the pictures of the checks as PNG files into the folder `dir`, to look at. -/
def writeFiles (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dir
  for (name, pic) in pictures do
    match pic.toPng with
    | .ok bytes => IO.FS.writeBinFile (dir / s!"axes-{name}.png") bytes
    | .error e => throw (.userError e)

end PILeanTest.AxesChecks
