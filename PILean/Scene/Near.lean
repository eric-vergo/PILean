/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture.Length

/-!
# Rational values near numbers that the field does not hold

A camera that follows an object needs a point for its center at every time. When the field of the
scene holds the center of the object, the scene core uses that number. When it does not (a turn by
a fifth of a turn over the rationals, a place on a curve by its length), the functions of this
module give a rational number near it, and the value that they give is marked (`Spot.near`), so
that the scene lists it as an illustration.

Every function uses the arithmetic of the field and of the rationals only: no floating point, and
the same result on every machine. No theorem states a bound of the errors; the checks of
`PILeanTest.SceneCamera` measure them.

## Main definitions

* `Near.rat`: the rational value of a number of the field, by its continued fraction; exact for a
  rational whose continued fraction has at most `Near.quotients` terms.
* `Near.unit`: the direction of a turn; `Near.sqrt`: a square root; `Near.turnOf`: the turn of a
  direction.
* `Spot`: a point with the mark `near`.
* `Near.Piece`, `Near.pieces`: the segments of a path as functions.
* `Near.pointAt`: the point at a fraction of the length of a path of pieces.
* `Near.carryBy`, `Near.uncarryBy`: a point carried by the steps of a transformation, and back.
* `Near.Num`, `Near.meets`: the meeting points of two paths.
-/

namespace PILean.Scene

open Picture Vec Picture.Impl

/-- A point of the field, and whether it is only near the point that it stands for. -/
structure Spot (K : Type) where
  /-- The point. -/
  point : K × K
  /-- True if the field does not hold the point that is meant: `point` is a value near it. -/
  near : Bool := false
  deriving DecidableEq, Repr

namespace Near

/-- The denominator of the grid on which the approximations are rounded, `2 ^ 90`. -/
def grid : Nat := 2 ^ 90

/-- The number rounded down to the grid. -/
def round (q : Rat) : Rat := mkRat (q * (grid : Rat)).floor grid

section Field

variable {K : Type} [Scalar K]

/-- True if the rational `q` is at most the number `x`. -/
def le (q : Rat) (x : K) : Bool := !Scalar.pos (Scalar.ofRat q - x)

/-- The least `i` below `i₀ + fuel` with `x < 2 ^ i`, from `i₀`. -/
def bits (x : K) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i => if le ((2 ^ i : Nat) : Rat) x then bits x fuel (i + 1) else i

/-- The greatest natural number at most `x` with the bits below `i`, added to `n`. -/
def floorGo (x : K) : Nat → Nat → Nat
  | 0, n => n
  | i + 1, n => floorGo x i (if le ((n + 2 ^ i : Nat) : Rat) x then n + 2 ^ i else n)

/-- The integer part of a number that is not negative and is below `2 ^ 256`. -/
def floor (x : K) : Nat := floorGo x (bits x 256 0) 0

/-- The most terms of a continued fraction that `Near.rat` reads. -/
def quotients : Nat := 48

/-- The continued fraction of a number that is not negative, to `fuel` terms after the first. -/
def ratGo : Nat → K → Rat
  | 0, x => (floor x : Rat)
  | fuel + 1, x =>
    let n := floor x
    let r := x - Scalar.ofRat (n : Rat)
    if Scalar.isZero r then (n : Rat)
    else
      let y := ratGo fuel (one / r)
      if y = 0 then (n : Rat) else (n : Rat) + 1 / y

/-- A rational number near `x`: the convergent of its continued fraction after `quotients`
terms. For a rational with no more terms it is the number itself. -/
def rat (x : K) : Rat :=
  if Scalar.isZero x then 0
  else if Scalar.pos x then ratGo quotients x else -ratGo quotients (-x)

/-- The rational point near a point of the field. -/
def ratPoint (p : K × K) : Rat × Rat := (rat p.1, rat p.2)

end Field

/-! ### Directions and lengths -/

/-- A rational near `2π`: 39 decimals. -/
def twoPi : Rat := mkRat 6283185307179586476925286766559005768394 (10 ^ 39)

/-- The cosine and the sine of a rational `x` with `|x| ≤ π / 4`, by their power series to the
term `x ^ 24`, rounded to the grid. -/
def cosSin (x : Rat) : Rat × Rat :=
  let x2 := round (x * x)
  let series (first : Nat) : Rat :=
    (List.range 12).foldl (fun (acc : Rat) i =>
      -- the factor `x² / (n (n + 1))` of the terms, from the last to the first
      let n := first + 2 * (11 - i)
      round (1 - x2 / ((n * (n + 1) : Nat) : Rat) * acc)) 1
  (series 1, round (x * series 2))

/-- A rational direction near the turn `t`, exact at the quarter turns. -/
def unit (t : Turn) : Rat × Rat :=
  let k := (t * 4 + 1 / 2).floor
  let r := t - (k : Rat) / 4
  let (c, s) := if r = 0 then (1, 0) else cosSin (round (twoPi * r))
  match k % 4 with
  | 0 => (c, s)
  | 1 => (-s, c)
  | 2 => (-c, -s)
  | _ => (s, -c)

/-- A rational near the square root of a number that is not negative, from below. -/
def sqrt (q : Rat) : Rat :=
  if q ≤ 0 then 0 else mkRat (natSqrt (q * ((grid * grid : Nat) : Rat)).floor.toNat) grid

/-- A rational near the distance of two points. -/
def dist (p q : Rat × Rat) : Rat :=
  let d := vsub q p
  sqrt (d.1 * d.1 + d.2 * d.2)

/-- The halvings by which `turnOf` finds a turn inside a quarter turn. -/
def halvings : Nat := 48

/-- The turn of the direction `v`, from 0 up to 1 (0 for the zero vector): its quarter, then
`halvings` halvings of the quarter by the sign of a cross product. -/
def turnOf (v : Rat × Rat) : Turn :=
  let (q, w) : Rat × (Rat × Rat) :=
    if 0 < v.1 ∧ 0 ≤ v.2 then (0, v)
    else if v.1 ≤ 0 ∧ 0 < v.2 then (1 / 4, (v.2, -v.1))
    else if v.1 < 0 ∧ v.2 ≤ 0 then (1 / 2, (-v.1, -v.2))
    else if 0 ≤ v.1 ∧ v.2 < 0 then (3 / 4, (-v.2, v.1))
    else (0, (1, 0))
  -- `w` is in the first quarter, its vertical coordinate at least zero
  if w.2 = 0 then q
  else
    q + ((List.range halvings).foldl (fun (lo, step) _ =>
      let mid := lo + step
      if 0 ≤ vcross (unit mid) w then (mid, step / 2) else (lo, step / 2))
      ((0 : Rat), (1 / 8 : Rat))).1

/-! ### Paths as functions -/

section Field

variable {K : Type} [Scalar K]

/-- The point `p` turned by `t` about `o`: exact when the field holds the turn or `p` is `o`,
else near. -/
def rotate (t : Turn) (o p : K × K) : Spot K :=
  if veq o p then ⟨p, false⟩
  else match Geo.rotate? t o p with
    | some q => ⟨q, false⟩
    | none =>
      let u := unit t
      ⟨Geo.rotateBy (Scalar.ofRat u.1, Scalar.ofRat u.2) o p, true⟩

/-- A segment of a path as a function from `[0, 1]`: a line, or a curve. -/
structure Piece (K : Type) where
  /-- The point at a parameter from 0 to 1. -/
  point : Rat → K × K
  /-- True if the segment is straight and equal steps of the parameter are equal lengths. -/
  straight : Bool := false

/-- The straight piece from `a` to `b`. -/
def linePiece (a b : K × K) : Piece K := ⟨vlerp a b, true⟩

/-- The arc about `o` from `a` through the turn `sweep`. -/
def arcPiece (o a : K × K) (sweep : Turn) : Piece K :=
  ⟨fun u => (rotate (sweep * u) o a).point, false⟩

/-- The cubic curve with four control points. -/
def cubicPiece (a b c d : K × K) : Piece K :=
  ⟨fun u =>
    let v := 1 - u
    let w (x : Rat) (p : K × K) : K × K := vsmul (Scalar.ofRat x) p
    vadd (vadd (w (v * v * v) a) (w (3 * v * v * u) b))
      (vadd (w (3 * v * u * u) c) (w (u * u * u) d)), false⟩

/-- The conic with three control points and the weight `m`; a quadratic curve for `m = 1`. -/
def conicPiece (a b c : K × K) (m : Rat) : Piece K :=
  ⟨fun u =>
    let v := 1 - u
    let (x, y, z) := (v * v, 2 * m * v * u, u * u)
    let s := x + y + z
    let w (x : Rat) (p : K × K) : K × K := vsmul (Scalar.ofRat (if s = 0 then 0 else x / s)) p
    vadd (vadd (w x a) (w y b)) (w z c), false⟩

/-- The pieces of the segments `ss` from the current point `cur` of a subpath that starts at
`start`: the pieces that are drawn, in order. -/
def pieces : List (Seg (K × K)) → K × K → K × K → List (Piece K)
  | [], _, _ => []
  | .move c :: ss, _, _ => pieces ss c c
  | .line c :: ss, cur, start => linePiece cur c :: pieces ss c start
  | .hv c :: ss, cur, start =>
    linePiece cur (c.1, cur.2) :: linePiece (c.1, cur.2) c :: pieces ss c start
  | .vh c :: ss, cur, start =>
    linePiece cur (cur.1, c.2) :: linePiece (cur.1, c.2) c :: pieces ss c start
  | .quad b c :: ss, cur, start => conicPiece cur b c 1 :: pieces ss c start
  | .cubic b b' c :: ss, cur, start => cubicPiece cur b b' c :: pieces ss c start
  | .conic b c w :: ss, cur, start => conicPiece cur b c w :: pieces ss c start
  | .bend c by_ :: ss, cur, start =>
    let b := vadd (vlerp cur c (1 / 2)) (vsmul (Scalar.ofRat (2 * by_)) (vperp (vsub c cur)))
    conicPiece cur b c 1 :: pieces ss c start
  | .outIn c out in_ loose :: ss, cur, start =>
    -- the distance of the control points, as `PILean.Picture.Place` has it
    let d := dist (ratPoint cur) (ratPoint c) * (3915 / 10000) * loose
    let toward (t : Turn) (p : K × K) : K × K :=
      let u := unit t
      vadd p (Scalar.ofRat (d * u.1), Scalar.ofRat (d * u.2))
    cubicPiece cur (toward out cur) (toward in_ c) c :: pieces ss c start
  | .arc o to ccw :: ss, cur, start =>
    let turn (p : K × K) : Turn := turnOf (ratPoint (vsub p o))
    let gap := turn to - turn cur
    let up := gap - (gap.floor : Rat)
    let sweep := if ccw then up else if up = 0 then 0 else up - 1
    let a := arcPiece o cur sweep
    a :: pieces ss (a.point 1) start
  | .arcBy o sweep :: ss, cur, start =>
    let a := arcPiece o cur sweep
    a :: pieces ss (a.point 1) start
  | .circle o c ccw :: ss, _, _ => arcPiece o c (if ccw then 1 else -1) :: pieces ss c c
  | .ellipse o a b :: ss, _, _ =>
    ⟨fun u =>
      let e := unit u
      vadd o (vadd (vsmul (Scalar.ofRat e.1) (vsub a o)) (vsmul (Scalar.ofRat e.2) (vsub b o))),
      false⟩ :: pieces ss a a
  | .close :: ss, cur, start =>
    if veq cur start then pieces ss start start
    else linePiece cur start :: pieces ss start start

/-- The chords by which a curve is measured. -/
def chords : Nat := 32

/-- The lengths of the piece, of its image under `f`, from its start to each of its steps: one
step for a straight piece and `chords` for a curve. -/
def Piece.measure (q : Piece K) (f : K × K → K × K) : List Rat :=
  let n := if q.straight then 1 else chords
  let ps := (List.range (n + 1)).map fun (i : Nat) =>
    ratPoint (f (q.point ((i : Rat) / (n : Rat))))
  ((ps.zip ps.tail).foldl (fun (acc : List Rat × Rat) (a, b) =>
    let l := acc.2 + dist a b
    (l :: acc.1, l)) ([0], 0)).1.reverse

/-- The parameter at the length `x` of a piece whose lengths at equal steps are `ls`: the step in
which the length is reached, and the fraction of it. -/
def paramAt (ls : List Rat) (x : Rat) : Rat :=
  let n := ls.length - 1
  let rec go : List Rat → Nat → Rat
    | a :: b :: rest, i =>
      if x ≤ b then ((i : Rat) + if b ≤ a then 0 else (x - a) / (b - a)) / (n : Rat)
      else go (b :: rest) (i + 1)
    | _, _ => 1
  if x ≤ 0 then 0 else go ls 0

/-- The point at the fraction `t` of the length of the images of the pieces under `f`; `none` for
no piece. A fraction below 0 or above 1 gives the start or the end. -/
def pointAt (qs : List (Piece K)) (f : K × K → K × K) (t : Rat) : Option (K × K) :=
  let t := clamp01 t
  let ms := qs.map fun q => (q, q.measure f)
  let len (ls : List Rat) : Rat := ls.getLast?.getD 0
  let total := ms.foldl (fun acc m => acc + len m.2) 0
  let rec go : List (Piece K × List Rat) → Rat → Option (K × K)
    | [], _ => none
    | [(q, ls)], x => some (f (q.point (paramAt ls x)))
    | (q, ls) :: m :: ms, x =>
      if x ≤ len ls then some (f (q.point (paramAt ls x))) else go (m :: ms) (x - len ls)
  go ms (t * total)

end Field

/-! ### Steps of a transformation, there and back -/

section Steps

variable {K : Type} [Scalar K]

/-- The image of the point under a step of a transformation that is not an `origin` step. -/
def step (x : Spot K) : Xform.Step K → Option (Spot K)
  | .shift v => some { x with point := vadd x.point v }
  | .scale sx sy => some { x with point := (sx * x.point.1, sy * x.point.2) }
  | .rotate q o =>
    let y := rotate q o x.point
    some { y with near := x.near || y.near }
  | .reflect a b => if veq a b then none else some { x with point := Geo.reflectLine x.point a b }
  | .matrix a b c d =>
    some { x with point := (a * x.point.1 + c * x.point.2, b * x.point.1 + d * x.point.2) }
  | .origin _ => none

/-- The step that undoes a step that is not an `origin` step, when there is one. -/
def undo : Xform.Step K → Option (Xform.Step K)
  | .shift v => some (.shift (vneg v))
  | .scale sx sy =>
    if Scalar.isZero sx || Scalar.isZero sy then none else some (.scale (one / sx) (one / sy))
  | .rotate q o => some (.rotate (-q) o)
  | .reflect a b => some (.reflect a b)
  | .matrix a b c d =>
    let e := a * d - b * c
    if Scalar.isZero e then none else some (.matrix (d / e) (-b / e) (-c / e) (a / e))
  | .origin _ => none

/-- The linear part of a step, as a step about the origin; `none` for a translation. -/
def linear : Xform.Step K → Option (Xform.Step K)
  | .shift _ | .origin _ => none
  | .rotate q _ => some (.rotate q origin)
  | .reflect a b => some (.reflect origin (vsub b a))
  | s => some s

/-- The steps before the last place that an `origin` step gives, and that step with the steps after
it. -/
def splitOrigin (ss : List (Xform.Step K)) :
    List (Xform.Step K) × Option (Coord K × List (Xform.Step K)) :=
  match ss with
  | [] => ([], none)
  | .origin c :: rest => ([], some (c, rest))
  | s :: rest => let (a, b) := splitOrigin rest; (s :: a, b)

/-- The point `x` carried by the steps, the first step first. An `origin` step puts the origin at
the place that `seat` gives for its coordinate in the coordinates of the steps after it, and those
steps then act on the direction of the point only, as in the picture core (`OnPage.frame`). -/
def carryBy (seat : List (Xform.Step K) → Coord K → Option (Spot K)) (ss : List (Xform.Step K))
    (x : Spot K) : Option (Spot K) :=
  let (pre, post) := splitOrigin ss
  (pre.foldlM step x).bind fun y =>
    match post with
    | none => some y
    | some (c, rest) =>
      ((rest.filterMap linear).foldlM step y).bind fun z => (seat rest c).map fun o =>
        ⟨vadd z.point o.point, z.near || o.near⟩

/-- The point that the steps carry to `y` (`carryBy`), when there is one. -/
def uncarryBy (seat : List (Xform.Step K) → Coord K → Option (Spot K)) (ss : List (Xform.Step K))
    (y : Spot K) : Option (Spot K) :=
  let back (ss : List (Xform.Step K)) (y : Spot K) : Option (Spot K) :=
    ss.reverse.foldlM (fun y s => (undo s).bind (step y)) y
  let (pre, post) := splitOrigin ss
  match post with
  | none => back pre y
  | some (c, rest) =>
    (seat rest c).bind fun o =>
      (back (rest.filterMap linear) ⟨vsub y.point o.point, y.near || o.near⟩).bind (back pre)

end Steps

/-! ### Meeting points near those that the field does not hold -/

/-- A rational that stands for a number near it, with the arithmetic rounded to the grid, square
roots of all numbers that are not negative, and the directions of all turns. Two of them are equal
when they are nearer than `Num.close`. -/
structure Num where
  /-- The value. -/
  val : Rat
  deriving DecidableEq, Repr

/-- The distance below which two numbers are taken as equal. -/
def Num.close : Rat := 1 / 10 ^ 18

instance : Scalar Num where
  add x y := ⟨round (x.val + y.val)⟩
  sub x y := ⟨round (x.val - y.val)⟩
  mul x y := ⟨round (x.val * y.val)⟩
  div x y := ⟨round (x.val / y.val)⟩
  neg x := ⟨-x.val⟩
  ofRat q := ⟨round q⟩
  isZero x := -Num.close < x.val && x.val < Num.close
  pos x := Num.close ≤ x.val
  sqrt? x := if x.val ≤ -Num.close then none else some ⟨sqrt x.val⟩
  unit? t := let u := unit t; some (⟨u.1⟩, ⟨u.2⟩)

/-- Curves of points near those of a path, each from `[0, 1]`, and whether it is straight. -/
abbrev Arcs := List ((Rat → Rat × Rat) × Bool)

/-- The curves of the images of the segments `ss` under the affine map `f`. The coordinates and the
map are read once as rationals, and the points of the curves are computed from these. -/
def arcsOf {K : Type} [Scalar K] (ss : List (Seg (K × K))) (f : K × K → K × K) : Arcs :=
  let at_ (x y : Rat) : Rat × Rat := ratPoint (f (Scalar.ofRat x, Scalar.ofRat y))
  let o := at_ 0 0
  let (a, b) := (vsub (at_ 1 0) o, vsub (at_ 0 1) o)
  (pieces (ss.map (·.map ratPoint)) (0, 0) (0, 0)).map fun q =>
    (fun u =>
      let (x, y) := q.point u
      (round (o.1 + x * a.1 + y * b.1), round (o.2 + x * a.2 + y * b.2)), q.straight)

/-- The lower left and the upper right corner of a box. -/
abbrev Range := (Rat × Rat) × (Rat × Rat)

/-- True if the boxes are apart by more than a quarter of the sums of their sides. -/
def apart (p q : Range) : Bool :=
  let far (x₀ x₁ y₀ y₁ : Rat) : Bool :=
    let room := (x₁ - x₀ + y₁ - y₀) / 4
    x₁ + room < y₀ || y₁ + room < x₀
  far p.1.1 p.2.1 q.1.1 q.2.1 || far p.1.2 p.2.2 q.1.2 q.2.2

/-- A step of a curve: its first parameter, its ends, and the box of these. -/
structure Chord where
  /-- The parameter at the start. -/
  param : Rat
  /-- The start. -/
  start : Rat × Rat
  /-- The end. -/
  stop : Rat × Rat
  /-- The box around the start and the end. -/
  box : Range

/-- The steps of a curve, eight of them together with the box around these, and the length of a step
in the parameter. -/
def chordsOf (q : (Rat → Rat × Rat) × Bool) : List (Range × List Chord) × Rat :=
  let n := if q.2 then 1 else chords
  let xs := (List.range (n + 1)).map fun (i : Nat) =>
    ((i : Rat) / (n : Rat), q.1 ((i : Rat) / (n : Rat)))
  let cs : List Chord := (xs.zip xs.tail).map fun ((x, a), _, b) =>
    ⟨x, a, b, ((min a.1 b.1, min a.2 b.2), (max a.1 b.1, max a.2 b.2))⟩
  let join (p q : Range) : Range :=
    ((min p.1.1 q.1.1, min p.1.2 q.1.2), (max p.2.1 q.2.1, max p.2.2 q.2.2))
  let groups := (List.range ((n + 7) / 8)).filterMap fun i =>
    match (cs.drop (8 * i)).take 8 with
    | [] => none
    | c :: ds => some (ds.foldl (fun b d => join b d.box) c.box, c :: ds)
  (groups, 1 / (n : Rat))

/-- The parameters at which the segment from `a` to `b` and the segment from `c` to `d` meet, with
an eighth of room at the ends. -/
def cross (a b c d : Rat × Rat) : Option (Rat × Rat) :=
  let (r, s, w) := (vsub b a, vsub d c, vsub c a)
  let den := vcross r s
  if den = 0 then none
  else
    let (x, y) := (vcross w s / den, vcross w r / den)
    if -1 / 8 ≤ x ∧ x ≤ 9 / 8 ∧ -1 / 8 ≤ y ∧ y ≤ 9 / 8 then some (x, y) else none

/-- The parameters near `(x, y)` at which the curves `f` and `g` meet, by at most `fuel` steps of
Newton's method; it ends after a step below `10 ^ -10`, whose error is of the order of its square.
-/
def solve (f g : Rat → Rat × Rat) : Nat → Rat → Rat → Rat × Rat
  | 0, x, y => (x, y)
  | fuel + 1, x, y =>
    let e : Rat := 1 / 2 ^ 24
    let slope (f : Rat → Rat × Rat) (x : Rat) : Rat × Rat :=
      let v := vsub (f (x + e)) (f (x - e))
      (v.1 / (2 * e), v.2 / (2 * e))
    let (r, s, w) := (slope f x, slope g y, vsub (g y) (f x))
    let den := vcross r s
    if den = 0 then (x, y)
    else
      let (dx, dy) := (round (vcross w s / den), round (vcross w r / den))
      let small (d : Rat) : Bool := -1 / 10 ^ 10 < d && d < 1 / 10 ^ 10
      if small dx && small dy then (x + dx, y + dy) else solve f g fuel (x + dx) (y + dy)

/-- The points at which the curves `ps` meet the curves `qs`, in the order of `ps`, each once. Two
curves that touch without crossing can be missed. -/
def meets (ps qs : Arcs) : List (Rat × Rat) :=
  let qs' := qs.map fun q => (q, chordsOf q)
  let found := ps.flatMap fun p =>
    let (cs, h) := chordsOf p
    let pairs (q : List (Range × List Chord)) : List (Chord × Chord) :=
      cs.flatMap fun (_, cs) => cs.flatMap fun c => q.flatMap fun (b, ds) =>
        if apart c.box b then [] else (ds.filter fun d => !apart c.box d.box).map (c, ·)
    let xs := qs'.flatMap fun (q, ds, k) => (pairs ds).filterMap fun (⟨x, a, b, _⟩, ⟨y, c, d, _⟩) =>
      (cross a b c d).bind fun (u, v) =>
        let (x, y) := solve p.1 q.1 (if p.2 && q.2 then 1 else 6) (x + h * u) (y + k * v)
        let inside (x : Rat) : Bool := -1 / 10 ^ 9 ≤ x && x ≤ 1 + 1 / 10 ^ 9
        if inside x && inside y && dist (p.1 x) (q.1 y) < 1 / 10 ^ 9 then some (x, p.1 x) else none
    let sorted := xs.foldl (fun acc x => let (a, b) := acc.partition (·.1 ≤ x.1); a ++ x :: b) []
    sorted.map (·.2)
  found.foldl (fun acc x => if acc.any (dist x · < 1 / 10 ^ 8) then acc else acc ++ [x]) []

end Near

end PILean.Scene
