/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanTest.SceneCamera
import PILeanTest.SceneChecks

/-!
# Checks of followed cameras, insets, trails, numbers and effects

The places that the scene core computes are compared with the places at which the renderer draws:
the center of the view with the drawn center of the object that the camera follows, and the end of
a trail with the drawn center of its object. The renderer places an object by its own way (floating
point, `PILean.Picture.Place`), so the two agree only when both are right.

## Main definitions

* `checks`: the checks, by name.
* `drawnAt`, `followError`, `trailError`: the places that the renderer draws, and their distances
  from those of the scene core.

## Changes that the checks catch

Each line is one change to a rule of the scene core or of the drawing, for which a check of this
module fails (for `R04` to `R06` and `P33`, a check of `PILeanTest.PictureRender`).

* C01 cameraOf: a camera that follows looks at the present place after its clip
* C02 Camera.look: the rest of the center is dropped
* C03 Camera.look: the mark near is dropped
* C04 Camera.act: a move to a frame keeps the rest of the center
* C05 Camera.view: the rest of the center is not in the view
* C06 Watch.steps: the moves of the scopes around do not count
* C07 Delta.moveSteps: the place on a path does not count
* C08 Scene.prepare: an inset gets the moves of the scene's camera
* C09 Inset.lens: the camera of the inset is not read
* C10 Scene.floatingAt: a view that is near its object is not listed after the clip
* C11 steadyIn: a turn that has not ended counts as steady
* C12 Cue.row?: a camera that follows is always exact
* C13 Scene.problems: an object without a center can be followed
* C14 Scene.problems: the aspect of an inset is not read
* C15 inset: the aspect of the page is not used
* T01 Prepared.trace: the end of a part has the clips that start then
* T02 Prepared.trace: a change with no duration does not lift the pen
* T03 Prepared.stretch: a turn that runs with another clip is an arc
* T04 Prepared.stretch: an arc is by the whole turn of its clip
* T05 keepsArcs: a scaling by two factors keeps arcs
* T06 Prepared.trailAt: a sampled trail does not say so
* T07 Prepared.trailAt: the oldest part of a fading trail is the darkest
* T08 Prepared.trailAt: the end of a trail is not read
* T09 withTrails: a trail is drawn after its object
* T10 Prepared.trace: a part of a path is not shifted with the point
* T11 Prepared.stretch: the center of an arc is not carried by the scopes
* T12 stirring: the clips of the scopes around do not move the point
* T13 Prepared.jumpsAt: a clip along a path does not lift the pen
* T14 Prepared.jumpsAt: every clip along a path lifts the pen
* N01 shownDigits: a half is rounded down
* N02 decimalText: the zeros after the point are dropped
* N03 decimalText: a zero has a sign
* E01 Act.step: an effect runs at its end
* E02 withEffects: the drawing of an effect is not an illustration
* E03 Effect.overlay: the box is of the object without its moves
* E04 Effect.overlay: a circumscribed line is not undone
* E05 Effect.overlay: the flash does not leave at the end
* E06 pulseAt: the pulse stays in the middle
* E07 WaveAt.move: the place on the width is not read
* E08 Act.step: the fill of borderThenFill comes with the outline
* E09 spinIn: the object does not end in its own pose
* E10 Scene.problems: effects on one object overlap
* E11 Effect.problem?: the numbers of an effect are not read
* R01 Near.rat: the continued fraction has 4 terms
* R02 Near.unit: the second quarter has the wrong sign
* R03 Near.paramAt: a place inside a chord is at its start
* R04 Impl.viewMap: the region is not magnified
* R05 Impl.lensShapes: what is under the box is seen
* R06 Impl.viewMap: a region with no area is no error
* P01 Near.carryBy: the scopes around move the place on a path a second time
* P02 Prepared.inside: a polar point is always exact
* P03 referIn: the name of a scope around does not count
* P04 Watch.outer: a wrapper does not move the end that a name gives
* P06 Prepared.legAt: the subpath is always the first
* P07 Prepared.trace: every subpath is cut at the same fractions
* P08 Scene.prepare: the names of a trail begin with p
* P09 Elem.hull: the line is around the points of the path
* P10 Effect.overlay: the names of the overlay are fixed
* P11 steadyFrom: a former turn about the center does not count after a change of shape
* P12 steadyFrom: a place that other elements give is always steady
* P13 growing: an object can grow from nothing
* P14 Scene.untracked: an unknown value is not reported
* P15 Clip.inView: a clip without a camera move is accepted
* P16 Scene.problems: moves of one camera that do not go together are not reported
* P17 CameraAct.against: a camera that follows cannot zoom
* P18 Scene.problems: the object is named in place of its path
* P19 Prepared.trace: the pen stays down between two subpaths
* P20 Near.meets: the points are in the order of their finding
* P21 Near.meets: the points are those of the chords
* P22 Prepared.meetAt: a reflected arc keeps its sense
* P23 keepsCircles: a scaling by two factors keeps circles
* P24 Watch.ctr: a corner is by the axes of its scope
* P25 stirring: a change of a tracked value moves no dependent element
* P26 Prepared.stretch: a place that other elements give is not sampled
* P27 Prepared.stretch: a point on a path in a scope that moves is not sampled
* P28 Prepared.trailPoint: a place that needs other elements is a coordinate under the moves
* P29 Prepared.watches: the elements that a watched one names are not watched
* P30 Scene.pictureOf: fixed objects move with the camera
* P31 Inset.lens: the marks are magnified with the region
* P32 Inset.lens: an inset is on the page at all times
* P33 Curve.arcBy: an arc is at most one turn
-/

namespace PILeanTest.SceneCameraChecks

open PILean PILean.Picture PILean.Scene PILean.Exact PILeanTest.SceneCamera

/-! ### Places of the drawing -/

/-- `n + 1` times at equal steps from `a` to `b`. -/
def steps (a b : Rat) (n : Nat) : List Rat :=
  (List.range (n + 1)).map fun (i : Nat) => a + (b - a) * ((i : Rat) / (n : Rat))

/-- The item of the mark `id` in the drawing of the scene at the time `t`, and the points to a unit
of the world. -/
def drawnAt (s : Scene Rat) (t : Rat) (id : String) : Option (Drawing.Item × Float) :=
  let d := (s.at t).drawing {}
  (d.items.find? (·.id == id)).map (·, d.layout.unit)

/-- The last point of an outline. -/
def lastPoint (o : Outline) : Option Point :=
  o.cmds.foldl (fun p c => match c with
    | .move q | .line q | .quad _ q | .cubic _ _ q => some q
    | .close => p) none

/-- The distance in units of the world of two points of the page. -/
def distance (unit : Float) (p q : Point) : Float :=
  Float.sqrt ((p.x - q.x) * (p.x - q.x) + (p.y - q.y) * (p.y - q.y)) / unit

/-- The distance, in units of the world, from the center of the view `view` of the scene at the
time `t` to the place at which the renderer draws the node `id`. -/
def followError (s : Scene Rat) (view id : String) (t : Rat) : Float :=
  match drawnAt s t id with
  | some ({ center := some c, .. }, unit) =>
    let (x, y) := (s.cameraAt t view).center
    distance unit c ⟨unit * toFloat x, unit * toFloat y⟩
  | _ => 1 / 0

/-- The distance, in units of the world, from the end of the last path of the trail `trail` at the
time `t` to the place at which the renderer draws the node `id`. -/
def trailError (s : Scene Rat) (trail id : String) (t : Rat) : Float :=
  let d := (s.at t).drawing {}
  let unit := d.layout.unit
  let line := (d.items.filter fun it => it.path && (trail ++ ".").isPrefixOf it.id).back?
  match line.bind (lastPoint ·.outline), (d.items.find? (·.id == id)).bind (·.center) with
  | some p, some q => distance unit p q
  | _, _ => 1 / 0

/-- The scope of the trail `n` of the scene at the time `t`. -/
def trailScope (s : Scene Rat) (t : Rat) (n : String) : Option (Scope Rat × List (Elem Rat)) :=
  (s.at t).elems.findSome? fun
    | .scope sc body => if sc.name == n then some (sc, body) else none
    | _ => none

/-- The segments of the paths of a list of elements. -/
def segsOf (es : List (Elem Rat)) : List (Seg (Coord Rat)) :=
  es.flatMap fun
    | .leaf (.path _ (.segs ss _) ..) => ss
    | _ => []

/-- The segments of the trail `n` at the time `t`, and whether it is an illustration. -/
def trailSegs (s : Scene Rat) (t : Rat) (n : String) : List (Seg (Coord Rat)) × Bool :=
  match trailScope s t n with
  | some (sc, body) => (segsOf body, sc.illustration.isSome)
  | none => ([], true)

/-- The scene of a dot named `d` at `(1, 0)`, with its trail, and the play `play`. -/
def onDot (play : List (Clip Rat)) : Scene Rat :=
  { stage := [dot at(1, 0) |>.named "d"], trails := [trail "d"], play }

/-- The styles of the marks of the scene at the time `t` that are in an effect. -/
def effectMarks (s : Scene Rat) (t : Rat) : List (PMark Rat) :=
  (s.at t).plan.marks.filter fun m => m.illustration == some effectWhy

/-- The marks of an effect that draw a line or a fill. -/
def shownMarks (s : Scene Rat) (t : Rat) : List (PMark Rat) :=
  (effectMarks s t).filter fun m => m.style.opacity != some 0

/-- The color of the pixel of the image of the scene at the time `t`, at the fractions `(x, y)` of
its width and height from the top left. -/
def pixelAt (s : Scene Rat) (t : Rat) (x y : Float) : Option Rgba :=
  match ((s.at t).drawing {}).toImage 1 with
  | .ok im => some (im.getpixel (x * im.width.toFloat).toUInt64.toNat
      (y * im.height.toFloat).toUInt64.toNat)
  | .error _ => none

/-- True if the color is dark. -/
def dark (c : Option Rgba) : Bool :=
  match c with
  | some c => c.r.toNat + c.g.toNat + c.b.toNat < 200
  | none => false

/-- The problems of a scene of one dot and one segment with the trails, the insets and the play. -/
def problemsWith (play : List (Clip Rat)) (trails : List (Trail Rat) := [])
    (insets : List Inset := []) : List Scene.Problem :=
  ({ stage := [segment at(0, 0) at(2, 0) |>.named "s", dot at(1, 0) |>.named "d"]
     play, trails, insets } : Scene Rat).check

/-! ### Checks -/

/-- The checks of every scene. -/
def sceneChecks : Array (String × Bool) :=
  (cameraScenes.map fun (name, s) =>
    (s!"camera: {name} has no problem, and its pictures at its boundaries and between them resolve \
        and draw without an error",
      s.check.isEmpty && 0 < s.dur &&
        let middles : List Rat := (s.boundaries.zip s.boundaries.tail).map fun (a, b) => (a + b) / 2
        (s.boundaries ++ middles).all fun t =>
          (s.at t).problems.isEmpty && ((s.at t).drawing {}).errors.isEmpty)).toArray

/-- The checks of cameras and insets. -/
def cameraChecks : Array (String × Bool) :=
  #[("camera: the view of `fifths` has the point at its center, where the renderer draws it, \
        while the point turns by fifths",
      (steps 1 7 36).all fun t => followError fifths "" "p" t < 1e-9),
    ("camera: the view and the inset of `slidingTangent` have the point at their centers, exactly",
      ((steps (1 / 2) (9 / 2) 16).all fun t =>
        let x := slidingTangent.valueAt "x" t
        let c := slidingTangent.cameraAt t "near"
        c.center == (x, parabola x) && !c.near && c.offset.isNone) &&
      (steps (11 / 2) (15 / 2) 16).all fun t =>
        let x := slidingTangent.valueAt "x" t
        (slidingTangent.cameraAt t).center == (x, parabola x) &&
          (slidingTangent.cameraAt t "near").center == (x, parabola x) &&
          (slidingTangent.cameraAt t).frame.height == 5),
    ("camera: the view of `cameraFollowsGraph` has the dot at its center, where the renderer puts \
        it on the curve",
      (steps 1 5 24).all fun t => followError cameraFollowsGraph "" "dot" t < 1 / 100),
    ("camera: a scene says that a view is only near its object: during the clip, after it, and no \
        more when the camera has gone to a frame",
      let follows (t : Rat) := (fifths.floatingAt t).contains ("", [.follow])
      follows (3 / 2) && follows 7 && follows (15 / 2) && !follows (1 / 2) && !follows 8 &&
        !(fifths.standingAt (3 / 2)).exact &&
        (fifths.table.filter (·.object == "")).map (·.whys) == [[], [.follow], []]),
    ("camera: a camera that follows an exact place is exact",
      slidingTangent.table.all (·.whys.isEmpty) &&
        (steps 0 (15 / 2) 15).all fun t => (slidingTangent.floatingAt t).isEmpty),
    ("camera: a camera that follows an object after a turn by a quarter is exact, after a turn by \
        a fifth it is not, and a turn about the object's own center does not matter",
      let s (c : Clip Rat) : Scene Rat :=
        { stage := [dot at(1, 0) |>.named "d"]
          play := [c, together [slide "d" (1, 1), follow "d"]] }
      let q := s (turnAbout "d" (0, 0) (1 / 4))
      let r := s (turnAbout "d" (0, 0) (1 / 5))
      let o := s (turn "d" (1 / 5))
      (q.table.getLast?.map (·.whys)) == some [] && (q.cameraAt (3 / 2)).center == (1 / 2, 3 / 2) &&
        (r.table.getLast?.map (·.whys)) == some [.follow] && (r.cameraAt (3 / 2)).near &&
        (o.table.getLast?.map (·.whys)) == some [] &&
        (o.cameraAt (3 / 2)).center == (3 / 2, 1 / 2)),
    ("camera: a camera that follows an object while it turns by a quarter is an illustration, and \
        exact at the end",
      let s : Scene Rat :=
        { stage := [dot at(1, 0) |>.named "d"]
          play := [together [turnAbout "d" (0, 0) (1 / 4), follow "d"]] }
      (s.table.filter (·.object == "")).map (·.whys) == [[.follow]] &&
        (s.cameraAt (1 / 2)).near && !(s.cameraAt 1).near && (s.cameraAt 1).center == (0, 1)),
    ("camera: a camera follows an object inside a scope that moves",
      let s : Scene Rat :=
        { stage := [scope [dot at(1, 0) |>.named "d"] |>.named "g" |>.shift (0, 1)]
          play := [together [slide "g" (2, 0), slide "g.d" (0, 4), follow "g.d"]] }
      s.check.isEmpty && (s.cameraAt (1 / 2)).center == (2, 3) &&
        followError s "" "g.d" (1 / 3) < 1e-9),
    ("camera: after a clip that follows, the camera stays where the clip ended while the object \
        goes on",
      let s : Scene Rat :=
        { stage := [dot at(0, 0) |>.named "d"]
          play := [together [slide "d" (4, 0) |>.during 2 |>.rate .linear, follow "d"]] }
      (s.cameraAt 1).center == (2, 0) && (s.cameraAt 2).center == (2, 0) &&
        s.centerAt "d" 2 == some ⟨(4, 0), false⟩),
    ("camera: a point that the field holds and the rationals do not is the center of the view, \
        with no loss",
      let h : QSqrt 2 := ⟨0, 1 / 2⟩
      let s : Scene (QSqrt 2) :=
        { stage := [dot (.pt (1, 0)) |>.named "d"]
          play := [turnAbout "d" (0, 0) (1 / 8), follow "d", cameraTo (0, 0) 4] }
      (s.cameraAt 2).center == (h, h) && !(s.cameraAt 2).near && (s.cameraAt 2).offset.isSome &&
        (match (s.at 2).view with
          | some (lo, hi) => lo.1 + hi.1 == h + h && lo.2 + hi.2 == h + h
          | none => false) &&
        (s.cameraAt (5 / 2)).center == (⟨0, 1 / 4⟩, ⟨0, 1 / 4⟩) && (s.cameraAt 3).offset.isNone &&
        s.table.all (·.whys.isEmpty)),
    ("inset: each inset of a scene is a second view of its picture, with its region, its box and \
        its styles",
      (steps 0 4 8).all fun t =>
        match (zoomedInset.at t).lenses, zoomedInset.insets with
        | [l], [i] => l.name == "glass" && l.lo == i.lo && l.hi == i.hi && l.border == i.border &&
            l.region == i.region && l.view == (zoomedInset.cameraAt t "glass").view
        | _, _ => false),
    ("inset: the camera of an inset moves, and the scene's camera does not",
      (zoomedInset.cameraAt 2 "glass").frame.center == (0, 3 / 2) &&
        (zoomedInset.cameraAt 1 "glass").frame.center == (-3, 0) &&
        (zoomedInset.cameraAt 3 "glass").frame.height == 3 &&
        (zoomedInset.cameraAt 4 "glass").frame.center == (-2, 1 / 2) &&
        (steps 0 4 8).all fun t => zoomedInset.frameAt t == {}),
    ("inset: the region has the aspect of the box on the page",
      zoomedInset.insets.map (·.source.aspect) == [(7 / 20) * (16 / 9) / (3 / 5)]),
    ("inset: the image of the inset shows the point at its center while its camera follows it, and \
        the page beside it",
      [(1 : Rat), 5 / 2, 4].all fun t =>
        -- the box is from (7/10, 3/5) to (49/50, 19/20), so its center is at (0.84, 0.775)
        dark (pixelAt slidingTangent t 0.84 0.225) &&
          !dark (pixelAt slidingTangent t 0.72 0.33)),
    ("inset: an inset is on the page from its entrance to its exit, as clear as its clips say",
      let look (t : Rat) := (openingInset.at t).lenses.map (·.opacity)
      openingInset.check.isEmpty && look 0 == [] && look (3 / 4) == [1 / 2] &&
        look 1 == [1] && look 2 == [1] && look (15 / 4) == [1 / 2] && look 4 == [] &&
        (zoomedInset.at 0).lenses.map (·.opacity) == [1] &&
        openingInset.table.all (·.whys.isEmpty)),
    ("inset: before an inset enters, the page shows what is under its box",
      let s : Scene Rat :=
        { stage := [disk at(0, 0) 1 |>.paint (.flat .ink true)]
          insets := [inset "i" (6, 3) 1 (1 / 4, 1 / 4) (3 / 4, 3 / 4)]
          play := [wait 1, appear "i", wait 1, vanish "i", wait 1] }
      dark (pixelAt s (1 / 2) 0.5 0.5) && !dark (pixelAt s (3 / 2) 0.5 0.5) &&
        dark (pixelAt s (5 / 2) 0.5 0.5)),
    ("inset: a clip paints the borders of an inset",
      let s : Scene Rat :=
        { stage := [dot at(0, 0)], insets := [inset "i" (0, 0) 2 (0, 0) (1 / 2, 1 / 2)]
          play := [paint "i" .highlight] }
      (s.at 1).lenses.map (fun l => (l.border.stroke, l.region.bind (·.stroke))) ==
        [(some (.role .highlight), some (.role .highlight))] &&
        (s.at 0).lenses.map (·.border) == [{}]),
    ("inset: at 25 times the scene's own view the inset shows the page between two lines that the \
        view does not separate, in both themes",
      [Theme.light, Theme.dark].all fun theme =>
        match ((openingInset.at (13 / 4)).drawing { theme }).toImage 1 with
        | .ok im =>
          let grey (x y : Float) : Int :=
            let c := im.getpixel (x * im.width.toFloat).toUInt64.toNat
              (y * im.height.toFloat).toUInt64.toNat
            c.r.toNat + c.g.toNat + c.b.toNat
          let page := grey 0.02 0.02
          -- the page's color is on `n` runs of the points from `a` to `b` in the column `x`
          let runs (x a b : Float) : Nat :=
            let ys := (List.range 200).map fun i =>
              decide ((grey x (a + (b - a) * i.toFloat / 200) - page).natAbs < 20)
            ((false :: ys).zip ys).countP fun (p, q) => !p && q
          -- the box is from 0.55 to 0.95 and from 0.45 to 0.95 from the top
          runs 0.75 0.47 0.93 == 3 && runs 0.45 0.35 0.65 == 2
        | .error _ => false),
    ("inset: the marks have the lengths that they have in the scene's own view at the start, also \
        when the scene's camera goes near",
      let s (i : Inset) : Scene Rat :=
        { stage := [segment at(0, 0) at(1, 0)], insets := [i], play := [zoom 4] }
      let i := inset "i" (0, 0) 1 (0, 0) (1 / 2, 1 / 2)
      let marks (i : Inset) (t : Rat) := ((s i).at t).lenses.map (·.marks)
      marks i 0 == [some 1] && marks i 1 == [some (1 / 4)] && marks i.magnifyMarks 1 == [none]),
    ("page: numbers fixed to the page are where they were at the start at every time, and inside \
        the page",
      (slidingTangent.boundaries ++ [(7 / 2), 13 / 2]).all fun t =>
        let pic := slidingTangent.at t
        let fixed : Pinned Rat :=
          { ids := ["place", "slope"], view := (slidingTangent.at 0).view.get! }
        pic.pinned == some fixed &&
          !(((pic.drawing {}).inkProblems.any fun e =>
            "place".isPrefixOf e || "slope".isPrefixOf e)) &&
          -- the first letter of each number is in the image at its place of the start
          let ink (y : Float) : Bool :=
            match (pic.drawing {}).toImage 1 with
            | .ok im => (List.range 60).any fun i =>
                let c := im.getpixel ((0.07 + i.toFloat / 1000) * im.width.toFloat).toUInt64.toNat
                  (y * im.height.toFloat).toUInt64.toNat
                c.r.toNat + c.g.toNat + c.b.toNat < 300
            | .error _ => false
          ink 0.0625 && ink 0.1375),
    ("camera: a follow is floating when a clip gives the object a center that the field does not \
        hold, and not when the field holds the new one",
      let on (q : Turn) : Scene Rat :=
        { stage := [dot at(1, 0) |>.named "d"]
          play := [together [follow "d",
            seq [wait (1 / 2), become "d" (dot (.polar at(0, 0) 1 q))]]] }
      (on (1 / 8)).check.isEmpty && !(on (1 / 8)).inexact.isEmpty &&
        !((on (1 / 8)).standingAt (3 / 4)).exact &&
        (on (1 / 4)).inexact.isEmpty && ((on (1 / 4)).standingAt (3 / 4)).exact),
    ("camera: a scene without a trail and a camera that follows watches no object",
      (Scenes.scenes.all fun (_, s) => s.prepare.watches.isEmpty && s.prepare.trails.isEmpty) &&
        zoomedInset.prepare.watches.isEmpty)]

/-- The checks of trails. -/
def trailChecks : Array (String × Bool) :=
  #[("trail: the end of the trail of `fifths` is where the renderer draws the point",
      (steps (11 / 10) 7 30).all fun t => trailError fifths "p-trail" "p" t < 1e-6),
    ("trail: a point under turns by fifths traces arcs, exact as data",
      let arcs : List (Seg (Coord Rat)) :=
        .move (.pt fifthStart) :: fifthTurns.map fun (c, q) => .arcBy (.pt c) q
      trailSegs fifths 8 "p-trail" == (arcs, false) &&
        trailSegs fifths (5 / 2) "p-trail" ==
          ([.move (.pt fifthStart), .arcBy (.pt left) (1 / 5), .arcBy (.pt right) (1 / 10)],
            false) &&
        trailSegs fifths 1 "p-trail" == ([], false)),
    ("trail: `turnsPath` is the trail of the clips `turnsAbout`",
      match turnsPath fifthStart fifthTurns with
      | .segs ss _ => trailSegs fifths 7 "p-trail" == (ss, false)
      | _ => false),
    ("trail: `turnsDots` puts a dot at each place of the point",
      let pic : Picture Rat := { elems := turnsDots fifthStart fifthTurns }
      let d := pic.drawing {}
      d.errors.isEmpty && d.items.size == 7 && (List.range 7).all fun i =>
        match d.items[i]?.bind (·.center), fifths.centerAt "p" (1 + (i : Rat)) with
        | some c, some x => distance d.layout.unit c
            ⟨d.layout.unit * toFloat x.point.1, d.layout.unit * toFloat x.point.2⟩ < 1e-9
        | _, _ => false),
    ("trail: `dotWithTrail` traces a part of the path, a segment, an arc and a segment, and \
        nothing is sampled",
      match trailScope dotWithTrail (11 / 2) "dot-trail" with
      | some (sc, [.scope part [.leaf (.path _ _ st _)], .leaf (.path _ (.segs ss _) ..)]) =>
        sc.illustration.isNone && part.xform.steps == [.shift (0, 1 / 2)] &&
          st.trim == some (0, 1) &&
          ss == [.move (.pt (0, 5 / 2)), .line (.pt (-2, 5 / 2)), .arcBy (.pt (-3, 5 / 2)) (1 / 2),
            .line (.pt (-3, 1 / 2))]
      | _ => false),
    ("trail: the end of the trail of `dotWithTrail` is where the renderer draws the dot",
      (steps (21 / 10) (11 / 2) 12).all fun t =>
        trailError dotWithTrail "dot-trail" "dot" t < 1e-6),
    ("trail: a cycloid is sampled, says so, and its ends and its samples are on the cycloid",
      let (ss, loose) := trailSegs cycloid (5 / 2) "wheel-rim-trail"
      loose && ss.length == 76 &&
        ((steps (1 / 10) 6 12).all fun t =>
          trailError cycloid "wheel-rim-trail" "wheel.rim" t < 1e-6) &&
        (steps (1 / 10) 6 12).all fun t =>
          match drawnAt cycloid t "wheel.rim" with
          | some ({ center := some c, .. }, unit) =>
            let a := 2 * 3.141592653589793 * toFloat t / 3
            let x := -6 + 4 * (355 / 113) * toFloat t / 6 - Float.sin a
            distance unit c ⟨unit * x, unit * (1 - Float.cos a)⟩ < 1e-6
          | _ => false),
    ("trail: a slide, a scaling and a linear map trace segments",
      let s := onDot [slide "d" (1, 1), scaleAbout "d" (0, 0) 2, applyMatrix "d" 1 0 1 1]
      trailSegs s (5 / 2) "d-trail" ==
        ([.move (.pt (1, 0)), .line (.pt (2, 1)), .line (.pt (4, 2)), .line (.pt (5, 2))], false)),
    ("trail: a turn inside a scope that is turned, shifted and scaled traces an arc about the \
        image of its center",
      let s : Scene Rat :=
        { stage := [scope [dot at(1, 0) |>.named "d"] |>.named "g" |>.rotate (1 / 4)
            |>.shift (3, 0) |>.scale 2]
          trails := [trail "g.d"], play := [turnAbout "g.d" (0, 1) (1 / 5)] }
      trailSegs s 1 "g-d-trail" ==
          ([.move (.pt (6, 2)), .arcBy (.pt (4, 0)) (1 / 5)], false) &&
        trailError s "g-d-trail" "g.d" (2 / 3) < 1e-6),
    ("trail: a turn inside a scope that is scaled by two factors is sampled",
      let s : Scene Rat :=
        { stage := [scope [dot at(1, 0) |>.named "d"] |>.named "g" |>.scaleXY 2 1]
          trails := [trail "g.d"], play := [turnAbout "g.d" (0, 0) (1 / 5)] }
      (trailSegs s 1 "g-d-trail").2 && trailError s "g-d-trail" "g.d" (2 / 3) < 1e-6),
    ("trail: a turn under a rate that goes back is sampled, and one that goes there and back in \
        two pieces traces two arcs",
      let w := onDot [turnAbout "d" (0, 0) (1 / 5) |>.rate .backIn]
      let b := onDot [turnAbout "d" (0, 0) (1 / 5) |>.rate .thereAndBack]
      (trailSegs w 1 "d-trail").2 &&
        trailSegs b 1 "d-trail" ==
          ([.move (.pt (1, 0)), .arcBy (.pt (0, 0)) (1 / 5), .arcBy (.pt (0, 0)) (-1 / 5)], false)),
    ("trail: a move that starts while another one runs is sampled while both run",
      let s := onDot [together [slide "d" (2, 0), seq [wait (1 / 2), slide "d" (0, 2)]]]
      (trailSegs s 1 "d-trail").2 && !(trailSegs s (1 / 4) "d-trail").2),
    ("trail: an ended trail stays where it was when a name that its path refers to moves",
      let road (start : Coord Rat) : Scene Rat :=
        { stage := [dot at(0, 0) |>.named "a", segment start at(4, 0) |>.named "way",
            dot at(0, 0) |>.named "d"]
          trails := [{ of := "d", stop := some 1 }], play := [along "d" "way", slide "a" (0, 2)] }
      let first (s : Scene Rat) (t : Rat) : Option (Float × Float) :=
        let d := (s.at t).drawing {}
        let u := d.layout.unit
        match d.items.find? fun it => it.path && "d-trail.".isPrefixOf it.id with
        | some it => match it.outline.cmds.toList with
          | OutlineCmd.move q :: _ => some (q.x / u, q.y / u)
          | _ => none
        | none => none
      let start := first (road at(0, 0)) 1
      start.isSome && [1, 3 / 2, 2].all fun t =>
        first (road (.anchor "a")) t == start && first (road at(0, 0)) t == start),
    ("trail: a change with no duration starts the trail again at the new place",
      let s := onDot [slide "d" (1, 0), slide "d" (0, 3) |>.during 0, slide "d" (1, 0)]
      trailSegs s 2 "d-trail" ==
        ([.move (.pt (1, 0)), .line (.pt (2, 0)), .move (.pt (2, 3)), .line (.pt (3, 3))], false)),
    ("trail: a clip that puts its object on a path at another place starts the trail again there, \
        alone and with a turn, and one that goes on from its place does not",
      let onRoad (first : List (Clip Rat)) : Scene Rat :=
        { stage := [polyline [at(-6, -3), at(-6, 3), at(-2, 3)] |>.named "road",
            scope [dot at(3, 0) |>.named "p"] |>.named "m"]
          trails := [trail "m.p"]
          play := [slide "m" (0, 1), together ([along "m" "road"] ++ first)] }
      let turning := onRoad [turnAbout "m.p" (0, 0) (-1 / 3)]
      let jumps (ss : List (Seg (Coord Rat))) := (ss.filter (· matches .move _)).length
      jumps (trailSegs turning (3 / 2) "m-p-trail").1 == 2 &&
        trailSegs (onRoad []) 1 "m-p-trail" == trailSegs turning 1 "m-p-trail" &&
        (let s : Scene Rat :=
          { stage := [polyline [at(1, 0), at(5, 0)] |>.named "road", scope [dot at(1, 0)
              |>.named "d"] |>.named "g"]
            trails := [trail "g.d"]
            play := [together [alongPart "g.d" "road" 0 (1 / 2), slide "g" (0, 1)],
              together [alongPart "g.d" "road" (1 / 2) 1, slide "g" (0, 1)]] }
        jumps (trailSegs s 2 "g-d-trail").1 == 1)),
    ("trail: a trail starts and ends at its times, and stays when nothing moves its point",
      let s : Scene Rat :=
        { onDot [slide "d" (4, 0) |>.rate .linear, wait, slide "d" (0, 4)] with
          trails := [{ of := "d", start := 1 / 4, stop := some (3 / 4) }] }
      trailSegs s 3 "d-trail" == ([.move (.pt (2, 0)), .line (.pt (4, 0))], false) &&
        trailSegs s (1 / 2) "d-trail" == ([.move (.pt (2, 0)), .line (.pt (3, 0))], false) &&
        decide (fifths.at (15 / 2) ≠ fifths.at 8) &&
        trailSegs dotWithTrail (17 / 4) "dot-trail" == trailSegs dotWithTrail (9 / 2) "dot-trail"),
    ("trail: a trail of the center of a shape is still while the shape turns or grows about its \
        center, and one of a corner is not",
      let s : Scene Rat :=
        { stage := [box (-1, -1) (1, 1) |>.named "sq"]
          trails := [trail "sq", { trailOf "sq" (1, 1) with name := "corner" }]
          play := [turn "sq" (1 / 4), scale "sq" 2] }
      trailSegs s 2 "sq-trail" == ([], false) &&
        trailSegs s 2 "corner" ==
          ([.move (.pt (1, 1)), .arcBy (.pt (0, 0)) (1 / 4), .line (.pt (-2, 2))], false)),
    ("trail: a trail that fades has parts of increasing opacity, holds the last second only, and \
        is empty a second after the last move",
      let parts (t : Rat) : List (Option Rat) := match trailScope fadingTrail t "dot-trail" with
        | some (_, body) => body.map fun
          | .scope sc _ => sc.opacity
          | _ => none
        | none => []
      let sweep (t : Rat) : Rat := match trailScope fadingTrail t "dot-trail" with
        | some (_, body) => (segsOf (body.flatMap fun
          | .scope _ es => es
          | _ => [])).foldl (fun acc s => match s with
            | .arcBy _ q => acc + q
            | _ => acc) 0
        | none => 0
      parts 2 == (List.range 12).map (fun (i : Nat) => some (((i : Rat) + 1 / 2) / 12)) &&
        sweep 2 == 1 / 2 && sweep (1 / 2) == 1 / 4 && sweep (9 / 2) == 1 / 4 && parts 5 == []),
    ("trail: a trail is an object: a clip fades it, and it is drawn before the element of its \
        object",
      let s := onDot [slide "d" (1, 0), fadeOut "d-trail"]
      s.check.isEmpty &&
        (trailScope s (5 / 4) "d-trail").bind (·.1.opacity) == some (1 / 2) &&
        (s.at 1).elems.map (fun | .scope sc _ => sc.name | .leaf l => l.name) == ["d-trail", ""]),
    ("trail: the ends of a trail are round when it does not fade and its style names no cap",
      let cap (tr : Trail Rat) : Option LineCap :=
        let s : Scene Rat :=
          { stage := [dot at(0, 0) |>.named "d"], trails := [tr], play := [slide "d" (2, 0)] }
        (s.at 1).elems.findSome? fun
          | .scope sc _ => if sc.name == "d-trail" then sc.style.cap else none
          | _ => none
      cap (trail "d") == some .round && cap (trail "d" { cap := some .butt }) == some .butt &&
        cap ((trail "d").fading 1) == none),
    ("trail: two trails of one object have their own names",
      problemsWith [slide "d" (1, 0)]
        [trail "d", { trailOf "d" (0, 0) with name := "other" }] == [])]

/-! ### Places that names, directions, lengths and meeting points give -/

/-- The scene of the stage `stage` with a camera that follows the dot `d` and a trail of it, while
the clip `c` runs; a sampled trail has 6 places a second. -/
def followed (stage : List (Elem Rat)) (c : Clip Rat) (d : String := "d") : Scene Rat :=
  { stage, trails := [{ of := d, name := "way-of-d", samples := 6 }]
    play := [together [c, follow d |>.during c.dur]] }

/-- True if the scene has no problem, and at every time the view and the end of the trail are where
the renderer draws the dot `d`, to `room` units of the world. The trail of a dot that has moved is
not empty; its end is not read while it is a part of the path on which the dot moves. -/
def placedRight (s : Scene Rat) (room : Float := 1e-6) (d : String := "d") : Bool :=
  s.check.isEmpty &&
    [(1 / 7 : Rat), 1 / 2, 5 / 7, 1].all fun f =>
      let t := s.dur * f
      ((s.at t).drawing {}).errors.isEmpty && followError s "" d t < room &&
        match trailScope s t "way-of-d" with
        | none | some (_, []) => s.centerAt d t == s.centerAt d 0
        | some (_, body) => match body.getLast? with
          | some (.leaf (.path _ (.segs ..) _ _)) => trailError s "way-of-d" d t < room
          | _ => true

/-- True if no picture and no clip of the scene is said to be an illustration. -/
def heldBy (s : Scene Rat) : Bool :=
  s.table.all (·.whys.isEmpty) && [(1 / 7 : Rat), 1 / 2, 1].all fun f =>
    !(s.cameraAt (s.dur * f)).near

/-- True if the row of the camera that follows says that it is an illustration, and the camera says
that it is near. -/
def saidNear (s : Scene Rat) : Bool :=
  (s.table.filter (·.object == "")).map (·.whys) == [[.follow]] && (s.cameraAt (s.dur / 2)).near

/-- The named circle about `c` through `p`. -/
def ring (n : String) (c p : Rat × Rat) : Elem Rat := circle (.pt c) (.pt p) |>.named n

/-- The checks of the places of objects whose coordinates points do not give. -/
def placeChecks : Array (String × Bool) :=
  let a : Elem Rat := dot at(-2, 0) |>.named "a"
  let b : Elem Rat := dot at(2, 1) |>.named "b"
  #[("place: an object at a polar point, exact at the turns that the field holds and near at the \
        others",
      let s (t : Turn) := followed [a, dot (.polar (.anchor "a") 3 t) |>.named "d"]
        (slide "a" (1, 2))
      placedRight (s (1 / 4)) && placedRight (s (1 / 5)) &&
        (s (1 / 4)).centerAt "d" 1 == some ⟨(-1, 5), false⟩ &&
        ((s (1 / 5)).centerAt "d" 1).map (·.near) == some true && saidNear (s (1 / 5))),
    ("place: an object between, beside and at the corner of others that move, exactly",
      let s (c : Coord Rat) := followed [a, b, dot c |>.named "d"]
        (together [slide "a" (1, 2), slide "b" (0, -3)])
      [.between (.anchor "a") (.anchor "b") (1 / 3), .shift (.anchor "b") (1, 1),
          .corner (.anchor "a") (.anchor "b"), .anchor "a",
          .foot (.pt (0, 3)) (.anchor "a") (.anchor "b"),
          .lineMeet (.anchor "a") (.anchor "b") (.pt (0, -4)) (.pt (0, 4))].all (fun c =>
        placedRight (s c) && !((s c).centerAt "d" (1 / 2)).any (·.near)) &&
        heldBy (s (.between (.anchor "a") (.anchor "b") (1 / 3))) && heldBy (s (.anchor "a"))),
    ("place: an object at a meeting point of two circles, of a circle and a line, and of two \
        curves, while they move",
      let s (p q : Elem Rat) (k : Nat) := followed
        [p |>.named "p", q |>.named "q", dot (.meet "p" "q" k) |>.named "d"]
        (together [slide "p" (1 / 2, 1 / 3), turnAbout "q" (0, 0) (1 / 7)])
      let c := circle at(0, 0) at(2, 0)
      let c' := circle at(2, 0) at(2, 9 / 4)
      let l := segment at(-3, 1) at(4, 1 / 2)
      let w := draw (Path.start at(-3, -1) |>.cubicTo at(-1, 4) at(1, -4) at(3, 2))
      [(c, c', 0), (c, c', 1), (c, l, 0), (l, c, 1), (l, w, 0), (w, l, 0), (w, c, 0),
          (ellipse at(0, 0) at(3, 0) at(0, 1), c, 1)].all fun (p, q, k) =>
        placedRight (s p q k) 1e-3 && saidNear (s p q k)),
    ("place: a meeting point of a circle that is reflected, turned or scaled by two factors",
      let s (f : Elem Rat → Elem Rat) (k : Nat) := followed
        [f (circle at(1, 0) at(3, 0)) |>.named "p", segment at(-4, 1 / 3) at(6, 1) |>.named "q",
          dot (.meet "p" "q" k) |>.named "d"] (slide "q" (0, 1 / 2))
      [(·.reflect (0, 0) (0, 1)), (·.scaleXY (-1) 1), (·.rotate (1 / 5) (1, 0)),
          (·.scaleXY (3 / 2) 1)].all fun f => [0, 1].all fun k => placedRight (s f k) 1e-3),
    ("place: the meeting points of a segment and a curve are in the order of the first path",
      let s (k : Nat) := followed
        [segment at(4, 0) at(-4, 0) |>.named "p",
          draw (Path.start at(-3, -1) |>.cubicTo at(-1, 4) at(1, -4) at(3, 2)) |>.named "q",
          dot (.meet "p" "q" k) |>.named "d"] (slide "p" (0, 1 / 10))
      [0, 1, 2].all fun k => placedRight (s k) 1e-3),
    ("place: an object at a name, with a transformation of its own, inside a scope that has moved",
      placedRight (followed
        [dot at(1, 1) |>.named "a", dot (.anchor "a") |>.shift (2, 0) |>.scale 2 |>.named "d"]
        (slide "a" (0, 1))) &&
      placedRight (followed
        [scope [dot at(1, 1) |>.named "a", dot (.anchor "a") |>.shift (2, 0) |>.named "d"]
          |>.scale 2 |>.named "g"]
        (together [slide "g.a" (0, 1), slide "g" (1, 0)]) "g.d") 1e-6 "g.d"),
    ("place: a corner is by the axes of the page, inside a scope that is turned",
      placedRight (followed [scope [dot (.corner at(0, 0) at(2, 1)) |>.named "d"]
        |>.rotate (1 / 5) |>.named "g"] (slide "g" (1, 0)) "g.d") 1e-6 "g.d" &&
      placedRight (followed [scope [dot (.corner at(0, 0) at(2, 1)) |>.named "d"] |>.named "g"]
        (turnAbout "g" (1, 1) (1 / 3)) "g.d") 1e-6 "g.d"),
    ("place: a meeting point that the field holds is exact, and one that does not exist is \
        reported",
      let s (q : Rat × Rat) : Scene Rat := followed
        [ring "p" (0, 0) (5, 0), segment (.pt (3, -9)) (.pt q) |>.named "q",
          dot (.meet "p" "q" 1) |>.named "d"] (wait 1)
      (s (3, 9)).centerAt "d" 0 == some ⟨(3, -4), false⟩ && heldBy (s (3, 9)) &&
        placedRight (s (3, 9)) && (s (9, -9)).problems.contains (.noCenter 0 "d")),
    ("place: a path whose end is a polar point, or a point that moves, holds a camera and a trail",
      let s (e : Coord Rat) := followed
        [a, segment at(0, 0) e |>.named "way", dot at(0, 0) |>.named "d"]
        (together [slide "a" (0, 2), along "d" "way"])
      placedRight (s (.polar (.pt (0, 0)) 3 (1 / 5))) && placedRight (s (.anchor "a")) &&
        saidNear (s (.polar (.pt (0, 0)) 3 (1 / 5))) &&
        placedRight (followed [segment at(0, 0) (.polar (.pt (0, 0)) 3 (1 / 5)) |>.named "way",
          dot at(0, 0) |>.named "d"] (along "d" "way"))),
    ("place: the names of a coordinate are those of its scope, as the picture core has them",
      let s := followed
        [scope [dot at(1, 1) |>.named "a", dot (.shift (.anchor "a") (1, 0)) |>.named "d"]
            |>.named "g",
          dot at(-3, -3) |>.named "a"] (slide "g.a" (0, 2)) "g.d"
      placedRight s 1e-6 "g.d" && s.centerAt "g.d" 1 == some ⟨(2, 3), false⟩),
    ("place: an object that is moved itself while the elements of its coordinate move",
      let s := followed [a, dot (.shift (.anchor "a") (1, 0)) |>.named "d"]
        (together [slide "a" (0, 2), slide "d" (1, 1 / 2), scaleAbout "d" (1, 1) 2])
      let s' := followed [a, dot (.shift (.anchor "a") (1, 0)) |>.named "d"]
        (together [slide "a" (0, 2), turnAbout "d" (3, 1) (1 / 4)])
      placedRight s && s'.centerAt "d" 1 == some ⟨(2, -3), false⟩ &&
        followError s' "" "d" 1 < 1e-6),
    ("place: a dependent element at a polar point of a tracked turn",
      let s : Scene Rat :=
        { trackers := [("x", 0)]
          derived := [fun v => dot (.polar (.pt (0, 0)) 2 (v "x")) |>.named "d"]
          trails := [{ of := "d", name := "way-of-d" }]
          play := [together [set "x" (2 / 3), follow "d"]] }
      placedRight s && saidNear s),
    ("place: an object on a path inside a scope that is shifted, turned or scaled, and on a path \
        outside a scope that has moved",
      let way : Elem Rat := segment at(0, 0) at(4, 0) |>.named "way"
      let g (e : Elem Rat) := e |>.named "g"
      let inside (f : Elem Rat → Elem Rat) := followed
        [g (f (scope [way, dot at(0, 0) |>.named "d"]))]
        (along "g.d" "g.way") "g.d"
      [(·.shift (0, 2)), (·.scale 2 |>.shift (1, 1)), (·.rotate (1 / 8)),
          (·.scaleXY 2 1)].all (fun f => placedRight (inside f) 1e-6 "g.d") &&
        (inside (·.shift (0, 2))).centerAt "g.d" (1 / 2) == some ⟨(2, 2), false⟩ &&
        let s : Scene Rat := followed [way, g (scope [dot at(0, 0) |>.named "d"])]
          (seq [slide "g" (0, 2), along "g.d" "way"]) "g.d"
        s.check.isEmpty && [(5 / 4 : Rat), 3 / 2, 2].all fun t =>
          followError s "" "g.d" t < 1e-6 && trailError s "way-of-d" "g.d" t < 1e-6),
    ("place: an object that is on a path and has an offset, inside a scope that turns",
      let s := followed [scope [segment at(0, 0) at(4, 0) |>.named "way", dot at(0, 1) |>.named "d"]
          |>.named "g"]
        (together [along "g.d" "g.way", turnAbout "g" (1, 1) (1 / 5)]) "g.d"
      placedRight s 1e-6 "g.d"),
    ("place: a scope that turns does not carry an object off a path outside it",
      let s (at_ : Rat × Rat) := followed [segment at(0, 0) at(4, 0) |>.named "way",
          scope [dot (.pt at_) |>.named "d"] |>.named "g"]
        (seq [alongPart "g.d" "way" 0 (1 / 2), turnAbout "g" (0, 0) (1 / 3)]) "g.d"
      placedRight (s (0, 1)) 1e-6 "g.d" && placedRight (s (0, 0)) 1e-6 "g.d" &&
        ((s (0, 0)).centerAt "g.d" 2).any fun c => Near.dist c.point (2, 0) < 1 / 10 ^ 20),
    ("place: a place on a path of several subpaths, straight or curved, for the camera and the \
        trail",
      let s (p : Elem Rat) := followed [p |>.named "way", dot at(0, 0) |>.named "d"]
        (along "d" "way" |>.rate .linear)
      let straight := draw (.segs [.move at(0, 0), .line at(2, 0), .move at(0, 2), .line at(2, 2)])
      let curved := draw (.segs [.move at(0, 0), .quad at(1, 1) at(2, 0), .move at(0, 2),
        .quad at(1, 3) at(2, 2)])
      let trims (p : Elem Rat) (t : Rat) : List (Option (Rat × Rat)) :=
        ((trailScope (s p) t "way-of-d").map (·.2)).getD [] |>.map fun
          | .scope _ [.leaf (.path _ _ st _)] => st.trim
          | _ => none
      let near (c : Option (Spot Rat)) (x y : Rat) : Bool :=
        c.any fun c => Near.dist (Near.ratPoint c.point) (x, y) < 1 / 50
      (s straight).check.isEmpty && (s curved).check.isEmpty &&
        (s straight).centerAt "d" (3 / 4) == some ⟨(1, 2), false⟩ &&
        near ((s curved).centerAt "d" 1) 2 2 && near ((s curved).centerAt "d" (1 / 4)) 1 (1 / 2) &&
        -- the trail covers the first subpath, then the second one
        trims straight (1 / 4) == [some (0, 1 / 2)] &&
        trims straight (3 / 4) == [some (0, 1), some (0, 1 / 2)] &&
        !(trailSegs (s straight) (3 / 4) "way-of-d").2 &&
        (trailSegs (s curved) (3 / 4) "way-of-d").2 &&
        [(1 / 4 : Rat), 3 / 4, 1].all fun t => followError (s curved) "" "d" t < 1 / 50),
    ("place: a sampled trail has no line between two subpaths of its path",
      let s := followed
        [draw (.segs [.move at(0, 0), .line at(2, 0), .move at(0, 2), .line at(2, 2)])
          |>.named "way", dot at(0, 0) |>.named "d"]
        (together [along "d" "way" |>.rate .linear, slide "d" (0, 1)])
      -- the jump is at the time 1/2; just after it no sample is on the second subpath yet
      [(1 / 2 + 1 / 1000 : Rat), 3 / 5, 1].all fun t =>
        let (segs, sampled) := trailSegs s t "way-of-d"
        let ends := segs.filterMap fun
          | .move (.pt p) => some (true, p)
          | .line (.pt p) => some (false, p)
          | _ => none
        let near (p q : Rat × Rat) : Bool := Near.dist p q < 1 / 50
        sampled && ends.length == segs.length && (ends.countP (·.1)) == 2 &&
          -- the first line goes to the end of the first subpath, the second starts at the next one
          match ends.dropWhile (·.1) |>.span (!·.1) with
          | (first, (_, q) :: _) => first.getLast?.any (near ·.2 (2, 1 / 2)) && near q (0, 5 / 2)
          | _ => false),
    ("trail: after a turn of more than a full turn the trail goes on from the object",
      [(5 / 4 : Turn), -9 / 4].all fun q =>
        let s := followed [dot at(1, 0) |>.named "d"]
          (seq [turnAbout "d" (0, 0) q, slide "d" (-3, 1)])
        placedRight s &&
          -- where the slide starts, the drawn line of the trail has a corner
          match drawnAt s 1 "d", ((s.at 2).drawing {}).items.find? (fun it =>
              it.path && "way-of-d.".isPrefixOf it.id) with
          | some ({ center := some c, .. }, u), some it => it.outline.cmds.any fun
              | .cubic _ _ q => distance u q c < 1e-6
              | _ => false
          | _, _ => false),
    ("trail: `turnsPath` with a turn of more than a full turn ends where the turns take the point",
      let turns : List ((Rat × Rat) × Turn) := [((0, 0), 5 / 4), ((1, 1), 7 / 3)]
      let d := ({ elems := [draw (turnsPath (1, 0) turns) |>.named "p"] ++ turnsDots (1, 0) turns }
        : Picture Rat).drawing {}
      match (d.items.find? (·.id == "p")).bind (lastPoint ·.outline),
          d.items.back?.bind (·.center) with
      | some p, some q => distance d.layout.unit p q < 1e-6
      | _, _ => false),
    ("trail: a path with a name that a trail could give to its coordinates keeps its name",
      let s (n : String) (fade : Option Rat) : Scene Rat :=
        { stage := [ring n (0, 0) (2, 0), dot at(0, 0) |>.named "d"]
          trails := [{ of := "d", name := "way-of-d", fade }]
          play := [along "d" n, turnAbout "d" (0, 0) (1 / 5)] }
      [s "p0" none, s "p1" none, s "p0_0" (some 1), s "p11_0" (some 1), s "way" none].all fun s =>
        s.check.isEmpty && ((s.at (1 / 2)).drawing {}).errors.isEmpty &&
          [(10 / 7 : Rat), 3 / 2, 2].all fun t =>
            ((s.at t).drawing {}).errors.isEmpty && trailError s "way-of-d" "d" t < 1e-6),
    ("trail: a sampled trail along a path with such a name resolves",
      ["p0", "p1", "p9", "p-0", "way"].all fun n =>
        placedRight (followed [ring n (0, 0) (2, 0), dot at(0, 0) |>.named "d"]
          (together [along "d" n, slide "d" (1, 0)])) (1 / 50)),
    ("camera: after a change of shape, the table says that a turn about the former center makes \
        the view near",
      let s (c : Clip Rat) : Scene Rat :=
        { stage := [dot at(1, 0) |>.named "d"]
          play := [turn "d" (1 / 5), c, together [slide "d" (1, 0), follow "d"]] }
      let row (c : Clip Rat) := (s c).table.getLast?.map (·.whys)
      row (become "d" (dot at(2, 0))) == some [.follow] && row (wait 0) == some [] &&
        ((s (become "d" (dot at(2, 0)))).cameraAt (3 / 2)).near &&
        !((s (wait 0)).cameraAt (3 / 2)).near)]

/-- The checks of numbers. -/
def numberChecks : Array (String × Bool) :=
  #[("number: a number is rounded to the nearest, a half away from zero, and zero has no sign",
      [(2, (1 / 3 : Rat)), (2, -1 / 3), (0, 5 / 2), (0, -5 / 2), (1, 1 / 20), (1, -1 / 20),
          (2, -1 / 1000), (3, 12345 / 1000), (2, 7), (2, 999 / 1000), (3, 1 / 125)].map
        (fun (p, x) => decimalText p x) ==
      ["0.33", "-0.33", "3", "-3", "0.1", "-0.1", "0.00", "12.345", "7.00", "1.00", "0.008"]),
    ("number: a positive number has a sign when it is asked for",
      decimalText 1 (3 / 2) true == "+1.5" && decimalText 1 0 true == "0.0" &&
        decimalText 1 (-3 / 2) true == "-1.5"),
    ("number: the text of the numeral is the rounded value",
      (List.range 200).all fun (i : Nat) =>
        let x : Rat := ((i : Rat) - 100) / 7
        let n := shownDigits 2 x
        decimalText 2 x == decimalText 2 (roundTo 2 x) &&
          (roundTo 2 x == (n : Rat) / 100 || roundTo 2 x == -(n : Rat) / 100)),
    ("number: a displayed value is that of the tracked value at every time",
      (steps 0 (15 / 2) 30).all fun t =>
        let x := slidingTangent.valueAt "x" t
        let text (n : String) := (slidingTangent.at t).plan.marks.findSome? fun m =>
          match m.shape with
          | .node _ _ _ text _ => if m.id == n then some text else none
          | _ => none
        text "place" == some ("x = " ++ decimalText 2 x) &&
          text "slope" == some ("slope = " ++ decimalText 2 (x / 2)))]

/-- The checks of a trail and of a shown number at stated times. -/
def valueChecks : Array (String × Bool) :=
  #[("trail: while nothing moves, a picture with a trail does not change",
      (steps 4 (17 / 4) 5).all fun t => decide (dotWithTrail.at t = dotWithTrail.at 4)),
    ("trail: a sampled trail is an illustration, in a picture without a problem",
      (cycloid.at (1 / 2)).plan.problems.isEmpty &&
        (cycloid.at (1 / 2)).plan.marks.any fun m =>
          m.id == "wheel-rim-trail.#15" && m.illustration == some trailWhy),
    ("number: the rounded value is within half a unit of the last place",
      (steps 0 (15 / 2) 60).all fun t =>
        let m := slidingTangent.valueAt "x" t / 2
        decide (m - roundTo 2 m ≤ 1 / 200) && decide (roundTo 2 m - m ≤ 1 / 200))]

/-- True if a line drawn around the object `c` is outside its box by the room of the clip, to a
hundredth of a unit, half way through the clip. -/
def aroundDrawn (e : Elem Rat) (before : List (Clip Rat)) : Bool :=
  let s : Scene Rat := { stage := [e |>.named "c"], play := before ++ [circumscribe "c"] }
  let d := (s.at (s.dur - 1)).drawing {}
  let u := d.layout.unit
  s.check.isEmpty && d.errors.isEmpty &&
    match (d.items.find? (·.id == "c")).bind (·.outline.bounds),
        (d.items.find? (·.id.endsWith ".line")).bind (·.outline.bounds) with
    | some b, some l =>
      [b.x0 - l.x0, b.y0 - l.y0, l.x1 - b.x1, l.y1 - b.y1].all fun x => (x - 6).abs < u / 100
    | _, _ => false

/-- The checks of effects. -/
def effectChecks : Array (String × Bool) :=
  let sq : Elem Rat := box (-1, -1) (1, 1) |>.tint |>.named "sq"
  let on (c : Clip Rat) : Scene Rat := { stage := [sq], play := [c] }
  let all : List (Clip Rat) := [circumscribe "sq", circumscribe "sq" .highlight true, focusOn "sq",
    passingFlash "sq", wave "sq", broadcast "sq"]
  #[("effect: every effect leaves the picture as it was at its ends, changes it between them, and \
        is an illustration there with the reason `effect`",
      all.all fun c =>
        let s := on c
        s.check.isEmpty && decide (s.at 0 = s.at s.dur) &&
          decide (s.at 0 = (on (wait c.dur)).at 0) &&
          [s.dur / 5, s.dur / 2, s.dur * 9 / 10].all fun t =>
            decide (s.at t ≠ s.at 0) && s.floatingAt t == [("sq", [.effect])] &&
              !(effectMarks s t).isEmpty && ((s.at t).drawing {}).errors.isEmpty),
    ("effect: the object under an effect that draws over it is as without the effect",
      (all.eraseIdx 4).all fun c =>
        SceneChecks.styleAt (on c) (c.dur / 3) "sq" == SceneChecks.styleAt (on c) 0 "sq" &&
          ((on c).at (c.dur / 3)).plan.pathOf? "sq" == ((on c).at 0).plan.pathOf? "sq"),
    ("effect: a circumscribed line is drawn in the first half and undone from its start in the \
        second, around the object at its distance",
      let s := on (circumscribe "sq" |>.rate .linear |>.during 1)
      let trims := [(1 / 4 : Rat), 1 / 2, 3 / 4].map fun t => (shownMarks s t).map (·.style.trim)
      trims == [[some (0, 1 / 2)], [some (0, 1)], [some (1 / 2, 1)]] &&
        -- the box of the square is 2 units wide, and the line is 6 points outside it
        match ((s.at (1 / 2)).drawing {}).items.toList.filter (fun it => it.id.endsWith ".line"),
            ((s.at (1 / 2)).drawing {}).layout.unit with
        | [it], u => match it.outline.bounds with
          | some b => Float.abs (b.x1 - b.x0 - (2 * u + 12)) < 2
          | none => false
        | _, _ => false),
    ("effect: an effect is around the object where it is drawn: moved, turned and scaled",
      let s : Scene Rat :=
        { stage := [box (0, 0) (1, 2) |>.named "sq"]
          play := [slide "sq" (3, 1), turn "sq" (1 / 4), focusOn "sq" |>.rate .linear] }
      let d := (s.at (5 / 2)).drawing {}
      match d.items.toList.filter (fun it => it.path && it.id != "sq") |>.getLast? with
      | some it => match it.outline.bounds with
        | some b => Float.abs ((b.x0 + b.x1) / 2 - 3.5 * d.layout.unit) < 1e-6 &&
            Float.abs ((b.y0 + b.y1) / 2 - 2 * d.layout.unit) < 1e-6 &&
            Float.abs (b.x1 - b.x0 - 4 * d.layout.unit) < 1e-2 * d.layout.unit
        | none => false
      | none => false),
    ("effect: a circumscribed line is outside a circle, an ellipse and an arc that are turned",
      aroundDrawn (circle at(0, 0) at(2, 0)) [] &&
        aroundDrawn (circle at(0, 0) at(2, 0)) [turn "c" (1 / 8)] &&
        aroundDrawn (circle at(0, 0) at(2, 0) |>.rotate (1 / 8)) [] &&
        aroundDrawn (circle at(0, 0) at(1, 1)) [turnAbout "c" (0, 0) (1 / 5)] &&
        aroundDrawn (ellipse at(0, 0) at(3, 0) at(0, 1)) [turnAbout "c" (0, 0) (1 / 6)] &&
        aroundDrawn (draw (.segs [.move at(2, 0), .arcBy at(0, 0) (2 / 5)]))
          [turnAbout "c" (0, 0) (1 / 7)]),
    ("effect: the names of what an effect draws hide no name that the object uses",
      let s : Scene Rat :=
        { stage := [node "box" "b" |>.pos at(-2, 0), node "line" "l" |>.pos at(2, 0),
            coord "h0" at(0, 2), draw (Path.start (.anchor "box") |>.lineTo (.anchor "h0")
              |>.lineTo (.anchor "line")) |>.named "c"]
          play := [circumscribe "c", broadcast "c", focusOn "c"] }
      s.check.isEmpty && [(1 : Rat), 3, 9 / 2].all fun t =>
        (s.at t).problems.isEmpty && ((s.at t).drawing {}).errors.isEmpty),
    ("effect: the flash is a window of a quarter of the outline that enters at the start and \
        leaves at the end",
      let s := on (passingFlash "sq")
      [(1 / 10 : Rat), 1 / 2, 9 / 10].map (fun t => (shownMarks s t).map (·.style.trim)) ==
        [[some (0, 1 / 8)], [some (3 / 8, 5 / 8)], [some (7 / 8, 1)]]),
    ("effect: the circles of a broadcast start one after the other and fade",
      let s := on (broadcast "sq" .highlight 3 2 |>.during 1)
      [(1 / 8 : Rat), 3 / 8, 5 / 8, 7 / 8].map (fun t => (shownMarks s t).map (·.style.opacity)) ==
        [[some (3 / 4)], [some (1 / 4), some (3 / 4)], [some (1 / 4), some (3 / 4)],
          [some (1 / 4)]]),
    ("effect: a wave moves the points under the pulse and no other, and a text rides on it",
      let s : Scene Rat := on (wave "sq")
      let ys (t : Rat) : List Rat := ((s.at t).plan.pathOf? "sq").elim [] fun p =>
        p.coords.filterMap fun l => match l with
          | .exact x => some x.world.2
          | _ => none
      let word : Scene Rat :=
        { stage := [node "w" "word" |>.pos at(1, 1)], play := [wave "w"] }
      -- halfway, the pulse is at the middle of the object
      (ys 1).foldl max 0 == 5 / 4 && (ys 1).head? == some (-1) &&
        (ys (1 / 10)).foldl max 0 < 5 / 4 &&
        SceneChecks.centerAt word 1 "w" == some (1, 5 / 4) &&
        SceneChecks.centerAt word 0 "w" == some (1, 1)),
    ("effect: two effects run together on one object, and an effect has no reverse",
      problemsWith [together [circumscribe "s", passingFlash "s"]] == [] &&
        problemsWith [(circumscribe "s").reverse] == [.invalid 0 notReversible]),
    ("entrance: the outline is drawn in the first half with no fill, and the fill comes in the \
        second",
      let c : Clip Rat := borderThenFill "sq" |>.rate .linear |>.during 1
      let s := on c
      let look (s : Scene Rat) (t : Rat) := (SceneChecks.styleAt s t "sq").map fun st =>
        (st.trim, st.fillOpacity)
      [(1 / 4 : Rat), 1 / 2, 3 / 4, 1].map (look s) ==
          [some (some (0, 1 / 2), some 0), some (some (0, 1), some 0),
            some (some (0, 1), some (1 / 2)), some (none, none)] &&
        !(s.deltaAt "sq" 0).visible && s.table.all (·.whys.isEmpty) &&
        [(1 / 4 : Rat), 1 / 2, 3 / 4].all fun t =>
          look { stage := [sq], play := [c, c.reverse] } (1 + t) == look s (1 - t)),
    ("entrance: an arrow grows with its tip at the growing end",
      let s : Scene Rat :=
        { stage := [arrow at(0, 0) at(4, 0) |>.named "a"], play := [growArrow "a" |>.rate .linear] }
      s.check.isEmpty && (SceneChecks.styleAt s (1 / 2) "a").bind (·.trim) == some (0, 1 / 2) &&
        dark (pixelAt s (1 / 2) 0.62 0.5) && !dark (pixelAt s (1 / 2) 0.66 0.5)),
    ("entrance: an object spins in to its own pose",
      let s := on (spinIn "sq" (0, 0) |>.rate .linear)
      s.check.isEmpty && s.poseAt "sq" 1 == [] && (s.deltaAt "sq" 1).opacity == 1 &&
        s.poseAt "sq" 0 == [.turn (-1 / 2) (0, 0), .scale (1 / 100) (0, 0)] &&
        s.poseAt "sq" (1 / 2) ==
          [.turn (-1 / 2) (0, 0), .scale (101 / 200) (0, 0), .turn (1 / 4) (0, 0)]),
    ("entrance: objects spiral in to their own poses, from the stated distance",
      let s : Scene Rat :=
        { stage := [dot at(1, 0) |>.named "d"]
          play := [spiralIn [("d", (1, 0))] (0, 0) (1 / 2) 3 |>.rate .linear] }
      s.check.isEmpty && s.poseAt "d" 1 == [] && SceneChecks.centerAt s 0 "d" == some (-4, 0) &&
        SceneChecks.centerAt s 1 "d" == some (1, 0) && match drawnAt s (1 / 2) "d" with
          | some ({ center := some c, .. }, u) => distance u c ⟨0, -5 / 2 * u⟩ < 1e-9
          | _ => false),
    ("emphasis: an object blinks",
      let s := on (blink "sq")
      let seen (t : Rat) := (s.deltaAt "sq" t).visible
      s.dur == 1 && [(1 / 8 : Rat), 3 / 8, 5 / 8, 7 / 8].map seen == [false, true, false, true] &&
        s.check.isEmpty)]

/-- The checks of problems. -/
def problemChecks : Array (String × Bool) :=
  let good := inset "i" (0, 0) 2 (0, 0) (1 / 2, 1 / 2)
  #[("problem: an inset with a bad name, box, height or aspect is reported",
      problemsWith [] [] [good] == [] &&
        problemsWith [] [] [good, good] == [.badValue 0 "the name of the inset i"] &&
        problemsWith [] [] [{ good with hi := (1 / 2, 2) }] ==
          [.badValue 0 "the box of the inset i"] &&
        problemsWith [] [] [{ good with lo := (1 / 2, 0) }] ==
          [.badValue 0 "the box of the inset i"] &&
        problemsWith [] [] [inset "i" (0, 0) 0 (0, 0) (1 / 2, 1 / 2)] ==
          [.badValue 0 "the height of the inset i"] &&
        problemsWith [] [] [{ good with source := { height := 2, aspect := 1 } }] ==
          [.badValue 0 "the aspect of the inset i"] &&
        problemsWith [] [] [{ good with marks := some 0 }] ==
          [.badValue 0 "the lengths of the marks of the inset i"] &&
        problemsWith [] [] [inset "d" (0, 0) 2 (0, 0) (1 / 2, 1 / 2)] ==
          [.badValue 0 "the name of the inset d"]),
    ("problem: a clip that an inset cannot do is reported, and one that it can do is not",
      problemsWith [fadeIn "i", fade "i" (1 / 2), paint "i" .highlight, fadeOut "i"] [] [good] ==
          [] &&
        [slide "i" (1, 0), create "i", become "i" (dot at(0, 0)), circumscribe "i"].all fun c =>
          problemsWith [c] [] [good] == [.invalid 0 insetAct]),
    ("problem: a name fixed to the page that no object has, or that an inset has, is reported",
      let s (n : String) : Scene Rat :=
        { stage := [dot at(0, 0) |>.named "d"], insets := [good], pinned := [n], play := [wait] }
      (s "d").check == [] && (s "x").check == [.unknownObject 0 "x"] &&
        (s "i").check == [.badValue 0 "the inset i fixed to the page"]),
    ("problem: a camera move of an inset that the scene does not have is reported",
      problemsWith [(zoom 2).inView "j"] [] [good] == [.unknownObject 0 "j"]),
    ("problem: a trail of an unknown object, of itself, with a name that is taken, with bad times \
        or with bad parts is reported",
      problemsWith [] [trail "x"] == [.unknownObject 0 "x"] &&
        problemsWith [] [{ of := "d", name := "s" }] == [.badValue 0 "the name of the trail s"] &&
        problemsWith [] [{ of := "d", name := "a.b" }] ==
          [.badValue 0 "the name of the trail a.b"] &&
        problemsWith [] [{ trail "d" with start := 1, stop := some 0 }] ==
          [.badValue 1 "the times of the trail d-trail"] &&
        problemsWith [] [(trail "d").fading 0] == [.badValue 0 "the parts of the trail d-trail"] &&
        problemsWith [] [{ trail "d" with samples := 0 }] ==
          [.badValue 0 "the parts of the trail d-trail"]),
    ("problem: a camera that follows an object without a center, and a trail of it, are reported",
      let s : Scene Rat :=
        { stage := [node "o" "o" |>.pos at(0, 0), dot (.anchor "o" .north) |>.named "d"]
          trails := [trail "d"], play := [follow "d"] }
      s.check == [.noCenter 0 "d", .noCenter 0 "d"]),
    ("problem: an object on a path without places is reported with the name of the path",
      let s : Scene Rat :=
        { stage := [node "o" "o" |>.pos at(0, 0),
            segment (.anchor "o" .north) at(3, 3) |>.named "way",
            dot at(0, 0) |>.named "d"]
          play := [together [along "d" "way", follow "d"]] }
      s.check == [.noCenter 0 "way"]),
    ("problem: an entrance that grows from nothing is reported",
      problemsWith [spinIn "s" (0, 0) (1 / 2) 0] == [.invalid 0 noSize] &&
        problemsWith [growFrom "s" (0, 0) 0] == [.invalid 0 noSize] &&
        problemsWith [growFrom "s" (0, 0) (-1)] == [.invalid 0 noSize] &&
        problemsWith [growFrom "s" (0, 0), spinIn "d" (0, 0)] == []),
    ("problem: a displayed value that the scene does not track is reported",
      let s (x : String) (f : (String → Rat) → Elem Rat) : Scene Rat :=
        { trackers := [("x", 2)], derived := [readout "shown" x at(0, 0), f], play := [set "x" 3] }
      let ok (_ : String → Rat) : Elem Rat := dot at(0, 0)
      (s "x" ok).check == [] &&
        (s "y" ok).check == [.badValue 0
          "a value that the scene does not track, in the dependent element shown"] &&
        (s "x" fun v => dot (.pt (v "z", 0))).check == [.badValue 0
          "a value that the scene does not track, in the dependent element number 1"]),
    ("problem: a clip in a view that has no camera move is reported",
      problemsWith [(slide "s" (1, 0)).inView "i"] [] [good] == [.invalid 0 noCameraMove] &&
        problemsWith [(together [slide "s" (1, 0), zoom 2]).inView "i"] [] [good] == []),
    ("problem: two moves of one camera that do not go together are reported, and two that compose \
        are not",
      let bad (v : String) := [Scene.Problem.invalid 0 (cameraConflict v)]
      problemsWith [together [follow "d", cameraTo (0, 0) 4]] == bad "" &&
        problemsWith [together [follow "d", pan (1, 0)]] == bad "" &&
        problemsWith [together [follow "d", follow "s"]] == bad "" &&
        problemsWith [together [(follow "d").inView "i", (pan (1, 0)).inView "i"]] [] [good] ==
          bad "i" &&
        problemsWith [together [follow "d", zoom 2]] == [] &&
        problemsWith [together [pan (1, 0), zoom 2]] == [] &&
        problemsWith [together [follow "d", (pan (1, 0)).inView "i"]] [] [good] == [] &&
        problemsWith [seq [follow "d", cameraTo (0, 0) 4]] == []),
    ("problem: an effect whose numbers are out of range is reported",
      problemsWith [circumscribe "s" .highlight false (-1)] ==
          [.badValue 0 "the room of a circumscribed line"] &&
        problemsWith [focusOn "s" .highlight 0] == [.badValue 0 "the disk of a focus"] &&
        problemsWith [passingFlash "s" .highlight 2] ==
          [.badValue 0 "the share of a passing flash"] &&
        problemsWith [wave "s" (0, 1) 0] == [.badValue 0 "the share of a wave"] &&
        problemsWith [broadcast "s" .highlight 0] == [.badValue 0 "the circles of a broadcast"])]

/-- The checks of the numbers near those that the field does not hold. -/
def nearChecks : Array (String × Bool) :=
  #[("near: the direction of a turn is near the cosine and the sine, and exact at the quarters",
      ((List.range 101).all fun (i : Nat) =>
        let t : Rat := (i : Rat) / 50 - 1
        let u := Near.unit t
        let a := 2 * 3.141592653589793 * toFloat t
        Float.abs (toFloat u.1 - Float.cos a) < 1e-14 &&
          Float.abs (toFloat u.2 - Float.sin a) < 1e-14 &&
          -- a unit vector to 25 decimals
          let e := u.1 * u.1 + u.2 * u.2 - 1
          e < 1 / 10 ^ 25 && -1 / 10 ^ 25 < e) &&
        Near.unit (1 / 4) == (0, 1) && Near.unit (-1 / 2) == (-1, 0)),
    ("near: the turn of a direction is the turn, to 12 decimals",
      (List.range 100).all fun (i : Nat) =>
        let t : Rat := (i : Rat) / 100
        let e := Near.turnOf (Near.unit t) - t
        e < 1 / 10 ^ 12 && -1 / 10 ^ 12 < e),
    ("near: the rational value of a rational is the number, and that of a number of Q(√2) is near",
      [(0 : Rat), 1, -7 / 3, 355 / 113, 1 / 98765, 123456 / 789].all (fun q => Near.rat q == q) &&
        let q := Near.rat (⟨1, 1⟩ : QSqrt 2)
        (q - 1) * (q - 1) - 2 < 1 / 10 ^ 20 && -1 / 10 ^ 20 < (q - 1) * (q - 1) - 2),
    ("near: a square root, squared, is the number to 25 decimals",
      [(2 : Rat), 1 / 3, 1000, 4].all fun q =>
        let r := Near.sqrt q
        q - r * r < 1 / 10 ^ 23 && 0 ≤ q - r * r),
    ("near: a place on each kind of segment is where the renderer puts an object on the path",
      let paths : List (Elem Rat) :=
        [ circle at(0, 0) at(2, 0), ellipse at(0, 0) at(3, 0) at(0, 1),
          draw (Path.start at(0, 0) |>.quadTo at(1, 2) at(3, 0)
            |>.cubicTo at(4, -1) at(5, 2) at(6, 0)),
          polyline [at(0, 0), at(1, 1), at(3, 0)], polygon [at(0, 0), at(2, 1), at(1, 3)],
          segment at(0, 0) at(3, 1) |>.bend (1 / 3),
          draw (.segs [.move at(1, 0), .arc at(0, 0) at(0, 3) true, .arcBy at(0, 0) (-1 / 5),
            .hv at(2, 2), .vh at(3, 0), .outIn at(5, 0) (1 / 8) (3 / 8) 1]) ]
      paths.all fun p =>
        let s : Scene Rat :=
          { stage := [p |>.named "way", dot at(0, 0) |>.named "d"]
            play := [together [along "d" "way", follow "d"]] }
        s.check.isEmpty && [(1 / 5 : Rat), 1 / 2, 7 / 9].all fun t =>
          followError s "" "d" t < 1 / 50)]

/-- The checks. -/
def checks : Array (String × Bool) :=
  sceneChecks ++ cameraChecks ++ trailChecks ++ placeChecks ++ numberChecks ++ valueChecks ++
    effectChecks ++ problemChecks ++ nearChecks

end PILeanTest.SceneCameraChecks
