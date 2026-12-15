/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture
import PILean.Picture.Hiding

/-!
# What a picture can hide, and three rules of the picture core

The checks of the picture core that the trust package relies on, in a module that imports the
core only (so that a change to one of these rules is checked again quickly):

* **The routes.** One picture for each of the 23 routes of `PILean.Picture.Hiding`:
  `Picture.hidden` names that route and no other (a low opacity makes the ink faint too, so the
  route `pageInk` comes with `opacity`); a picture that uses a feature within its bounds
  names none; the named styles of the light and the dark theme use none, and every role of the two
  themes has the contrast of a line, and the tint of each the contrast of a fill.
* **Effective values.** Each variant of the review of the routes gives an entry: an ink of alpha
  zero, a fixed color near the page of either theme, an opacity that is low only as a product,
  scalings and matrices that collapse a scope, texts with `\rule`, `\phantom`, `\raisebox`,
  `\kern`, `\tiny` or `^^`, a large dot, a negative `shorten`, a `trim` outside the path, a large
  amplitude, a negative label distance, a long pin, a role that a theme names, a mixture with an ink
  of alpha zero, a tip of a negative scale; a fixed color equal to a page, a mixture with the page,
  and a tip in the color of the page; locations with offsets on the page in and out of a view.
* **A floating field.** A picture over `Float` is floating whatever marks it has: a picture of one
  named coordinate lists `#picture` with the reason `floating`.
* **A right angle on the page.** With a unit, a right-angle mark whose ends have constant offsets
  in points is checked on the page: a mark at 45° on the page is refused. Without a scale of the
  page, the mark is not checked and has the reason `unchecked`.
* **The marks and the whole drawing.** Two segments clipped to different windows have the same
  marks (`Picture.MarksExactly`) and do not draw the same (`Picture.SameDrawing`).
* **A transformed scope.** In a scope that the author transformed, an element that takes a location
  from a name outside the scope is `misused`; one that names an element of the scope is not.

## Main definitions

* `routeFixtures`, `withinBounds`, `checks`.
-/

namespace PILeanTest.HidingChecks

open PILean PILean.Picture

/-- The segment of every fixture of a route. -/
def seg : Elem Rat := segment at(0, 0) at(4, 0)

/-- A picture of `seg` in the style `st`. -/
def styled (st : StyleDelta) : Picture Rat where
  elems := [seg.style st]

/-- A picture whose segment is filled with a small picture as a pattern tile (route 17). -/
def tiled : Picture Rat where
  elems := [seg.style { fill := some (.pattern (.tile "t")) }]
  pics := [("t", { body := [] })]

/-- A picture whose segment is covered by a filled rectangle drawn after it (route 7). -/
def covered : Picture Rat where
  elems := [seg, draw (.rect at(-1, -1) at(5, 1)) |>.style { fill := some (.flat .ink true) }]

/-- The segment and the filled rectangle in the other order: the rectangle is drawn first. -/
def underneath : Picture Rat where
  elems := [draw (.rect at(-1, -1) at(5, 1)) |>.style { fill := some (.flat .ink true) }, seg]

/-- The fixture of each route: the route, and a picture that uses it. -/
def routeFixtures : List (Hide × Picture Rat) :=
  [ (.clip, { elems := [seg.clip (.rect at(0, -1) at(2, 1))] }),
    (.clipOut, { elems := [seg.clipOut (.rect at(0, -1) at(2, 1))] }),
    (.opacity, styled { opacity := some 0 }),
    (.pageInk, styled { stroke := some .page }),
    (.thin, styled { width := some 0 }),
    (.dash, styled { dash := some (.pattern [1, 20]) }),
    (.covers, covered),
    (.cut, styled { trim := some (0, 1 / 4) }),
    (.lineless, styled { decoration := some { kind := .crosses } }),
    (.raise, styled { decoration := some { kind := .zigzag, raise := 4 } }),
    (.shadow, styled { shadow := some {} }),
    (.double, styled { double := some 5 }),
    (.halo, styled { halo := some 4 }),
    (.rounded, styled { rounded := some 50 }),
    (.view, { elems := [seg], view := some ((0, 0), (1, 1)) }),
    (.miter, styled { miterLimit := some 100 }),
    (.pic, tiled),
    (.shapeOffset, { elems := [seg], shapes := [("s", { outline := [.move ⟨0, 0, 10, 0⟩] })] }),
    (.tip, styled { tips := some { head := [{ reversed := true }] } }),
    (.labelDistance, { elems := [.leaf (.path "" (.segment at(0, 0) at(4, 0)) {}
        [{ text := "$x$", distance := some 50 }])] }),
    (.frame, { elems := [seg], frame := some { fill := some (.flat .ink) } }),
    (.collapse, { elems := [scope [seg] |>.scale (1 / 20)] }),
    (.text, { elems := [seg.label "$\\kern-80em x$"] }) ]

/-- Pictures that use a feature of a route within its bounds: a double line, a dashed line, a
short `shorten` either way, rounded corners of a small radius, a filled region drawn first, a dot
drawn last, a view that holds every point, an opacity of three quarters, a short trim, a scope
scaled by a half and turned, an accent of the theme, a tinted fill, a text of formulas, a label
and a pin near their element, a tip of the default scale. -/
def withinBounds : List (Picture Rat) :=
  [ styled { double := some 2 }, styled { dash := some .dashed },
    styled { shorten := some (2, -2) }, styled { rounded := some 3 }, underneath,
    { elems := [seg, dot at(2, 0)] }, { elems := [seg], view := some ((-1, -1), (5, 1)) },
    styled { opacity := some (3 / 4) }, styled { trim := some (0, 3 / 4) },
    { elems := [scope [seg] |>.scale (1 / 2) |>.rotate (1 / 4)] },
    styled { stroke := some (.accent 1) },
    { elems := [draw (.rect at(0, 0) at(1, 1)) |>.style { fill := some (.flat (.accent 0)) }] },
    { elems := [seg.label "$\\frac{\\alpha}{2} \\le x_1$"] },
    { elems := [.leaf (.path "" (.segment at(0, 0) at(4, 0)) {}
        [{ text := "$x$", distance := some (-5) }])] },
    { elems := [node "n" "a" |>.pos at(0, 0) |>.pin "p" .above 20] },
    styled { tips := some { head := [{}] } } ]

/-- A segment and a node at its end moved `dx` points to the right on the page, in a view to the
end of the segment, with ten points to a unit. -/
def offsetNode (dx : Rat) : Picture Rat where
  elems := [seg, node "n" "x" |>.pos (.nudge (.pt (4, 0)) (dx, 0))]
  view := some ((-1, -1), (5, 1))
  unit := some 10

/-- The variants of the review of the routes: each must give an entry of `Picture.hidden`. -/
def reviewVariants : List (String × Picture Rat) :=
  [ ("ink of alpha zero", styled { stroke := some (.rgba ⟨0, 0, 0, 0⟩) }),
    ("near the light page", styled { stroke := some (.rgba ⟨254, 254, 254, 255⟩) }),
    ("near the dark page", styled { stroke := some (.rgba ⟨25, 25, 28, 255⟩) }),
    ("opacity of a scope times the element's",
      { elems := [((seg.opacity (1 / 2)).groupOpacity (1 / 2)).groupOpacity (1 / 2)] }),
    ("stroke opacity times opacity", { elems := [(seg.strokeOpacity (3 / 10)).opacity (3 / 10)] }),
    ("scope scaled to a ten-thousandth", { elems := [scope [seg] |>.scale (1 / 10000)] }),
    ("scaleXY 1 0", { elems := [scope [segment at(0, 0) at(0, 4)] |>.scaleXY 1 0] }),
    ("the zero matrix", { elems := [scope [seg] |>.matrix 0 0 0 0] }),
    ("an element scaled by zero", { elems := [seg.scale 0] }),
    ("a rule in a node", { elems := [seg, node "n" "$\\rule{20em}{20em}$" |>.pos at(2, 0)] }),
    ("a phantom label", { elems := [seg.label "\\phantom{important}"] }),
    ("a raised label", { elems := [seg.label "\\raisebox{60em}{x}"] }),
    ("a text ink of alpha zero",
      { elems := [seg, node "n" "x" |>.pos at(2, 1) |>.textInk (.rgba ⟨0, 0, 0, 0⟩)] }),
    ("a large dot", { elems := [seg, dot at(2, 0) |>.minSize 300 300] }),
    ("a negative shorten", { elems := [seg.shorten (-200) (-200)] }),
    ("a trim outside the path", { elems := [seg.trim (-2) 3] }),
    ("a large amplitude", { elems := [seg.decorate { kind := .zigzag, amplitude := 200 }] }),
    ("a negative label distance", { elems := [.leaf (.path "" (.segment at(0, 0) at(4, 0)) {}
        [{ text := "$x$", distance := some (-500) }])] }),
    ("a long pin", { elems := [node "n" "a" |>.pos at(0, 0) |>.pin "far" .above 2000] }),
    ("a fill of a near-page ink over a mark", { elems := [seg, draw (.rect at(-1, -1) at(5, 1))
        |>.style { fill := some (.flat (.rgba ⟨255, 255, 255, 254⟩) true) }] }),
    ("tiny text", { elems := [seg.label "\\tiny x" |>.textSize 4] }),
    ("a kern that moves a label", { elems := [seg.label "$\\kern-80em x$"] }),
    ("a role that a theme names", styled { stroke := some (.role (.named "nosuch")) }),
    ("a mixture with an ink of alpha zero",
      styled { stroke := some (.mix .ink (.rgba ⟨0, 0, 0, 0⟩) 1) }),
    ("a tip of a negative scale", styled { tips := some { head := [{ scale := -50 }] } }),
    ("the white page as a fixed color", styled { stroke := some (.rgba ⟨255, 255, 255, 255⟩) }),
    ("the dark page as a fixed color", styled { stroke := some (.rgba ⟨24, 24, 27, 255⟩) }),
    ("a mixture with the page", styled { stroke := some (.mix .ink .page (9 / 10)) }),
    ("a tip in the color of the page",
      styled { tips := some { head := [{ ink := some .page, fill := some .page }] } }),
    ("a text with ^^", { elems := [seg.label "$^^5chref$"] }),
    ("a negative space", { elems := [seg.label "$a\\!\\!\\!b$"] }),
    ("a node outside its view by an offset", offsetNode 100),
    ("a tinted fill of a light gray",
      { elems := [draw (.rect at(0, 0) at(1, 1)) |>.style
        { fill := some (.flat (.rgba ⟨200, 200, 200, 255⟩)) }] }) ]

/-- A picture of one named coordinate, over a floating field. -/
def namedFloat : Picture Float where
  elems := [coord "A" (.pt (1 / 3, 0))]

/-- A right-angle mark from `(0, 0)` toward `(1, 0)` and toward `b`, in a picture with the given
unit and view. -/
def angle (b : Coord Rat) (unit : Option Rat := some 10)
    (view : Option ((Rat × Rat) × (Rat × Rat)) := some ((-2, -2), (2, 2))) : Picture Rat where
  unit := unit
  view := view
  elems := [rightAngle (.pt (1, 0)) (.pt (0, 0)) b]

/-- A segment from `(0, 0)` to `(6, 0)`, clipped to a window two wide from `x`. -/
def clipped (x : Rat) : Picture Rat where
  elems := [(segment (.pt (0, 0)) (.pt (6, 0))).clip (.rect (.pt (x, -1)) (.pt (x + 2, 1)))]

set_option maxRecDepth 4096 in
/-- The two clipped segments have the same marks for every measure. -/
theorem clipped_marks : (clipped 0).MarksExactly (clipped 4).marks := fun _ => rfl

/-- The two clipped segments do not draw the same: their groups differ. -/
theorem clipped_not_same : ¬ (clipped 0).SameDrawing (clipped 4) := by decide

/-- Two named points, and a segment between them in a scope that the author shifted. -/
def shiftedScope : Picture Rat where
  elems := [coord "a" (.pt (0, 0)), coord "b" (.pt (1, 0)),
    scope [segment (.anchor "a") (.anchor "b")] |>.shift (1, 0)]

/-- A scope that the author shifted, with its own named points and a segment between them. -/
def shiftedOwn : Picture Rat where
  elems := [scope [coord "a" (.pt (0, 0)), coord "b" (.pt (1, 0)),
    segment (.anchor "a") (.anchor "b")] |>.named "s" |>.shift (1, 0)]

/-- The segment between the two named points, shifted itself. -/
def shiftedSegment : Picture Rat where
  elems := [coord "a" (.pt (0, 0)), coord "b" (.pt (1, 0)),
    segment (.anchor "a") (.anchor "b") |>.shift (1, 0)]

/-- True if the picture has the problem `misused` for a name outside a transformed scope. -/
def scopeMisused (p : Picture Rat) : Bool :=
  p.problems.any fun pr => match pr with
    | .misused _ m => m == Impl.scopeName
    | _ => false

/-- The roles of PILean's themes. -/
def themeRoles : List Ink :=
  [.ink, .faint, .accent 0, .accent 1, .accent 2, .series 0, .series 1, .series 2, .series 3,
    .series 4, .series 5]

/-- The checks. -/
def checks : Array (String × Bool) :=
  (routeFixtures.map fun (h, p) =>
    (s!"hiding: the route {h.word} is found, and no other",
      p.hidden.any (·.2 == h) &&
        p.hidden.all fun (_, r) => r == h || (h, r) == (.opacity, .pageInk))
    ).toArray ++
  (reviewVariants.map fun (n, p) => (s!"hiding: {n} gives an entry", !p.hidden.isEmpty)).toArray ++
  #[("hiding: the 23 routes have a fixture each",
      routeFixtures.length == 23 && (routeFixtures.map (·.1)).eraseDups.length == 23),
    ("hiding: a feature within its bounds is no route", withinBounds.all (·.hidden == [])),
    ("hiding: a node inside its view by an offset is no route", (offsetNode 5).hidden == []),
    ("hiding: the named styles of the light and the dark theme use no route",
      (Theme.light.styles ++ Theme.dark.styles).all (fun (_, s) => s.hides.isEmpty)),
    ("hiding: every role of the themes has the contrast of a line, and its tint that of a fill",
      themeRoles.all fun i => !Hide.faint i 1 Hide.minContrast &&
        !(Paint.flat i).faint 1),
    ("floating: a picture of one named coordinate over Float lists the picture as floating",
      namedFloat.inexact == [(floatingFieldId, [.floating])] && namedFloat.problems.isEmpty),
    ("right angle: with a unit and constant offsets, a mark at 45° on the page is refused, and \
        one at 90° on the page is not",
      (angle (.nudge (.pt (0, 1)) (10, 0))).problems.length == 1 &&
        (angle (.nudge (.pt (0, 1)) (0, 10))).problems.isEmpty &&
        (angle (.nudge (.pt (0, 1)) (0, 10))).inexact.isEmpty),
    ("right angle: without a scale of the page, a mark with an offset is not checked: unchecked",
      (angle (.nudge (.pt (0, 1)) (10, 0)) none none).problems.isEmpty &&
        (angle (.nudge (.pt (0, 1)) (10, 0)) none none).inexact.any
          (·.2.contains .unchecked) &&
        (angle (.pt (1, 1)) none none).problems.length == 1),
    ("marks: two segments clipped to different windows have the same marks and draw differently",
      decide ((clipped 0).plan.groups.map (·.clip) ≠ (clipped 4).plan.groups.map (·.clip))),
    ("scope: a name outside a transformed scope is misused; a name of the scope and a transformed \
        element are not",
      scopeMisused shiftedScope && !scopeMisused shiftedOwn && !scopeMisused shiftedSegment &&
        shiftedOwn.problems.isEmpty && shiftedSegment.problems.isEmpty)]

end PILeanTest.HidingChecks
