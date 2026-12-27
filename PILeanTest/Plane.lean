/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic),
  GPT-6.3 Astra (OpenAI)
-/
import PILeanTest.Examples

/-!
# Checks of plane figures, arcs, shape metadata, the plane palette and exact points

* Arcs (`Outline.arc`): the pieces, their ends, and the radial error against the stated bound.
* The frame (`Plane.Frame`): the map and its inverse, fitting (everything inside the padding, the
  page used across its width), clipping of lines and rays.
* Labels: the box of a label stands `offset` pixels from its point in every placement.
* Metadata (`Canvas.ShapeInfo`): the SVG elements and attributes, escaping and reduction of
  hostile values, inert output, and the same pixels with and without metadata.
* The plane palette: the WCAG contrast requirements of `PILean.Style`, light and dark.
* Plane figures: deterministic, inert, light and dark twins of one structure.
* Exact points: the integer square root and `sqrtBall` (certified by squaring), the worked
  instances (`PILeanTest.PlaneExact`: Gaussian rationals, ℚ(√5), ℤ[ζ₅]) certified exactly and
  within their radii, and the exact gallery figure's markers at the frame's images of its
  points.
-/

namespace PILeanTest.PlaneChecks

open PILean PILean.Plane PILean.Exact PILeanTest.PlaneExact

/-- True if `s` contains `t`. -/
def has (s t : String) : Bool := (s.splitOn t).length > 1

/-- True if two floats differ by at most `tol`. -/
def near (a b : Float) (tol : Float := 1e-9) : Bool := (a - b).abs ≤ tol

/-- True if two points differ by at most `tol` in each coordinate. -/
def nearPt (p q : Point) (tol : Float := 1e-9) : Bool := near p.x q.x tol && near p.y q.y tol

/-- The largest distance from the circle `(c, r)` of the points of the path's cubics, sampled
256 times each. -/
def radialError (c : Point) (r : Float) (p : Outline) : Float := Id.run do
  let mut cur : Point := ⟨0, 0⟩
  let mut worst := 0
  for cmd in p.cmds do
    match cmd with
    | .move q => cur := q
    | .cubic a b q =>
      for i in [0:257] do
        let t := i.toFloat / 256
        worst := max worst (((Outline.bezierAt [cur, a, b, q] t) - c).norm - r).abs
      cur := q
    | _ => pure ()
  return worst

/-- The checks of arcs. -/
def arcs : Array (String × Bool) :=
  let c : Point := ⟨10, -4⟩
  let sweeps : List (Float × Float) :=
    [(0, 1.5707963267948966), (0.3, 2.9), (-1, -5.5), (2, 2.1), (0, 6.283185307179586),
      (1, 1 - 4.2), (0, 0.001)]
  #[("arc: pieces of at most a quarter turn",
      Outline.arcPieceCount 1.5707963267948966 == 1 && Outline.arcPieceCount 1.6 == 2 &&
      Outline.arcPieceCount (-3.2) == 3 && Outline.arcPieceCount 6.3 == 4 &&
      Outline.arcPieceCount 100 == 4 && Outline.arcPieceCount 0 == 1),
    ("arc: no pieces for a sweep or radius that is not finite",
      Outline.arcPieceCount ((0 : Float) / 0) == 0 &&
      (Outline.arc c 2 0 ((1 : Float) / 0)).cmds.isEmpty &&
      (Outline.arc c ((0 : Float) / 0) 0 1).cmds.isEmpty),
    ("arc: the quarter-turn error bound is 2.73e-4 of the radius",
      near (Outline.arcError 1 1.5707963267948966) 2.7253e-4 1e-7),
    ("arc: starts and ends on the circle at the given angles",
      sweeps.all fun (a, b) =>
        let p := Outline.arc c 2 a b
        let tau := 6.283185307179586
        let b' := a + max (-tau) (min tau (b - a))
        match (p.cmds[0]? : Option OutlineCmd), (p.cmds.back? : Option OutlineCmd) with
        | some (.move s), some (.cubic _ _ e) =>
          nearPt s ⟨c.x + 2 * a.cos, c.y + 2 * a.sin⟩ &&
            nearPt e ⟨c.x + 2 * b'.cos, c.y + 2 * b'.sin⟩
        | _, _ => false),
    ("arc: within the stated error of the circle, and near it (not far below the bound)",
      sweeps.all fun (a, b) =>
        let p := Outline.arc c 3 a b
        let n := Outline.arcPieceCount (b - a)
        let tau := 6.283185307179586
        let δ := (max (-tau) (min tau (b - a))) / n.toFloat
        let bound := Outline.arcError 3 δ
        let e := radialError c 3 p
        e ≤ bound * 1.0001 + 1e-12 && (bound < 1e-9 || e ≥ bound * 0.5)),
    ("arc: arcTo continues a path with a line to the arc's start",
      match (((Outline.empty.moveTo c).arcTo c 1 0 1).close).cmds.toList with
      | [.move _, .line q, .cubic .., .close] => nearPt q ⟨c.x + 1, c.y⟩
      | _ => false),
    ("arc: a full turn closes on itself",
      match (Outline.arc c 1 0.5 (0.5 + 6.283185307179586)).cmds.toList with
      | .move s :: rest =>
        rest.length == 4 && (match rest.getLast? with
          | some (.cubic _ _ e) => nearPt s e 1e-12
          | _ => false)
      | _ => false)]

/-- The checks of the frame. -/
def frames : Array (String × Bool) :=
  let f : Frame := { scale := 40, ox := 100, oy := 80, width := 200, height := 160 }
  let pts : List Point := [⟨0, 0⟩, ⟨1.5, -2⟩, ⟨-3, 0.25⟩]
  let reaches : Array Reach := #[Reach.around ⟨-2, -1⟩ 4, Reach.around ⟨3, 2⟩ 4,
    ⟨⟨3, 0⟩, ⟨-2, -10, 60, 10⟩⟩]
  let fit := Frame.fit reaches 480 none 12
  let inside := fun (fr : Frame) (pad : Float) => reaches.all fun r =>
    let q := fr.toScreen r.at_
    q.x + r.off.x0 ≥ pad - 1e-6 && q.x + r.off.x1 ≤ fr.width - pad + 1e-6 &&
      q.y + r.off.y0 ≥ pad - 1e-6 && q.y + r.off.y1 ≤ fr.height - pad + 1e-6
  let fitH := Frame.fit reaches 480 (some 200) 12
  #[("frame: y up, one scale", nearPt (f.toScreen ⟨1, 1⟩) ⟨140, 40⟩),
    ("frame: toWorld inverts toScreen", pts.all fun p => nearPt (f.toWorld (f.toScreen p)) p),
    ("frame: the view is the world box of the page",
      let v := f.view
      near v.x0 (-2.5) && near v.x1 2.5 && near v.y0 (-2) && near v.y1 2),
    ("fit: every reach inside the padding", inside fit 12),
    ("fit: the page used across its width (a reach touches each side)",
      let xs := reaches.map fun r => ((fit.toScreen r.at_).x + r.off.x0,
        (fit.toScreen r.at_).x + r.off.x1)
      near (xs.foldl (fun m p => min m p.1) 1e9) 12 1e-6 &&
        near (xs.foldl (fun m p => max m p.2) (-1e9)) 468 1e-6),
    ("fit: the height is whole and fits", fit.height == fit.height.round && fit.height > 24),
    ("fit: with a height, inside the padding both ways", inside fitH 12 && fitH.height == 200),
    ("fit: no reaches gives a frame of positive scale",
      (Frame.fit #[] 100 none 10).scale > 0),
    ("fit: non-finite reaches are left out",
      let g := Frame.fit (reaches.push (Reach.around ⟨(0 : Float) / 0, 1⟩ 2)) 480 none 12
      g.scale == fit.scale),
    ("clip: a line across the box ends on its sides",
      clipLine ⟨-5, 5⟩ ⟨0, 5⟩ ⟨0, 0, 10, 10⟩ |>.any fun (a, b) =>
        nearPt a ⟨0, 5⟩ && nearPt b ⟨10, 5⟩),
    ("clip: a ray starts at its point",
      clipLine ⟨2, 2⟩ ⟨3, 3⟩ ⟨0, 0, 10, 10⟩ (ray := true) |>.any fun (a, b) =>
        nearPt a ⟨2, 2⟩ && nearPt b ⟨10, 10⟩),
    ("clip: a line that misses the box, a ray pointing away and a point give nothing",
      (clipLine ⟨-5, 20⟩ ⟨5, 20⟩ ⟨0, 0, 10, 10⟩).isNone &&
      (clipLine ⟨2, 2⟩ ⟨1, 1⟩ ⟨5, 5, 10, 10⟩ (ray := true)).isNone &&
      (clipLine ⟨2, 2⟩ ⟨2, 2⟩ ⟨0, 0, 10, 10⟩).isNone)]

/-- The checks of labels: the box stands `offset` pixels from the point in every placement (its
nearest point along the placement's direction), and a centred label is centred on it. -/
def labels : Array (String × Bool) :=
  let st := Style.light
  let places : List Placement := [.above, .below, .left, .right, .aboveLeft, .aboveRight,
    .belowLeft, .belowRight, .toward 1, .toward (-2.5)]
  #[("label: the box is offset pixels from its point in every placement",
      places.all fun pl =>
        let (b, _) := labelBox st "x²+1" 15 6 pl
        let d := pl.screenDir
        let corners : List Point := [⟨b.x0, b.y0⟩, ⟨b.x1, b.y0⟩, ⟨b.x0, b.y1⟩, ⟨b.x1, b.y1⟩]
        near (corners.foldl (fun m q => min m (q.x * d.x + q.y * d.y)) 1e9) 6 1e-9),
    ("label: centred on the point when centred",
      let (b, base) := labelBox st "abc" 15 6 .center
      near (b.x0 + b.x1) 0 && near (b.y0 + b.y1) 0 && near base.x 0),
    ("label: the label's box is part of the figure's reaches",
      let items := #[point ⟨0, 0⟩, point ⟨1, 0⟩, label "a long label on the right" ⟨1, 0⟩ .right]
      let fig : Plane.Figure := { items }
      let fr := fig.frame
      let (b, _) := labelBox st "a long label on the right" st.plane.labelSize
        st.plane.labelOffset .right
      (fr.toScreen ⟨1, 0⟩).x + b.x1 ≤ fr.width - fig.padding + 1e-6)]

/-- The SVG of a drawing with the built-in lettering as text. -/
def svgOf (s : Canvas.Shape) : String := Canvas.Shape.toSvg s 100 100 "sans-serif"

/-- The checks of shape metadata. -/
def metadata : Array (String × Bool) :=
  let disc := Canvas.Shape.path (Canvas.circle ⟨50, 50⟩ 30) (some (.solid ⟨200, 30, 30, 255⟩))
  let info : Canvas.ShapeInfo :=
    { title := "a disc", description := "radius 30", cssClass := "disc main", id := "d1",
      leanDecl := "Foo.bar" }
  let tagged := Canvas.Shape.tagged info disc
  let svg := svgOf tagged
  let hostile : Canvas.ShapeInfo :=
    { title := "</title><script>alert(1)</script>", description := "a & b < c",
      cssClass := "x\" onload=\"evil() javascript:", id := "a b<c>", leanDecl := "N\"><script>" }
  let hsvg := svgOf (.tagged hostile disc)
  let px := fun (s : Canvas.Shape) =>
    (Canvas.Shape.toImage s 100 100 TextEngine.lettering ⟨255, 255, 255, 255⟩).data.data
  #[("metadata: title, desc, id, class and data-lean-decl in SVG",
      has svg "<title>a disc</title>" && has svg "<desc>radius 30</desc>" &&
      has svg "id=\"d1\"" && has svg "class=\"disc main\"" && has svg "data-lean-decl=\"Foo.bar\""),
    ("metadata: the SVG is inert", Svg.isInert svg),
    ("metadata: no wrapper without metadata", svgOf (.tagged {} disc) == svgOf disc),
    ("metadata: hostile values escaped or reduced, and the SVG inert",
      Svg.isInert hsvg && !has hsvg "<script" && has hsvg "&lt;/title&gt;" &&
      has hsvg "id=\"a_b_c_\"" && !has hsvg " onload=" && !has hsvg "javascript:" &&
      has hsvg "class=\"x_ onload__evil__ javascript_\"" && has hsvg "a &amp; b &lt; c"),
    ("metadata: the image is the same with and without it", px tagged == px disc),
    ("metadata: merge keeps fields and joins classes",
      let a : Canvas.ShapeInfo := { title := "t", cssClass := "a" }
      let m := a.merge { cssClass := "b", id := "i" }
      m.title == "t" && m.cssClass == "a b" && m.id == "i"),
    ("metadata: item modifiers fill the fields",
      match (point ⟨0, 0⟩ |>.named "P" |>.describedBy "a point" |>.withClass "pt" |>.withId "p"
          |>.declRef `PILean.Plane.point) with
      | .shape _ _ i => i.title == "P" && i.description == "a point" && i.cssClass == "pt" &&
          i.id == "p" && i.leanDecl == "PILean.Plane.point"
      | _ => false),
    ("metadata: a plane item's metadata reaches the figure's SVG",
      let items := #[point ⟨0, 0⟩ |>.named "the origin" |>.declRef `PILean.Plane.point,
        point ⟨1, 1⟩]
      let fig : Plane.Figure := { items }
      has fig.toSvg "<title>the origin</title>" &&
        has fig.toSvg "data-lean-decl=\"PILean.Plane.point\"")]

/-- The contrast of `c` against `bg` with `tint` laid over it at opacity `a`, mixed in sRGB (as
browsers and PILean's images of plane figures composite). -/
def contrastOnTint (c tint bg : Rgba) (a : Float) : Float :=
  contrast c (srgbOver { tint with a := (a * 255).round.toUInt8 } bg)

/-- True if a plane palette meets the requirements of `PILean.Style` on a background: the ink at
least 7:1, every accent and the faint colour at least 4.5:1 on the background; on a fill tinted
with one accent, the ink at least 7:1, that accent at least 4.5:1, the faint colour at least
3:1. -/
def meetsContrast (p : PlaneStyle) (bg : Rgba) : Bool :=
  contrast p.ink bg ≥ 7 && p.accents.all (contrast · bg ≥ 4.5) && contrast p.faint bg ≥ 4.5 &&
    p.accents.all fun t =>
      contrastOnTint p.ink t bg p.fillOpacity ≥ 7 && contrastOnTint t t bg p.fillOpacity ≥ 4.5 &&
      contrastOnTint p.faint t bg p.fillOpacity ≥ 3

/-- The checks of the plane palette. -/
def palette : Array (String × Bool) :=
  #[("palette: light meets the contrast requirements on the light background",
      meetsContrast PlaneStyle.light Style.light.background),
    ("palette: dark meets the contrast requirements on the dark background",
      meetsContrast PlaneStyle.dark Style.dark.background),
    ("palette: three accents, Style.dark carries the dark plane colours",
      PlaneStyle.light.accents.size == 3 && PlaneStyle.dark.accents.size == 3 &&
      Style.dark.plane == PlaneStyle.dark && Style.light.plane == PlaneStyle.light),
    ("palette: the check fails for an ink too light",
      !meetsContrast { PlaneStyle.light with ink := ⟨180, 180, 180, 255⟩ } Style.light.background),
    ("palette: accents wrap round", PlaneStyle.light.accent 4 == PlaneStyle.light.accent 1),
    ("palette: tones resolve to the style's roles",
      Tone.ink.resolve PlaneStyle.dark == PlaneStyle.dark.ink &&
      (Tone.accent 2).resolve PlaneStyle.light == PlaneStyle.light.accent 2 &&
      Tone.faint.resolve PlaneStyle.light == PlaneStyle.light.faint)]

/-- The checks of plane figures. -/
def figures : Array (String × Bool) :=
  let disks := Examples.PlaneFigures.disks
  let dark := { disks with style := Style.dark }
  #[("figure: deterministic SVG and PNG",
      disks.toSvg == disks.toSvg && disks.toPng.map (·.data) == disks.toPng.map (·.data)),
    ("figure: every gallery plane figure is inert and has pixels",
      Examples.planes.all fun (_, f) => Svg.isInert f.toSvg && f.toPng.isSome),
    ("figure: the dark twin has the same frame and the dark colours",
      dark.frame == disks.frame && has dark.toSvg (Svg.rgbHex PlaneStyle.dark.ink) &&
      !has dark.toSvg (Svg.rgbHex (PlaneStyle.light.accent 0))),
    ("figure: the page width is the given width",
      disks.frame.width == 520 && disks.pixelSize.1 == 520),
    ("figure: a given view is fitted",
      let f : Plane.Figure :=
        { items := #[], view := some ⟨0, 0, 4, 2⟩, width := 420, padding := 10 }
      near f.frame.scale 100 1e-6 && f.frame.height == 220),
    ("figure: stroke widths stay in pixels at every scale",
      let items := #[segment ⟨0, 0⟩ ⟨1, 0⟩, point ⟨0, 1⟩]
      let at_ := fun (w : Float) => ({ items, width := w } : Plane.Figure).toSvg
      has (at_ 200) "stroke-width=\"2\"" && has (at_ 900) "stroke-width=\"2\""),
    ("figure: a line reaches the edges of the page",
      let items := #[line ⟨0, 0⟩ ⟨1, 0⟩, point ⟨0, 1⟩, point ⟨2, -1⟩]
      let f : Plane.Figure := { items }
      match drawGeom f.env {} (.line ⟨0, 0⟩ ⟨1, 0⟩) with
      | #[.path p _ _ _] => match p.cmds.toList with
        | [.move a, .line b] => near a.x 0 && near b.x f.frame.width
        | _ => false
      | _ => false),
    ("figure: ToOutputs gives an SVG, a PNG and a PDF",
      (PILean.Trust.ToOutputs.outputs disks).map (·.format.name) == #["svg", "png", "pdf"])]

/-- The checks of exact points. -/
def exact : Array (String × Bool) :=
  let isqrtOk := fun (n : Nat) => let s := isqrt n; s * s ≤ n && n < (s + 1) * (s + 1)
  let qs : List Rat := [2, 3, 5, 1 / 3, 10, 7 / 11, 12345 / 7, 1 / 1000000, 2 ^ 70 + 1]
  let ks : List Nat := [0, 1, 8, 30, 64]
  let gold := QSqrt5.phi
  let zeta := (List.range 5).map Zeta5.pow
  let fig := zetaSteps
  #[("isqrt: floor square roots, small and large",
      (List.range 3000).all isqrtOk && [10 ^ 30, 10 ^ 30 - 1, 2 ^ 127, 2 ^ 128 + 7].all isqrtOk),
    ("sqrtBall: certified by squaring, radius at most 2^-(k+1)",
      qs.all fun q => ks.all fun k =>
        let b := sqrtBall q k
        sqrtCertified q b && b.radius * 2 ^ (k + 1) ≤ 1),
    ("rational points: their own balls, drawn at their conversions",
      PlanePoint.re ((1 / 3 : Rat), (2 : Rat)) 9 == ⟨1 / 3, 0⟩ &&
      PlanePoint.toPoint ((1 / 4 : Rat), (-3 : Rat)) == ⟨0.25, -3⟩),
    ("Gaussian rationals: exact", PlanePoint.toPoint (GaussQ.mk (1 / 2) (-1)) == ⟨0.5, -1⟩),
    ("Q(√5): the golden ratio's balls are certified and within 2^-k",
      ks.all fun k =>
        let b := RealValue.ball gold k
        gold.certifies b && b.radius * 2 ^ k ≤ 1 && b.radius ≥ 0),
    ("Q(√5): balls of large coefficients certified and within 2^-k",
      ([⟨3, -1000⟩, ⟨-7 / 3, 12345 / 17⟩, ⟨0, 1⟩] : List QSqrt5).all fun x => ks.all fun k =>
        let b := RealValue.ball x k
        x.certifies b && b.radius * 2 ^ k ≤ 1),
    ("Q(√5): drawn near its value",
      near (RealValue.toFloat gold) 1.618033988749895 1e-15),
    ("Q(√5): the sign is decided exactly",
      QSqrt.nonneg (⟨-2, 1⟩ : QSqrt5) && !QSqrt.nonneg (⟨-3, 1⟩ : QSqrt5) &&
      QSqrt.nonneg (⟨3, -1⟩ : QSqrt5) && !QSqrt.nonneg (⟨2, -1⟩ : QSqrt5)),
    ("Z[ζ5]: the balls of sin 72° and sin 144° are certified",
      [true, false].all fun plus => ks.all fun k =>
        let b := Zeta5.sinBall plus k
        let c : Rat := if plus then 2 else -2
        -- (4 lo)² ≤ 10 ± 2√5 ≤ (4 hi)², each side compared in Q(√5)
        QSqrt.le (⟨16 * b.lo * b.lo, 0⟩ : QSqrt5) ⟨10, c⟩ &&
          QSqrt.le (⟨10, c⟩ : QSqrt5) ⟨16 * b.hi * b.hi, 0⟩ &&
          b.lo ≥ 0),
    ("Z[ζ5]: the real parts are certified, every radius within 2^-k",
      zeta.all fun z => ks.all fun k =>
        z.realPart.certifies (PlanePoint.re z k) && (PlanePoint.re z k).radius * 2 ^ k ≤ 1 &&
          (PlanePoint.im z k).radius * 2 ^ k ≤ 1 && (PlanePoint.im z k).radius ≥ 0),
    ("Z[ζ5]: the points are the fifth roots of unity",
      (List.range 5).all fun j =>
        nearPt (PlanePoint.toPoint (Zeta5.pow j)) (rootOfUnity 5 j) 1e-15),
    ("Z[ζ5]: sums of large coefficients within 2^-k",
      let z : Zeta5 := ⟨#[100, -2000, 37, 999]⟩
      ks.all fun k =>
        (PlanePoint.im z k).radius * 2 ^ k ≤ 1 && (PlanePoint.re z k).radius * 2 ^ k ≤ 1),
    ("exact figure: the steps in the window are 1, ζ and ζ⁴",
      (List.range 5).filter inWindow == [0, 1, 4]),
    ("exact figure: each point's marker is centred at the frame's image of its conversion",
      zeta.all fun z =>
        let q := fig.env.frame.toScreen (PlanePoint.toPoint z)
        (drawItem fig.env (Plane.Exact.point z)).all fun s =>
          match s with
          | .path p _ _ _ _ => match p.bounds with
            | some b => nearPt ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩ q 1e-9
            | none => false
          | _ => false),
    ("exact figure: the unit circle's points are the scale away from the origin's image",
      let o := fig.frame.toScreen ⟨0, 0⟩
      zeta.all fun z =>
        near ((fig.frame.toScreen (PlanePoint.toPoint z)) - o).norm fig.frame.scale 1e-9)]

/-- The kinds of the problems of a figure. -/
def kinds (fig : Plane.Figure) : Array ProblemKind := fig.problems.map (·.kind)

/-- Fixed page checks of stroke ink, round caps and competing automatic labels. -/
private def inkLayoutChecks : Array (String × Bool) :=
  let page := fun (items : Array Item) =>
    ({ items, style := { text := TextEngine.lettering },
       view := some ⟨-1, -1, 1, 1⟩, padding := 0, width := 200, height := some 200 } : Plane.Figure)
  let bar := fun (y w : Float) => segment ⟨-0.7, y⟩ ⟨0.7, y⟩ |>.width w
  let title := fun (pl : Placement) => label "M" ⟨0, 0⟩ pl
  let cap := fun (w : Float) => segment ⟨-0.5, 0⟩ ⟨0, 0⟩ |>.width w
  let thick := bar 0.22 40
  let placed := (page #[title .auto, thick]).autoPlaced
  let free := label "MMMM" ⟨0, -0.9⟩ .auto
  let across := label "MMMMMMMMMM" ⟨0, -0.9⟩ (.across 0)
  let pair := (page #[free, across]).autoPlaced
  let triple := (page #[free, free, across]).autoPlaced
  #[("auto avoids the ink of a wide stroke drawn after the label",
      placed.problems.isEmpty && (labelOf placed.env placed.leaves[0]!).any (·.1.y0 > 98)),
    ("a fixed label over the ink stays put and gets a warning",
      (kinds (page #[title .aboveRight, thick])).contains .labelOverItem &&
      (kinds (page #[title .below, thick])).isEmpty),
    ("the stroke can graze an empty formula corner but must clear the drawn glyph",
      let formula := fun (x : Float) => { TextEngine.lettering with
        native := false, measure := fun _ _ => 40, ascent := 0.5, descent := 0.5
        shape := fun _ _ _ => { fill := Outline.rect x (-7) 10 14 } }
      let chord := segment ⟨-0.4, 0.01⟩ ⟨0.4, 0.41⟩ |>.width 12
      let f := page #[title .center, chord]
      (kinds { f with style := { text := formula 30 } }).isEmpty &&
      (kinds { f with style := { text := formula 0 } }).contains .labelOverItem &&
      (kinds { f with style := { text := formula 6.5 } }).contains .labelOverItem &&
      (kinds { f with style := { text := formula 8 } }).isEmpty),
    ("an outlined label inside a rim must clear the full stroke and its box the centerline",
      let f := fun (r : Float) => page #[title .center |>.size 20, (circle ⟨0, 0⟩ r).width 4]
      let pen := fun (x : Float) => { TextEngine.lettering with
        native := false, measure := fun _ _ => 40, ascent := 0.5, descent := 0.5
        shape := fun _ _ _ => { strokes := Outline.polyline #[⟨20, 0⟩, ⟨20 + x, 0⟩]
                                strokeWidth := 1 } }
      let hits := fun r t => (kinds { f r with style := { text := t } }).contains .labelOverItem
      !hits 0.23 (pen 19.4) && hits 0.23 (pen 19.48) && hits 0.23 (pen 20.068) &&
      hits 0.22 (pen 10) && hits 0.23 { pen 10 with native := true }),
    ("italic outlines use the canvas scale and keep a pixel beside a straight stroke",
      let item := title .center |>.size 20
      let t := { TextEngine.lettering with
        native := false, measure := fun _ _ => 40, ascent := 0.5, descent := 0.5
        shape := fun _ size _ => { fill := Outline.rect 15 (-(size * 0.38)) 10 1 } }
      let hits := fun it y =>
        let f := page #[it, bar y 4]
        (kinds { f with style := { text := t } }).contains .labelOverItem
      !hits item 0.11 && hits item.italic 0.11 && !hits item.italic 0.117 &&
      hits item.italic 0.10),
    ("italic ink can reach a stroke beyond the measured height",
      let item := title .center |>.size 20
      let t := { TextEngine.lettering with
        native := false, measure := fun _ _ => 40, ascent := 0.5, descent := 0.5
        shape := fun _ size _ => { fill := Outline.rect 15 (-(size * 0.49)) 10 1 } }
      let fig := fun it y => { page #[it, bar y 0.8] with style := { text := t } }
      let slanted := fig item.italic 0.108
      slanted.toSvg.contains "M95 89.117" && (kinds slanted).contains .labelOverItem &&
      (kinds (fig item 0.108)).isEmpty && (kinds (fig item.italic 0.12)).isEmpty),
    ("bold upright strokes include the pen radius beyond the measured width",
      let t := { TextEngine.lettering with
        native := false, measure := fun _ _ => 40
        shape := fun _ _ w => { strokes := Outline.polyline #[⟨40, 0⟩, ⟨40, 1⟩]
                                strokeWidth := 4 * w } }
      let hits := fun it x =>
        let f := page #[it, segment ⟨x, -0.4⟩ ⟨x, 0.4⟩ |>.width 1]
        (kinds { f with style := { text := t } }).contains .labelOverItem
      let item := title .center
      hits item.bold 0.23 && !hits item 0.23 && !hits item.bold 0.24),
    ("italic lettering extends past the last upright letter",
      let t := { TextEngine.lettering with native := false }
      let hits := fun it x =>
        let f := page #[it, segment ⟨x, -0.4⟩ ⟨x, 0.4⟩ |>.width 1]
        (kinds { f with style := { text := t } }).contains .labelOverItem
      let item := label "MMMMMMMMMMMM" ⟨0, 0⟩ .center
      hits item.italic 0.74 && !hits item 0.74 && !hits item.italic 0.8),
    ("round caps reach the corner of the box only within the stroke radius",
      (kinds (page #[title .aboveRight, cap 14])).contains .labelOverItem &&
      (kinds (page #[title .aboveRight, cap 11])).isEmpty),
    ("an unavoidable overlap with a wide stroke is reported",
      (kinds (page #[title .auto, bar 0 100])).contains .labelOverItem),
    ("a finite stroke must fit with its full width and its round ends",
      (kinds (page #[bar (-1) 12])).contains .outside &&
      (kinds (page #[segment ⟨0, 0⟩ ⟨0.98, 0⟩ |>.width 12])).contains .outside &&
      (kinds (page #[bar (-0.8) 12])).isEmpty),
    ("infinite lines and rays terminate at the frame",
      (kinds (page #[line ⟨0, 0⟩ ⟨1, 1⟩, ray ⟨0, 0⟩ ⟨1, 0⟩])).isEmpty),
    ("line and ray clipping uses the unrounded frame in either direction",
      [200.1, 200.5, 200.6, 200.9].all fun w =>
        let f := page #[line ⟨0, 0⟩ ⟨1, 0⟩, ray ⟨0, 0⟩ ⟨1, 0⟩, line ⟨0, 0⟩ ⟨0, 1⟩,
          ray ⟨0, 0⟩ ⟨0, -1⟩]
        (kinds { f with width := w, height := some w }).isEmpty),
    ("a shaft can cross its end edge but must clear the other sides",
      let across := (line ⟨0, 0.98⟩ ⟨1, 0.98⟩).width 40
      let down := (line ⟨0.98, 0⟩ ⟨0.98, -1⟩).width 40
      let along := (line ⟨0, 0.8⟩ ⟨-1, 0.8⟩).width 40
      [across, down, across.dashed #[50, 50], down.dashed #[50, 50]].all
          (fun it => (kinds (page #[it])).contains .outside) &&
        (kinds (page #[along, along.dashed #[50, 50], along.dashed #[10, 2]])).isEmpty),
    ("a ray origin and a dash short of the edge still need room for their caps",
      let shoot := fun x => (ray ⟨x, 0⟩ ⟨1, 0⟩).width 20
      (kinds (page #[shoot (-0.95)])).contains .outside &&
      (kinds (page #[(shoot 0).dashed #[95, 30]])).contains .outside &&
      (kinds (page #[shoot (-0.9), (shoot 0).dashed #[90, 30]])).isEmpty),
    ("a diamond and a different marker meet at their drawn edges",
      let left := (point ⟨-0.3, 0⟩).marker .diamond |>.size 20 |>.halo false
      [(MarkerShape.dot, 45.0), (.square, 43), (.ring, 50), (.diamond, 50),
        (.cross, 25 + 5 * Float.sqrt 2)].all fun (m, touch) =>
        let close := fun (gap room : Float) =>
          let dx := touch + gap * (if m == .cross then Float.sqrt 2 else 1)
          let right := (point ⟨-0.3 + dx / 100, 0⟩).marker m |>.size 20 |>.halo false
          ((page #[left, right]).problems { markerGap := room }).any (·.kind == .markersTooClose)
        close (-0.01) 0 && !close 0 0 && close 0 2 && close 1 2 && !close 2 2 && !close 4 2),
    ("a small dot fits inside a bare ring but can touch its inner edge",
      let ring := (point ⟨0, 0⟩).marker .ring |>.size 20 |>.halo false
      let dot := fun x => (point ⟨x, 0⟩).size 5 |>.halo false
      (kinds (page #[ring, dot 0.08])).isEmpty &&
      (kinds (page #[dot 0.09, ring])).contains .markersTooClose &&
      (kinds (page #[ring.halo true, dot 0])).contains .markersTooClose),
    ("nested bare rings can have exactly the requested clearance",
      let ring := fun r => (point ⟨0, 0⟩).marker .ring |>.size r |>.halo false
      (kinds (page #[ring 20, ring 10.4])).isEmpty &&
      (kinds (page #[ring 10.41, ring 20])).contains .markersTooClose),
    ("diagonal corners and halos count but a cross has open spaces",
      let shape := fun m x y => (point ⟨x, y⟩).marker m |>.size 20 |>.halo false
      let sq := shape .square 0 0
      let small := (point ⟨0.17, 0⟩).size 3 |>.halo false
      (kinds (page #[sq, shape .square 0.35 0.35])).contains .markersTooClose &&
      (kinds (page #[sq, shape .square 0.38 0.38])).isEmpty &&
      (kinds (page #[sq.halo true, shape .square 0.38 0.38])).contains .markersTooClose &&
      (kinds (page #[small, shape .cross 0 0])).isEmpty),
    ("a ray can end at the frame but its head must fit",
      let along := ray ⟨0, 0.98⟩ ⟨1, 0.98⟩
      (kinds (page #[along])).isEmpty &&
      (kinds (page #[along.withArrow])).contains .outside &&
      (kinds (page #[(ray ⟨0, 0⟩ ⟨1, 0⟩).withArrow])).isEmpty),
    ("dash gaps leave the fixed and preferred automatic position free",
      let dashed := thick.dashed #[5, 200]
      (kinds (page #[title .aboveRight, dashed])).isEmpty &&
      ((page #[title .auto, dashed]).autoPlaced.leaves[0]!.geom matches
        .label _ _ .aboveRight (some _))),
    ("a dash gap must allow room for the cap at the preferred margin",
      let check := fun (len : Float) preferred =>
        let dashed := (bar 0.10 4).dashed #[len, 200]
        let f := (page #[title .auto, dashed]).autoPlaced
        f.problems.isEmpty &&
          (f.leaves[0]!.geom matches .label _ _ .aboveRight (some _)) == preferred
      check 69 true && check 71 false),
    ("an unattached point reserves its nominal ring in the preferred margin",
      let check := fun x preferred =>
        let dot := (point ⟨x, 0.10⟩).size 2 |>.halo false
        let f := (page #[title .auto, dot]).autoPlaced
        f.problems.isEmpty &&
          (f.leaves[0]!.geom matches .label _ _ .aboveRight (some _)) == preferred
      check 0.23 true && check 0.22 false),
    ("odd patterns alternate across repeats and round caps reach past dash ends",
      let onInk := fun ds => (kinds (page #[title .aboveRight, thick.dashed ds])).contains
        .labelOverItem
      !onInk #[5, 115, 5] && onInk #[5, 65, 5] && onInk #[60, 200] &&
      !onInk #[5, 10, 5, 200] && onInk #[5, 65, 5, 200]),
    ("reversing a path reverses its dash origin",
      let back := segment ⟨0.7, 0.22⟩ ⟨-0.7, 0.22⟩ |>.width 40
      (kinds (page #[title .aboveRight, thick.dashed #[45, 200]])).isEmpty &&
      (kinds (page #[title .aboveRight, back.dashed #[45, 200]])).contains .labelOverItem),
    ("a gap at the page edge is clear but a dash cap can extend past it",
      let edge := segment ⟨0, 0⟩ ⟨1, 0⟩ |>.width 12
      (kinds (page #[edge.dashed #[90, 20]])).isEmpty &&
      (kinds (page #[edge.dashed #[95, 20]])).contains .outside),
    ("each marker includes only its own halo and outline",
      let clips := fun m x halo =>
        (kinds (page #[(point ⟨x, 0⟩).size 20 |>.marker m |>.halo halo])).contains .outside
      clips .diamond 0.77 true && clips .cross 0.74 false && clips .ring 0.76 false &&
      !clips .square 0.80 true && !clips .dot 0.8 false && clips .dot 0.8 true &&
      !clips .diamond 0.75 false && clips .diamond 0.75 true),
    ("the engine supplies glyphs for the label",
      let blank := fun t => (kinds (page #[label t ⟨0, 0⟩])).contains .degenerate
      blank "\u00a0" && blank "\u202f" && blank "\u3000" &&
        blank "\u2002\u2003\u2009" && !blank "M\u202f"),
    ("a single odd dash length alternates across multiple repeats",
      let short := (bar 0 2).dashed #[20]
      (kinds (page #[title .center, short])).isEmpty &&
      (kinds (page #[label "M" ⟨0.2, 0⟩, short])).contains .labelOverItem),
    ("the pattern continues at a vertex and across the frame edge of a ray",
      let bend := (polyline #[⟨-0.5, 0.2⟩, ⟨0, 0.2⟩, ⟨0, -0.5⟩]).dashed #[10, 100]
      let shaft := (ray ⟨0, 0⟩ ⟨1, 0⟩).dashed #[110, 10]
      (kinds (page #[label "M" ⟨0, 0.15⟩, bend])).isEmpty && (kinds (page #[shaft])).isEmpty),
    ("a zero first dash still has a round cap at the start of the SVG path",
      let dots := (bar 0 8).dashed #[0, 200]
      (kinds (page #[label "M" ⟨-0.7, 0⟩, dots])).contains .labelOverItem &&
      (kinds (page #[title .center, dots])).isEmpty),
    ("a small dash period has bounded work and a conservative envelope",
      (kinds (page #[title .center, (bar 0 2).dashed #[1e-14, 1e-14]])).contains .labelOverItem),
    ("a filled marker can cover the whole label, a bare ring can surround it",
      let dot := (point ⟨0.05, 0⟩).size 30 |>.halo false
      (kinds (page #[title .center, dot])).contains .labelOverItem &&
      (kinds (page #[title .center, dot.marker .ring])).isEmpty),
    ("ink can have zero advance and a positive advance can lack ink",
      let f := page #[title .center]
      let noWidth := { TextEngine.lettering with measure := fun _ _ => 0 }
      let noShape := { TextEngine.lettering with shape := fun _ _ _ => {} }
      (kinds { f with style := { text := noWidth } }).isEmpty &&
      (kinds { f with style := { text := noShape } }).contains .degenerate),
    ("a label without visible text is reported",
      (kinds (page #[label " \u200b " ⟨0, 0⟩])).contains .degenerate),
    ("automatic labels share a constrained edge in either input order",
      pair.problems.isEmpty && (page #[across, free]).problems.isEmpty &&
      (pair.leaves[0]!.geom matches .label "MMMM" _ .aboveRight (some _)) &&
      (pair.leaves[1]!.geom matches .label "MMMMMMMMMM" _ (.toward _) (some _))),
    ("both earlier labels can move for a constrained third label",
      triple.problems.isEmpty && (triple.leaves.extract 0 2).all fun lf =>
        match lf.geom with
        | .label "MMMM" _ _ (some d) => d > 6 && d ≤ 6 + autoReach.toFloat
        | _ => false),
    ("two labels with no separate positions still report the overlap",
      (kinds (page #[across, across])).contains .labelOverlap)]

/-- The checks of the layout checks and of automatic placement. -/
def layoutChecks : Array (String × Bool) :=
  let base := fun (items : Array Item) => ({ items, width := 300 } : Plane.Figure)
  let overlapping := base #[point ⟨0, 0⟩, point ⟨3, 1⟩, label "first label" ⟨1, 1⟩,
    label "second label" ⟨1.1, 1⟩]
  let overSegment := base #[segment ⟨0, 0⟩ ⟨3, 0⟩, point ⟨1.5, 1⟩,
    label "crossing" ⟨1.5, 0.05⟩ .below (some 0)]
  let outsideView : Plane.Figure :=
    { items := #[point ⟨0, 0⟩, point ⟨5, 5⟩], view := some ⟨-1, -1, 1, 1⟩, width := 200 }
  let close := base #[point ⟨0, 0⟩, point ⟨0.01, 0⟩, point ⟨3, 3⟩]
  let near := base #[circle ⟨0, 0⟩ 1, point ⟨1.001, 0⟩, point ⟨-2, -2⟩]
  let declared := base #[circle ⟨0, 0⟩ 1 |>.named "the circle",
    point ⟨1.001, 0⟩ |>.incident .outside "the circle",
    point ⟨-2, -2⟩]
  let faintInk := base #[segment ⟨0, 0⟩ ⟨1, 1⟩ |>.color ⟨235, 235, 235, 255⟩]
  let darkOnly := base #[label "navy" ⟨0, 0⟩ |>.color ⟨20, 20, 90, 255⟩, point ⟨1, 1⟩]
  let autoFig := base #[segment ⟨0, 0⟩ ⟨2, 2⟩, segment ⟨0, 0⟩ ⟨-2, 2⟩, segment ⟨0, 0⟩ ⟨0, -2⟩,
    point ⟨0, 0⟩, label "P" ⟨0, 0⟩ .auto]
  let chosen := (autoFig.autoPlaced.leaves.filterMap fun lf => match lf.geom with
    | .label _ _ pl _ => some pl
    | _ => none)
  let failing := { overlapping with checks := .fail }
  let outs := PILean.Trust.ToOutputs.outputs failing
  let warnOuts := PILean.Trust.ToOutputs.outputs overlapping
  let zeta := Zeta5.pow 1
  #[("checks: overlapping labels", (kinds overlapping).contains .labelOverlap),
    ("checks: a label over a segment it is not attached to",
      (kinds overSegment).contains .labelOverItem),
    ("checks: a point outside the page", (kinds outsideView).contains .outside),
    ("checks: markers that read as one", (kinds close).contains .markersTooClose),
    ("checks: a point too near a circle with no incidence recorded",
      (kinds near).contains .undecidedIncidence),
    ("checks: an incidence recorded satisfies the check",
      (kinds declared).isEmpty),
    ("checks: a colour of too little contrast", (kinds faintInk).contains .lowContrast),
    ("checks: a colour that fails only in the dark twin",
      (darkOnly.problems.any fun p => p.kind == .lowContrast && has p.message "dark twin") &&
      !(darkOnly.problems.any fun p => p.kind == .lowContrast && has p.message "its style")),
    ("checks: the gallery's plane figures have no problems",
      Examples.planes.all fun (_, f) => f.problems.isEmpty),
    ("checks: fail stops the outputs, warn reports on the SVG",
      outs.all (fun o => match o.bytes () with | .error _ => true | .ok _ => false) &&
      (warnOuts[0]!.problems ()).size > 0 && (warnOuts[1]!.problems ()).isEmpty &&
      (match warnOuts[0]!.bytes () with | .ok _ => true | .error _ => false)),
    ("checks: ignore reports nothing",
      ({ overlapping with checks := .ignore } : Plane.Figure).checkMessages.isEmpty),
    ("auto: the first free side is taken, clear of the three segments",
      chosen.size == 1 && chosen[0]! != .aboveRight && chosen[0]! != .aboveLeft &&
      chosen[0]! != .auto && autoFig.problems.isEmpty),
    ("auto: a figure without auto labels is drawn as it is",
      (Examples.PlaneFigures.constructions.autoPlaced).toSvg ==
        Examples.PlaneFigures.constructions.toSvg),
    ("exact incidence: ζ is inside the window, decided exactly",
      diskIncidence? zeta windowCentre windowRadius == some .inside &&
      diskIncidence? (Zeta5.pow 2) windowCentre windowRadius == some .outside &&
      diskIncidence? ((1 : Rat), (0 : Rat)) ((0 : Rat), (0 : Rat)) (1 : Rat) == some .on),
    ("exact incidence: the title records it",
      match Plane.Exact.pointNearDisk zeta windowCentre windowRadius "the window" with
      | .shape _ l i => l.incidences == #[(.inside, "the window")] && i.title == "inside the window"
      | _ => false)]

/-- The checks of explorers. -/
def explorerChecks : Array (String × Bool) :=
  let x := Examples.PlaneFigures.windowRadius
  let outs := PILean.Trust.ToOutputs.outputs x
  let fs := (outs[0]!.frames ()).getD default
  let bad : Explorer := { x with axisValues := x.axisValues.pop }
  let g := Explorer.grid "r" #["1", "2"] #["a", "b", "c"] fun i j =>
    ExplorerFrame.ofPlane { items := #[point ⟨i.toFloat, j.toFloat⟩] }
  let steps := Plane.stepper #[("one", { items := #[point ⟨0, 0⟩] }),
    ("two", { items := #[point ⟨0, 0⟩, point ⟨2, 1⟩] })]
  #[("explorer: a slider of seven frames, well formed", x.valid && x.frames.size == 7 &&
      x.values == 7 && x.steps == 1),
    ("explorer: the poster's SVG carrying every frame, its PNG and PDF, then an SVG per frame",
      outs.map (·.format.name) == #["svg", "png", "pdf"] ++ Array.replicate 7 "svg" &&
      outs.map (·.name) == #["", "", ""] ++ (List.range 7).toArray.map (s!"-frame-{·}") &&
      fs.frames.size == 7 &&
      fs.axisValues == x.axisValues && fs.axisName == "r"),
    ("explorer: every frame is inert", fs.frames.all fun f => Svg.isInert f.document),
    ("explorer: the slider's frames share one frame (scale and size)",
      let ws := x.frames.map (·.width)
      let hs := x.frames.map (·.height)
      ws.all (· == ws[0]!) && hs.all (· == hs[0]!)),
    ("explorer: an ill-formed explorer cannot be rendered",
      !bad.valid && (match (PILean.Trust.ToOutputs.outputs bad)[0]!.bytes () with
        | .error _ => true | .ok _ => false)),
    ("explorer: a grid is axis-major", g.valid && g.frames.size == 6 &&
      ((g.frameAt 1 2).map (·.drawing)).isSome && (g.frameAt 2 0).isNone),
    ("explorer: a step sequence plays as an animation of its steps",
      let a := steps.toAnimation 0 0.5
      steps.valid && a.frameCount == 2 && a.posterPng.isOk),
    ("plane animation: one frame for every step",
      (Plane.animation #[{ items := #[point ⟨0, 0⟩] }, { items := #[point ⟨1, 1⟩] }] 1).frameCount
        == 2)]

/-- The checks of the extensions of plots and graphs. -/
def extensionChecks : Array (String × Bool) :=
  let l := (Examples.equalAxes.layout)[0]!
  let ppx := l.area.width / (l.sx.hi - l.sx.lo)
  let ppy := l.area.height / (l.sy.hi - l.sy.lo)
  let g := Examples.GraphFigures.fixedGraph
  let pos := Examples.GraphFigures.fixedPositions
  let lay := g.fixedLayoutAt pos 150 .aroundNodes 6
  let straight := g.fixedLayoutAt pos 150 .straight
  let centre := fun (b : Box) => (⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩ : Point)
  let hub := lay.nodes[0]!.box
  let crossing := lay.edges.filter fun e => e.src == 4 && e.dst == 2
  let clear := crossing.all fun e => (e.path.flatten 0.25).all fun pl =>
    pl.points.all fun q => distToBox q hub ≥ 5
  let webNodes := g.nodes.mapIdx fun i n =>
    ({ id := s!"n{i}", name := n.label, lines := #[n.label] } : PILean.Graph.WebNode)
  let item := Plane.Exact.graph Examples.PlaneFigures.ringGraph Examples.PlaneFigures.ringPositions
  let lv := item.leaves
  #[("plot: equal aspect gives as many pixels per unit across as down",
      (ppx - ppy).abs ≤ 1),
    ("plot: bands drawn under the series, in SVG and PNG",
      let lettered := { Examples.equalAxes with
        style := { Examples.equalAxes.style with text := .lettering } }
      has lettered.toSvg "|y| ≤ 1/2" && Examples.equalAxes.toPng.isSome &&
      has (Examples.dark Examples.equalAxes).toSvg (Svg.rgbHex Style.dark.inkMuted)),
    ("graph: the fixed layout keeps the given positions",
      let c0 := centre lay.nodes[0]!.box
      (List.range 5).all fun i =>
        let c := centre lay.nodes[i]!.box
        nearPt (c - c0) ⟨150 * pos[i]!.x, -150 * pos[i]!.y⟩ 1.01),
    ("graph: one route per valid edge", lay.edges.size == g.validEdges.size),
    ("graph: around nodes, an edge through the hub is bent clear of it, and not when straight",
      crossing.size == 1 && clear &&
      (straight.edges.filter fun e => e.src == 4 && e.dst == 2).all fun e =>
        (e.path.flatten 0.25).any fun pl => (polylineSegments pl).any fun (a, b) =>
          segmentMeetsBox a b hub),
    ("graph: the fixed layout draws as SVG, PNG and web SVG",
      Svg.isInert (lay.toSvg {}) && Svg.isInert (lay.toWebSvg webNodes #[]) &&
      has (lay.toWebSvg webNodes #[]) "id=\"n0\""),
    ("graph: exact positions convert",
      let le := g.fixedLayoutExact (#[((0 : Rat), (0 : Rat)), (0, 1), (6 / 5, 0), (0, -1),
        (-6 / 5, 0)] : Array (Rat × Rat)) 150 .aroundNodes 6
      le.nodes.size == 5 && (le.nodes.zip lay.nodes).all fun (a, b) => a.box == b.box),
    ("plane graph: a point per node, a segment per edge, labels placed",
      (lv.filter fun lf => match lf.geom with | .point _ => true | _ => false).size == 7 &&
      (lv.filter fun lf => match lf.geom with | .segment .. => true | _ => false).size == 9)]

/-- True if two colours differ by at most `tol` levels in each channel. -/
def nearColour (a b : Rgba) (tol : Nat := 1) : Bool :=
  let d := fun (x y : UInt8) => if x ≥ y then (x - y).toNat else (y - x).toNat
  d a.r b.r ≤ tol && d a.g b.g ≤ tol && d a.b b.b ≤ tol

/-- The checks of compositing, regions, fills, markers, ticks, roles, exact constructions, the
narrow rendition and placement beside segments. -/
def styleChecks : Array (String × Bool) :=
  -- A: the image's pixel inside a tint is the sRGB composite, light and dark
  let tintItems := #[disk ⟨0, 0⟩ 1 |>.accent 0 |>.noOutline, point ⟨1.6, 1.6⟩ |>.halo false,
    point ⟨-1.6, -1.6⟩ |>.halo false]
  let tinted := fun (st : Style) =>
    ({ items := tintItems, width := 200, style := st } : Plane.Figure)
  let pixelOk := fun (st : Style) =>
    let f := tinted st
    let q := f.frame.toScreen ⟨0, 0⟩
    let px := (f.toImage 1).getpixel q.x.toUInt64.toNat q.y.toUInt64.toNat
    let c := st.plane.accent 0
    let expect := srgbOver { c with a := (st.plane.fillOpacity * 255).round.toUInt8 } st.background
    nearColour px expect 1
  -- B: the lens of two unit disks a unit apart
  let lensF : Plane.Figure := { items := #[lens ⟨0, 0⟩ 1 ⟨1, 0⟩ 1], width := 200 }
  let lensPath := match drawGeom lensF.env {} (.disks .intersection ⟨0, 0⟩ 1 ⟨1, 0⟩ 1) with
    | #[.path p _ _ _] => some p
    | _ => none
  let corner := lensF.frame.toScreen ⟨0.5, 0.8660254037844386⟩
  let arcs := regionArcs .intersection ⟨0, 0⟩ 1 ⟨1, 0⟩ 1
  -- E: a role in both themes
  let leftRole : PlaneRole := ⟨"left", ⟨1, 2, 3, 255⟩, ⟨4, 5, 6, 255⟩⟩
  let roles : PlaneStyle := { PlaneStyle.light with roles := #[leftRole] }
  -- F: exact algebra
  let E : Zeta5 := Zeta5.pow 1 - Zeta5.pow 2
  let root : SqrtOf QSqrt5 := ⟨⟨7 / 2, 1 / 2⟩⟩
  let cc := circleCircle (Zeta5.ofInt (-1)) (Zeta5.ofInt 1) root root
  let lc := lineCircle ((0 : Rat), (-3 : Rat)) ((0 : Rat), (3 : Rat)) ((0 : Rat), (0 : Rat))
    (2 : Rat)
  -- G: the narrow rendition
  let ref := PILeanTest.PlaneExact.reference
  let narrowOuts := PILean.Trust.ToOutputs.outputs ref
  -- J: a label beside a segment
  let besideItems := #[segment ⟨0, 0⟩ ⟨3, 1⟩, labelBeside "piece" ⟨0, 0⟩ ⟨3, 1⟩,
    point ⟨0, 0⟩, point ⟨3, 1⟩]
  let beside : Plane.Figure := { items := besideItems, width := 300 }
  #[("A: an image's tint is the sRGB composite (light)", pixelOk Style.light),
    ("A: an image's tint is the sRGB composite (dark)", pixelOk Style.dark),
    ("B: the lens is two exact arcs, closed, through the circles' crossings",
      arcs.size == 1 && arcs[0]!.size == 2 &&
      (match lensPath with
        | some p =>
            (p.cmds.filter fun c => match c with | .cubic .. => true | _ => false).size ≥ 2 &&
            (p.flatten 0.1).any fun pl => pl.points.any fun q => (q - corner).norm < 0.6
        | none => false)),
    ("B: disjoint, nested and crossing disks combine",
      (regionArcs .intersection ⟨0, 0⟩ 1 ⟨5, 0⟩ 1).isEmpty &&
      (regionArcs .union ⟨0, 0⟩ 1 ⟨5, 0⟩ 1).size == 2 &&
      (regionArcs .difference ⟨0, 0⟩ 2 ⟨0.2, 0⟩ 0.5).size == 2 &&
      (regionArcs .union ⟨0, 0⟩ 1 ⟨1, 0⟩ 1).size == 1),
    ("C: fill and outline styled apart",
      let lk : Look :=
        { tone := .accent 0, fill := some (.accent 1), fillOpacity := some 0.3, outline := false }
      match drawGeom lensF.env lk (.disk ⟨0, 0⟩ 1) with
      | #[.path _ (some (.solid c)) none _] => c.r == (PlaneStyle.light.accent 1).r &&
          c.a == (0.3 * 255 : Float).round.toUInt8
      | _ => false),
    ("D: every marker shape draws, with and without a halo, centred on its point",
      [MarkerShape.dot, .ring, .square, .diamond, .cross].all fun m => [true, false].all fun h =>
        let sh := lensF.env.marker { marker := m, halo := h } ⟨50, 50⟩
        sh.size == (if h then 2 else 1) && sh.all fun s => match s with
          | .path p _ _ _ _ => match p.bounds with
            | some b => nearPt ⟨(b.x0 + b.x1) / 2, (b.y0 + b.y1) / 2⟩ ⟨50, 50⟩ 1e-6
            | none => false
          | _ => false),
    ("D: a tick is its pixel length across its line at every scale",
      [200, 800].all fun (w : Float) =>
        let its := #[segment ⟨0, 0⟩ ⟨1, 0⟩, tickOn ⟨0, 0⟩ ⟨1, 0⟩ 0.5 (some 10)]
        let f : Plane.Figure := { items := its, width := w }
        match drawGeom f.env {} (.tick ⟨0.5, 0⟩ ⟨1, 0⟩ (some 10)) with
        | #[.path p _ _ _] => match p.cmds.toList with
          | [.move a, .line b] => near (a - b).norm 10 1e-9 && near a.x b.x 1e-9
          | _ => false
        | _ => false),
    ("E: a role takes its light colour, and its dark one on dark surfaces",
      (Tone.role "left").resolve roles == ⟨1, 2, 3, 255⟩ &&
      (Tone.role "left").resolve (roles.withColoursOf PlaneStyle.dark) == ⟨4, 5, 6, 255⟩ &&
      (Tone.role "missing").resolve roles == roles.ink),
    ("E: a label follows the role of the point it names",
      match Item.labelFor (point ⟨0, 0⟩ |>.role "left") "P" with
      | .shape (.label ..) l _ => l.tone == .role "left"
      | _ => false),
    ("E: bold and italic labels draw",
      let f : Plane.Figure := { items := #[label "x" ⟨0, 0⟩ |>.bold |>.italic, point ⟨1, 1⟩] }
      Svg.isInert f.toSvg && f.toPng.isSome),
    ("E: the reference figure meets contrast where each colour is drawn, light and dark",
      ref.problems.isEmpty),
    ("F: ℚ(√5) arithmetic: φ² = φ + 1, norm and conjugate",
      QSqrt5.phi * QSqrt5.phi == QSqrt5.phi + ⟨1, 0⟩ && QSqrt5.phi.norm == -1 &&
      QSqrt5.phi.conj == ⟨1 / 2, -1 / 2⟩),
    ("F: ℤ[ζ5] arithmetic: ζ · ζ⁴ = 1, the conjugate of ζ is ζ⁴, |E + 1|² = 3 + φ",
      Zeta5.pow 1 * Zeta5.pow 4 == Zeta5.ofInt 1 && (Zeta5.pow 1).conj == Zeta5.pow 4 &&
      (E + Zeta5.ofInt 1).normSq == ⟨7 / 2, 1 / 2⟩ && (Zeta5.pow 2).normSq == ⟨1, 0⟩),
    ("F: an exact square root, certified by squaring",
      [0, 8, 30, 64].all fun k =>
        let b := RealValue.ball root k
        b.radius * 2 ^ k ≤ 1 && (QSqrt.le (⟨b.lo * b.lo, 0⟩ : QSqrt5) ⟨7 / 2, 1 / 2⟩) &&
          (QSqrt.le (⟨7 / 2, 1 / 2⟩ : QSqrt5) ⟨b.hi * b.hi, 0⟩)),
    ("F: the circles' crossings are the lens's corners ±(ζ - ζ⁴), within 2^-k",
      match cc with
      | .two p q =>
        let c := Zeta5.pow 1 - Zeta5.pow 4
        [10, 40].all (fun k => (PlanePoint.re p k).radius * 2 ^ k ≤ 1 &&
          (PlanePoint.im p k).radius * 2 ^ k ≤ 1) &&
        nearPt (PlanePoint.toPoint p) (PlanePoint.toPoint c) 1e-12 &&
        nearPt (PlanePoint.toPoint q) (PlanePoint.toPoint (-c)) 1e-12
      | _ => false),
    ("F: a line meets a circle; midpoints and feet",
      (match lc with
        | .two p q => nearPt (PlanePoint.toPoint p) ⟨0, -2⟩ 1e-12 &&
            nearPt (PlanePoint.toPoint q) ⟨0, 2⟩ 1e-12
        | _ => false) &&
      footQ (3, 4) (0, 0) (1, 0) == (3, 0) &&
      nearPt (PlanePoint.toPoint (midpoint (Zeta5.pow 0) (Zeta5.pow 0 + Zeta5.pow 0))) ⟨1.5, 0⟩
        1e-12 &&
      ((foot ((3 : Rat), (4 : Rat)) ((0 : Rat), (0 : Rat)) ((1 : Rat), (0 : Rat))).map
        fun f => nearPt (PlanePoint.toPoint f) ⟨3, 0⟩ 1e-12).getD false),
    ("G: the narrow rendition, labels at full size, as outputs -narrow",
      narrowOuts.map (·.name) == #["", "", "", "-narrow", "-narrow"] &&
      (ref.narrow.map fun n => n.frame.width == 360 && n.style.plane.labelSize == 15).getD false &&
      (ref.narrow.map (·.problems.isEmpty)).getD false),
    ("I: SVG text is drawn as shapes by default, and always with LeAnTeX",
      let lettered := { ref with style := { ref.style with text := .lettering } }
      !has lettered.toSvg "<text" && has (lettered.toSvg (outlines := false)) "<text" &&
        !has (ref.toSvg (outlines := false)) "<text"),
    ("J: a label beside a segment clears it, at the least offset",
      beside.problems.isEmpty &&
      (beside.autoPlaced.leaves.any fun lf => match lf.geom with
        | .label _ _ (.toward _) (some _) => true
        | _ => false))]

/-- The checks of the data of the figures of exact points. -/
def figureData : Array (String × Bool) :=
  #[("steps: the steps 1, ζ and ζ⁴ end in the window",
      (List.range 5).filter PlaneExact.inWindow == [0, 1, 4] &&
        (List.range 5).map (fun j => diskIncidence? (Zeta5.pow j)
          PlaneExact.windowCentre PlaneExact.windowRadius) ==
            [some .inside, some .inside, some .outside, some .outside, some .inside]),
    ("reference: the points are on the circles that they record",
      let R := PlaneExact.Reference.R.radicand
      let E := PlaneExact.Reference.E
      let l := PlaneExact.Reference.left
      let r := PlaneExact.Reference.right
      let c := PlaneExact.Reference.corner
      (E - l).normSq == R && QSqrt.lt (E - r).normSq R && (-E - r).normSq == R &&
        QSqrt.lt (-E - l).normSq R &&
        [(c, l), (c, r), (-c, l), (-c, r)].all fun (p, q) => (p - q).normSq == R),
    ("reference: the third piece goes through 0",
      let x := PlaneExact.Reference.phiInv
      x.conj == x && QSqrt.lt ⟨0, 0⟩ x.realPart && QSqrt.lt x.realPart ⟨1, 0⟩ &&
        PlaneExact.Reference.G == x * x * x * PlaneExact.Reference.E)]

/-- The checks. -/
def checks : Array (String × Bool) :=
  arcs ++ frames ++ labels ++ metadata ++ palette ++ figures ++ exact ++ inkLayoutChecks ++
    layoutChecks ++ figureData ++ explorerChecks ++ extensionChecks ++ styleChecks

end PILeanTest.PlaneChecks
