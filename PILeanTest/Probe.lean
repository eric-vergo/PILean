/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean

/-!
# `pilean-probe`

`pilean-probe png|gif|apng|mov|mp4|mp4-fuzz|zlib|pdf|source|dot FILE` decodes the file with the
reader's default limits (zlib: an output cap of 256 MiB; `mp4-fuzz`: every truncation of the MP4 file and 2000
copies with random bytes changed, each read; `pdf`: the structural check of PDF files, `Pdf.check`;
`source`: the source record of any format, `Source.read?`; `dot`: the DOT reader, `Dot.parse`,
then the layered layout of its graph and its SVG, with the lettering; `dot-tex` the same with
LeAnTeX) and prints `ok` with the size of what
was decoded and exits with status 0, or `error` with the reason and exits with status 1 (also
for a file that cannot be read); `pilean-probe graph KIND N` lays out a generated graph and exits
with status 0; `pilean-probe plot CASE` draws a plot of data near the largest finite values
(`hostilePlot`) and exits with status 0. A wrong use of the command exits with status 2, so
status 0 means an accepting verdict and nothing else. The test driver runs it on hostile inputs
under limits (`PILeanTest.Bounds`); it imports only the library, so what it costs is what the
reader costs.
-/

open PILean

/-- A busy loop of `n` steps whose result depends on `seed`, so that it is not computed away. -/
def spin (n : Nat) (seed : UInt64) : UInt64 := Id.run do
  let mut x := seed
  for _ in [0:n] do x := x * 6364136223846793005 + 1442695040888963407
  return x

/-- The default text engine made slow: each text that it sets costs a busy loop first. A graph
drawn with it costs about the loop once per label when the graph sets each label once
(`Graph.prepared`), and several times as much when it sets a label at each reading. -/
def slowTex : TextEngine :=
  let e := TextEngine.tex
  match e.set? with
  | some f =>
    let slow := fun (s : String) (st : TextStyle) =>
      if spin 3000000 s.length.toUInt64 == 0 then Except.error "never" else f s st
    { e with set? := some slow }
  | none => e

/-- The style of the graphs that the probe lays out: the built-in lettering, so that the bounds are
those of the reader and the layout. `pilean-tex-probe` bounds LeAnTeX's work on hostile texts. -/
def probeStyle : Style := { text := .lettering }

/-- A hostile graph of the given kind and size: `fan` (a chain with an edge from its first node
to every other, so edges span up to `n` layers), `dense` (every pair `i < j`), `loops` (`n` nodes
with ten self-loops each), `multi` (`n` parallel edges and `n` reversed ones between two nodes),
`star` (an edge from one node to each of `n` others, all in one gap between two layers),
`sparse` (`n` nodes, `2 n` pseudo-random edges). -/
def hostileGraph (kind : String) (n : Nat) : Graph := Id.run do
  let mut es : Array (Nat × Nat) := #[]
  match kind with
  | "fan" =>
    for i in [1:n] do es := es.push (i - 1, i) |>.push (0, i)
  | "dense" =>
    for i in [0:n] do
      for j in [i + 1:n] do es := es.push (i, j)
  | "loops" =>
    for i in [0:n] do
      for _ in [0:10] do es := es.push (i, i)
  | "multi" =>
    for _ in [0:n] do es := es.push (0, 1) |>.push (1, 0)
  | "star" =>
    for i in [1:n + 1] do es := es.push (0, i)
  | _ =>
    let mut s : Nat := 12345
    for _ in [0:2 * n] do
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      let a := (s >>> 33) % n
      s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
      let b := (s >>> 33) % n
      es := es.push (a, b)
  let g := Graph.ofPairs es.toList
  return if g.nodes.size < n then { g with nodes := g.nodes ++
    (Array.replicate (n - g.nodes.size) ({ label := "x" } : Graph.Node)) } else g

/-- A plot of hostile data: `line` (a line from `1e308` to `-1e308`, whose extent overflows), `x`
(the same along the horizontal axis), `domain` (a fixed vertical domain of `±1.7e308`), `area`
and `band` (an area and a band over such values). -/
def hostilePlot (kind : String) : Plot.Figure :=
  let s : Plot.Series := match kind with
    | "x" => .line "l" #[⟨-1e308, 0⟩, ⟨1e308, 1⟩]
    | "area" => .area "a" #[⟨0, 1e308⟩, ⟨1, -1e308⟩, ⟨2, 1⟩]
    | "band" => .band "b" #[0, 1, 2, 3] #[-1e308, 0, 0, 0] #[1e308, 1, 1, 1]
    | _ => .line "l" #[⟨0, 1e308⟩, ⟨1, -1e308⟩, ⟨2, 1⟩]
  let y : Plot.Axis := if kind == "domain" then { domain := some (-1.7e308, 1.7e308) } else {}
  { panels := #[{ series := #[s], y }] }

/-- Decodes the file named by the second argument as the first says (a PNG's line also gives
the number of text entries it returned) and exits with status 0 on `ok`, 1 on `error`, or with
`graph KIND N` lays out and draws a hostile graph (`hostileGraph`), prints its size and exits with
status 0; `graph KIND N SWEEPS WORK` sets two of the layout's
budgets, `graph KIND N orthogonal` routes the edges orthogonally, `graph KIND N bundled` in
bundles (`Routing.bundled`), `graph KIND N tex` sets the labels with the default text engine,
LeAnTeX, instead of the lettering, and `graph KIND N tex-slow` with that engine made slow
(`slowTex`). -/
def main (args : List String) : IO UInt32 := do
  if let "graph" :: kind :: n :: rest := args then
    let g := hostileGraph kind n.toNat!
    let o : Graph.LayeredOptions := match rest with
      | ["orthogonal"] => { routing := .orthogonal }
      | ["bundled"] => { routing := .bundled }
      | [sw, cw] => { sweeps := sw.toNat!, coordinateWork := cw.toNat! }
      | _ => {}
    -- `tex`: the default text engine, each text set once for the figure (`Graph.prepared`)
    let st := if rest == ["tex"] then g.prepared {}
      else if rest == ["tex-slow"] then g.prepared { text := slowTex } else probeStyle
    let l := Graph.layout g o st
    let svg := l.toSvg st
    IO.println s!"ok {l.nodes.size} nodes {l.edges.size} routes {l.width}x{l.height} \
      svg {svg.utf8ByteSize} bytes"
    return 0
  if let ["plot", kind] := args then
    IO.println s!"ok svg {(hostilePlot kind).toSvg.utf8ByteSize} bytes"
    return 0
  let [kind, file] := args | do
    IO.eprintln "usage: pilean-probe png|gif|apng|mov|zlib|pdf|source|dot FILE"
    return 2
  let bytes ← match ← (IO.FS.readBinFile file).toBaseIO with
    | .ok b => pure b
    | .error e =>
      IO.println s!"error the file {file} cannot be read: {e}"
      return 1
  let line := match kind with
    | "png" => match Png.decode bytes with
      | .ok d => s!"ok {d.image.width}x{d.image.height} {d.image.data.size} text {d.text.size}"
      | .error e => s!"error {e}"
    | "gif" => match Anim.readGif bytes with
      | .ok s => s!"ok {s.width}x{s.height} frames {s.frames.size}"
      | .error e => s!"error {repr e}"
    | "apng" => match Anim.readApng bytes with
      | .ok s => s!"ok {s.width}x{s.height} frames {s.frames.size}"
      | .error e => s!"error {repr e}"
    | "mov" => match Video.readMov bytes with
      | .ok s => s!"ok {s.width}x{s.height} frames {s.frames.size}"
      | .error e => s!"error {repr e}"
    | "mp4" =>
      match Video.readMp4Info bytes, Video.readMp4Frames bytes 0 (fun n _ _ _ => pure (n + 1)) with
      | .ok i, .ok (n, _) => s!"ok {i.width}x{i.height} frames {n}"
      | .error e, _ | _, .error e => s!"error {repr e}"
    | "mp4-fuzz" =>
      -- Every truncation of the file, then 2000 copies with one to four random bytes changed:
      -- each is read (a panic aborts the probe when it runs with LEAN_ABORT_ON_PANIC=1).
      Id.run do
        let mut decoded := 0
        for k in [0:bytes.size] do
          if (Video.readMp4Ycc (bytes.extract 0 k)).toOption.isSome then decoded := decoded + 1
        let mut seed : UInt32 := 2024
        for _ in [0:2000] do
          let mut m := bytes
          seed := seed * 1664525 + 1013904223
          for _ in [0:1 + (seed >>> 16).toNat % 4] do
            seed := seed * 1664525 + 1013904223
            let pos := (seed >>> 8).toNat % max 1 bytes.size
            seed := seed * 1664525 + 1013904223
            m := m.set! pos (seed >>> 16).toUInt8
          if (Video.readMp4Ycc m).toOption.isSome then decoded := decoded + 1
        return s!"ok fuzz {bytes.size + 2000} read, {decoded} decoded"
    | "pdf" => match Pdf.check bytes with
      | .ok s => s!"ok pages {s.pages} objects {s.objects} operators {s.operators} decoded \
        {s.decoded}"
      | .error e => s!"error {e}"
    | "source" => match Trust.Source.read? bytes with
      | .ok s => s!"ok {s.decl}"
      | .error e => s!"error {e}"
    | "dot" | "dot-tex" => match String.fromUTF8? bytes with
      | none => "error the file is not UTF-8"
      | some t => match Graph.Dot.parse t with
        | .ok d =>
          let g := d.toGraph
          -- the budget before any label is set
          let st0 : Style := if kind == "dot-tex" then {} else probeStyle
          match g.textBudgetProblem? d.options st0 with
          | some m => s!"error {m}"
          | none =>
          let st := if kind == "dot-tex" then g.prepared st0 else st0
          let l := g.layout d.options st
          s!"ok {l.nodes.size} nodes {l.edges.size} routes svg \
            {(l.toSvg st).utf8ByteSize} bytes"
        | .error e => s!"error {e}"
    | _ => match Png.zlibDecompress bytes (1 <<< 28) with
      | .ok o => s!"ok {o.size}"
      | .error e => s!"error {e}"
  IO.println line
  return if line.startsWith "ok" then 0 else 1
