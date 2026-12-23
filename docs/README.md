# Documents

To learn PILean, read the [manual](https://eric-vergo.github.io/PILean/). These notes are for readers
who want the reasons, the exact claims or the details of the code.

| Document | What it answers |
|---|---|
| [`DESIGN.md`](DESIGN.md) | How the library is built: the modules, what is exact and what is floating point, and the details of each part. |
| [`PROOFS.md`](PROOFS.md) | What a theorem about a picture says, for each kind of picture, and what is only tested or trusted. |
| [`TRUST.md`](TRUST.md) | How a file records its source, how a build and an audit check it, and what the answers establish. |
| [`TIKZ-RANGE.md`](TIKZ-RANGE.md) | Which capabilities of TikZ, pgfplots, tikz-cd, tkz-euclide and Manim PILean has, row by row. The manual's page of the range is generated from it. |

The design notes of single parts are in [`design/`](design/):

| Note | Subject |
|---|---|
| [`picture-core.md`](design/picture-core.md) | the type `Picture K`: names, coordinates, paths, styles, and what a theorem can state |
| [`shared-canvas.md`](design/shared-canvas.md) | plots, diagrams, graphs and drawings as panels of one picture |
| [`scenes.md`](design/scenes.md) | animations as values, and their files |
| [`text.md`](design/text.md) | text in figures: LeAnTeX, measured boxes and errors |
| [`compositor-study.md`](design/compositor-study.md) | a study of a compositor written only in Lean; no picture uses it |

To work on the code, start with [`CONTRIBUTING.md`](../CONTRIBUTING.md).
