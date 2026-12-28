# Documents

To learn PILean, read the [manual](https://eric-vergo.github.io/PILean/). These notes are for readers
who want the reasons or the details of the code.

| Document | What it answers |
|---|---|
| [`DESIGN.md`](DESIGN.md) | How the library is built: the modules, what is exact and what is floating point, and the details of each part. |
| [`TRUST.md`](TRUST.md) | How a file records its source, how a build is checked, and how an author attaches a theorem to a figure. |
| [`TIKZ-RANGE.md`](TIKZ-RANGE.md) | Which capabilities of TikZ, pgfplots, tikz-cd, tkz-euclide and Manim PILean has, row by row, and the names that give them. The manual's page of the range is generated from it. |

The design notes of single parts are in [`design/`](design/):

| Note | Subject |
|---|---|
| [`picture-core.md`](design/picture-core.md) | the type `Picture K`: names, coordinates, paths, styles, and which parts are exact |
| [`shared-canvas.md`](design/shared-canvas.md) | plots, diagrams, graphs and drawings as panels of one picture |
| [`scenes.md`](design/scenes.md) | animations as values, and their files |
| [`text.md`](design/text.md) | text in figures: LeAnTeX, measured boxes and errors |
| [`compositor-study.md`](design/compositor-study.md) | a study of a compositor written only in Lean; no picture uses it |

To work on the code, start with [`CONTRIBUTING.md`](../CONTRIBUTING.md).
