/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILean
import PILean.Trust.Attr
import PILean.Trust.Audit
import PILeanTest.ProvedExamples
import PILeanVersoManual
import PILeanManual.Meta

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open PILeanVerso.Manual
open PILeanManual

#doc (Manual) "What a Picture Proves" =>
%%%
tag := "proofs"
%%%

```lean -show
namespace PILeanManual.ProofsGuide
open PILean PILean.Plot PILeanTest.ProvedExamples
```

A PILean picture can have a theorem. The theorem is about the Lean object that the picture was
drawn from, not about the pixels of the picture. This chapter tells what is proved, what is only
tested, and what you must still trust. It follows `docs/PROOFS.md`.

When the manual is built, it prints from the library each theorem of the core and of the gallery
that it shows. Thus a changed statement changes the page, and a renamed theorem breaks the build.
The theorems of the optional Mathlib package are paraphrased
({ref "proofs-real"}[Plots Against the Real Numbers]).

# The Idea
%%%
tag := "proofs-idea"
%%%

Each picture is the value of a Lean declaration. This table gives the exact specification of the
four kinds of picture that this chapter shows. Other kinds also have theorems: plane figures of
exact points, the diagrams of combinatorics, algebra and number theory, the
{ref "constructions"}[constructions of plane geometry], and the pictures of computational geometry
and topology. Their chapters of the guide name the theorems.

:::table +header
*
  * Picture
  * The Lean object
  * What the theorem says
*
  * Function plot
  * an exact function on the rational numbers, `f : Rat → Rat`, a rational interval `[lo, hi]`
    and a number of steps `n`
  * The plotted series has exactly the `n + 1` points `(x, f x)` with `x` on the grid
    `lo + k (hi - lo) / n`, `k = 0, …, n`, in order, and no other points. Each coordinate is
    converted to a floating-point number.
*
  * Data plot
  * a list of integer (or exact rational) points
  * The plotted series has exactly the points of the list, in order, with no point added or
    removed. Each coordinate is converted to a floating-point number.
*
  * Graph
  * a list of nodes and a relation on them (or an edge list)
  * The nodes are exactly the list, and the edges are exactly the related pairs, each one time.
    The layout has one route for each edge, with the two ends of that edge, and the picture draws
    those routes. Nothing is said about where a node is placed or how a route runs.
*
  * Animation
  * a drawing as a function of time, a frame rate
  * Frame `i` is the drawing function applied to the exact rational time `i / fps`, converted to
    a floating-point number. Nothing is said about the drawing function itself or about the
    number of frames.
:::

*Floating point.* Each statement in this table is about exact numbers and lists. PILean calculates
the picture from them in floating-point arithmetic. This calculation includes the conversion of each
exact number ({name}`PILean.Exact.toFloat`), the axis scales, the positions on the page, and the
rasterizer. That part is tested, not proved. Thus no theorem here is about a pixel.

*Samples, not graphs.* For a function plot, the theorem says that the curve is drawn through
exactly these sample points, converted to floating point. It does not say that the curve is the
graph of `f`. Between two consecutive samples, the picture is a straight segment. Nothing in the
core library is proved about the distance from that segment to `f`. The optional package
`pilean-mathlib` proves such a bound over the real numbers for the exact samples, under stated
hypotheses on the function ({ref "proofs-real"}[Plots Against the Real Numbers]). It applies the
bound to certified plots of six functions ({ref "number-theory-certified"}[Certified Plots of
Real Functions]).

*Which functions.* The theorem is about functions with exact rational values. Consider a plot of
`sin`, `exp` or a square root made with {name}`PILean.Plot.Series.function`. An adaptive sampler
samples it in floating point, and it has no theorem.

The rational numbers are the {name}`Rat` of Lean: a fraction in lowest terms. Thus equality of
rationals is `=`. Many of the theorems are short. The series constructors are defined to hold the
converted samples, so {name}`PILean.Plot.Series.ofExact_points` is true by unfolding the
definition. They are stated as theorems for two reasons. You can read the specification of a
picture without reading the code. And a change to the code that breaks the specification is
found.

# Pictures with Their Theorems
%%%
tag := "proofs-gallery"
%%%

The module {sourceFile}`PILeanTest/ProvedExamples.lean` of the repository has four pictures with a
theorem, one for each row of the table. The manual draws each picture from that
declaration. The `links` option of the `figure` directive accepts the theorem only under the rule
of `figure_links` ({ref "proofs-link"}[Linking a Theorem to a Picture]). Below each picture is the
theorem as the library states it.

## A Function Plot
%%%
tag := "proofs-function"
%%%

:::figure PILeanTest.ProvedExamples.provedFunction (alt := "Two curves on [-3/2, 3/2]. The cubic x cubed minus x rises from -15/8 through a hump and a dip to 15/8. The dashed parabola x squared minus 1 goes from 5/4 down to -1 at 0 and back up.") (links := PILeanTest.ProvedExamples.provedFunction_spec)
:::

{docstring PILeanTest.ProvedExamples.provedFunction_spec}

The `example` next to the theorem in the source shows that the statement is not empty. The first
three points of the grid are `-3/2`, `-11/8` and `-5/4`. The values at `-3/2` are `-15/8` and
`5/4`. The build checks such facts. Here they are evaluated:

```lean (name := functionFacts)
#eval (Exact.grid lo hi steps).take 3
#eval (cubic lo, parabola lo)
#eval Exact.gridStep lo hi steps
```

```leanResult functionFacts
```

## A Data Plot
%%%
tag := "proofs-data"
%%%

:::figure PILeanTest.ProvedExamples.provedData (alt := "A zigzag line with markers through 25 points (k, k squared mod 17 minus 8) for k from 0 to 24, between -8 and 8.") (links := PILeanTest.ProvedExamples.provedData_spec)
:::

{docstring PILeanTest.ProvedExamples.provedData_spec}

## A Graph
%%%
tag := "proofs-graph"
%%%

:::figure PILeanTest.ProvedExamples.provedGraph (alt := "The numbers 1 to 12 as nodes in layers, 1 at the top. An arrow goes from a to b whenever a is less than b and divides it: 23 arrows in all.") (links := PILeanTest.ProvedExamples.provedGraph_spec)
:::

{docstring PILeanTest.ProvedExamples.provedGraph_spec}

## An Animation
%%%
tag := "proofs-animation"
%%%

:::figure PILeanTest.ProvedExamples.provedClock (alt := "A dot that goes once round a circle in one second, in ten frames.") (links := PILeanTest.ProvedExamples.provedClock_spec) (width := "200px")
:::

{docstring PILeanTest.ProvedExamples.provedClock_spec}

# Linking a Theorem to a Picture
%%%
tag := "proofs-link"
%%%

Two commands link a theorem to a registered figure. PILean examines each linked theorem and
gives it a class ({name}`PILean.Trust.linkClass`). The author does not choose the class. A theorem
gets a class only when these conditions are true:

* `thm` is a theorem.
* It depends on no `sorry`, and on no axiom other than `propext`, `Classical.choice` and
  `Quot.sound`.
* Its statement names the figure itself.
* The picture of the figure is drawn from its value by a trusted library
  ({name}`PILean.Trust.pictureProblem?`, {ref "proofs-trust"}[The Trust Boundary]).

PILean then gives the first class that applies:

1. *linked*: the statement is an unconditional equation of the figure
   ({ref "proofs-unconditional"}[The Unconditional Equation]). A page shows "Linked theorem, an
   unconditional equation of the figure". For a picture, the kernel must also show that the
   picture has no floating part ({name}`PILean.Picture.inexact`). If it does not, the figure gets
   the standing *linked-floating*, and a page shows "Linked theorem with floating parts: an
   unconditional equation of the figure, and the renderer places some parts in floating point". A
   picture that uses a feature that can hide a mark ({name}`PILean.Picture.hidden`: a clip, a low
   opacity, an ink near the color of the page, a filled mark over another mark, a scope that
   makes marks very small, a text command that moves ink, and the other routes) cannot have this
   class.
2. *conditional*: the statement has a hypothesis in front of it, or a variable whose type PILean
   cannot show to have an element. PILean reduces the head of the statement first. The same is
   true when each part of the statement that names the figure is outside the forms that PILean
   reads as free of hypotheses ({name}`PILean.Trust.conditionProblem?`). A page shows "Theorem
   under hypotheses, linked by the author".
3. *partial*: all other theorems. Nothing is in front of the statement, and one part names the
   figure in a form that PILean reads as free of hypotheses. But the statement is not an
   unconditional equation of the figure. A page shows "Partial statement about the figure, linked
   by the author".

The hypotheses of a conditional theorem can be false. Then the theorem says nothing about the
figure. PILean does not examine what a partial statement says about the figure. A partial
statement can be trivially true. The pages show the two weaker classes in a different style.

The parts of a statement are its conjuncts and the fields of a structure of propositions. A part
is free of hypotheses only if it has these forms ({name}`PILean.Trust.plainProblem?`):

* `True`, `False`, and equations, order relations and membership whose terms have no proposition in
  them
* `decide q = true`, with `q` of these forms
* "and", "or", and "there is" or "for all" over a type with an element
* "not" in front of an equation, a relation, or "or" between them
* an inductive proposition whose constructors have only data and parts of these forms.

All other forms make the part not free of hypotheses: an implication, `↔`, "not" in front of "and"
or "there is", and a proposition inside a type or a term. Thus `True ∧ ∀ n : Nat, n < 0 → fig =
lie`, `¬ (False ∧ fig = lie)` and `Nonempty (PLift (False → fig = lie))` are conditional, and
`fig ≠ lie` and `fig.title ∈ ["q", "r"]` are partial. This rule errs toward the weaker class: some
statements outside these forms have no hypothesis in fact, and they are conditional too.

`figure_links fig thm` is an error, so the module does not build, unless the class is linked. Its
message gives the class that the other command gives. Both commands accept the clause
`trusting A, B` after the theorem ({ref "proofs-trust"}[The Trust Boundary]). `figure_links_weak fig thm` is an error
only when the theorem gets no class. `figure_links_under_hypotheses` is another name for
`figure_links_weak`.

A figure takes the first class of this order that one of its theorems has: linked, partial,
conditional. Its page shows the theorems of that class only.

`@[figure]` refuses a declaration whose picture is not drawn from the value that the kernel
checked ({name}`PILean.Trust.figureCodeProblem?`). This is so when the declaration is unsafe,
partial or opaque, or has `@[implemented_by]` or `@[extern]`. It is also so when its value uses
such a constant of its own Lake package. `@[figure]` also refuses a `noncomputable` declaration.
PILean accepts the constructor index `ctorIdx` that Lean makes for a type, which derived `BEq`,
`DecidableEq` and `Ord` use ({name}`PILean.Trust.isLeanCtorIdx`). It refuses a `partial def` that
a derive handler makes, and it tells you to write that instance by structural recursion.

`figure_proves` is another name for `figure_links`.

The rule that the statement names the figure, exactly
({name}`PILean.Trust.statementNamesFigure`, with {name}`PILean.Trust.ruleStatement`):

1. The rule takes the statement of `thm` as Lean elaborates it. It reduces the statement, at all
   positions in the term and until nothing is left to reduce, by three steps and no others:
   * A `let` or `have` is replaced by its body, with the value put for the variable.
   * `letFun v f` becomes `f v`.
   * An application of a `fun` to arguments is beta-reduced.
2. The constant `fig` must occur in the result.

These are the results of the rule:

* A field of the figure is a projection applied to the figure. Thus a statement about
  `fig.panels`, `fig.edges`, `fig.nodes` or `fig.frameSeq` names the figure. The usual form starts
  with an equation that says what the figure holds, and then continues about its parts.
* No definition is unfolded. A statement about a definition that the figure is built from (a
  series, a data list, a relation) does not name the figure. Thus it is refused. The same is true
  for a statement about a term that is equal to the figure. The reason is that the figure can
  change while such a statement stays true.
* A name that occurs only in the value of a `let` that the statement does not use does not count.
  The same is true for a name that occurs only as the argument of a `fun` that discards it. The
  reduction removes such names.
* The reduction stops at definitions. Thus a name that a definition discards still counts. These
  forms are accepted, although the figure has no part in what they say:
  * a `match` on the figure
  * a projection of a pair built around it (`(fig, P).2`)
  * a definition that ignores an argument
  * an `if` whose condition decides the branch.
* The rule is about names. It does not examine what the statement says. A statement that names
  the figure and says nothing important about it passes this rule. Examples are `fig = fig`, the
  figure in a hypothesis that is never used, and a property that is true of all figures.
  `figure_links` refuses these examples by the next rule. `figure_links_weak` links them, as
  partial or as conditional. The reader of the theorem must decide what it says.

A link points from a picture to a statement that you must read. It is not a certificate that the
picture is correct.

## The Unconditional Equation
%%%
tag := "proofs-unconditional"
%%%

`figure_links` also examines the statement after the reduction above
({name}`PILean.Trust.unconditionalProblem?`). Six conditions must be true.

1. No hypothesis is in front of the statement ({name}`PILean.Trust.leadingBinderProblem?`). The
   binders in front of the statement are its universal quantifiers and hypotheses. The rule
   unfolds a reducible definition at the head first. It examines the binders from the left, each
   in the context of the binders before it only.
   * A binder whose type is a proposition is a hypothesis. The rule refuses it. For example, it
     refuses `(h : 2 + 2 = 5) → …` and `∀ n : Nat, n < 0 → …`.
   * An instance argument whose class mentions a variable before it is a hypothesis about that
     variable. The rule refuses it. For example, `[Inhabited α]` assumes that `α` has an element.
   * Any other binder is a variable. Its type must have an element, for all values of the
     variables before it ({name}`PILean.Trust.noElementReason?`). The rule asks the instance
     synthesis of Lean for an instance of `Nonempty T`. An instance of `Inhabited T` also gives
     one. The rule refuses a variable of type `Empty`. It also refuses a variable of a type
     without such an instance, even when the type has elements.
2. The rule checks the instance two times. First, no constant that the instance uses, directly
   or through other constants, is unsafe or depends on `sorry` or on another axiom
   ({name}`PILean.Trust.elementProblem?`). Second, the kernel must accept the instance as a safe
   definition ({name}`PILean.Trust.kernelAccepts`). The kernel never checks an unsafe definition,
   so an unsafe instance of `Nonempty Empty` does not count.
3. A conjunct of the statement is an equation of the figure: `fig = t` or `t = fig`. For a figure
   that is a function, it can be `∀ x₁ … xₙ, fig x₁ … xₙ = t`. The value `t` must not contain a
   variable of the statement.
4. The value `t` is not built from the figure ({name}`PILean.Trust.valueReaches?`). The rule
   follows each constant of `t` through the definitions that use the module of the figure. The
   figure must not be among them. Thus the rule refuses `fig = fig`. It also refuses
   `fig = alias` when `alias` is defined as `fig`, and a structure of the fields of `fig`.
5. The picture is drawn from the value that the kernel checked, by a trusted library
   ({ref "proofs-trust"}[The Trust Boundary]). PILean walks all the code outside the trusted
   libraries that the value uses. The instance of `ToOutputs` must come from a trusted library
   ({name}`PILean.Trust.rendererProblem?`). PILean does not check what another instance draws.
   Thus no command links a theorem to such a figure.
6. The statement writes out the value ({name}`PILean.Trust.figurePinProblem?`). For each
   definition outside the trusted libraries that `t` uses, the statement also gives its value.
   Thus `f39b = f39a` is not linked when `f39b` is defined as the figure `f39a`. With `f39a = …`
   in the statement too, it is linked. A private definition needs a value too. The definitions
   that Lean makes from a declaration need none ({name}`PILean.Trust.needsPin`). PILean finds
   them by their values, not by flags that code can set. It makes `casesOn`, `noConfusion`,
   `brecOn` and the others again from the type and compares them. A projection must be
   `fun ps self => self.i`. A matcher must have constructor patterns that do not overlap. Any
   other definition needs a value in the statement. `figure_pins% fig` writes these values for
   you, and the tactic `figure_pins` proves them:
   `theorem t : fig = … ∧ figure_pins% fig := ⟨rfl, by figure_pins⟩`.

When these conditions are true, the theorem gives `fig = t` without a condition. All the
variables can have a value at the same time, because each type has an element. And `t` depends
on neither the variables nor the figure.

The rule examines only the binders in front of the statement. A hypothesis inside a conjunct, as
in `fig = t ∧ (∀ n, P n → Q n)`, is a part of what the statement says. It is not a condition on
`fig = t`. The command `#assert_figures_pinned` examines the same pins, with the same trusted
libraries, for all the figures of the modules that a package names (below).

## The Trust Boundary
%%%
tag := "proofs-trust"
%%%

A label stands beside a picture. Thus PILean must know that the picture comes from the value. It
trusts the code of these libraries without checking it ({name}`PILean.Trust.trustedModules`):

* Lean's own libraries: `Init`, `Std`, `Lean` and `Lake`, from the toolchain.
* PILean's library: the modules of the root `PILean` in PILean's own Lake package. Its tests and
  examples are not part of it.
* For a site, the Verso adapter that draws the pages.
* The libraries that a link names: `figure_links fig thm trusting Mathlib` also trusts the root
  `Mathlib`, for this link only.

PILean checks all other code. It walks the code for the picture check, and it asks the linked
equation to give the value of each definition. Your own package is never trusted. PILean decides
the package of a module from its `.olean` file, not from its name. It also finds the `.olean` file
of each module on the search path, as Lean finds it ({name}`PILean.Trust.moduleLibDir?`). A module
of Lean's own libraries must be the toolchain's file, and a module of PILean's library must be in
the folder of the check's own module. A folder must hold the files of one package only, and it must
be inside the folder that `lake-manifest.json` gives for that package
({name}`PILean.Trust.originProblem?`). For a package that Lake clones, this is the folder with the
name of the package, without the guillemets that the manifest writes around a name such as
`«my-package»`, and the folder below it when the manifest gives one
({name}`PILean.Trust.clonedPackageDir`). Thus a package that names a module `PILean.Evil` gets no
trust, and neither does a hand-made `.olean` file with the name of a toolchain module. This ties
trust to the files of this build. It does not tell what a downloaded or prebuilt `.olean` file
holds.

A named root must come from one Lake package and one folder. That package must not hold the figure
or the module of the command ({name}`PILean.Trust.namedTrustProblem?`). The records and the page of
the figure name each trusted root with its package. Directly under the label, the page says "The
author chose to trust these libraries: Mathlib (package mathlib)." When `lake-manifest.json` gives
the source of the package, the page shows it too, as the build recorded it. PILean does not check
that source. PILean cannot tell if a package that calls its modules `Mathlib` is the real Mathlib.
You must read the names.

The author of a figure controls its build. Code in the build can forge a label, for example a macro
that replaces `figures%`, and so can a changed copy of PILean. Thus a label on a page is what the
build claims. The page puts "Claimed by the build:" in front of it
({name}`PILean.Trust.claimLead`). Each text of what PILean checked ends with these sentences: "The
build that made this file claims this label. Someone who controls that build can make a false
label. To establish it, get PILean yourself and run its audit on this project. The audit checks the
theorem and its proof. For a PILean.Picture, ..." ({name}`PILean.Trust.claimLimitText`). For a
{name}`PILean.Picture` with a linked or linked-floating label, the audit checks the hiding rules.
It rebuilds the picture from the kernel term. It checks ink placement and visibility in both
themes at native and quadruple resolution. These samples do not prove readability.
The page also shows the checker that the build names, as "PILean
checker of the build: C" ({name}`PILean.Trust.checkerId`). This tells what the build says;
it is not a check.

A page or a window can break a label into lines at each space. The labels that claim no check are
written so that no line of a broken label starts with words that read as a claim, such as
"checked" or "linked theorem" ({name}`PILean.Trust.labelTailClaims`). A program that shows a label
must show all of it.

## Establish a Label Yourself
%%%
tag := "proofs-establish"
%%%

A label is established only by the audit that you run from a PILean and a Lean that you got
yourself ({name}`PILean.Trust.auditMain`):

1. Get PILean at a revision that you choose, and build its program: `lake build pilean-audit`.
   PILean has no tagged releases. Use the newest commit of the branch `main` of
   https://github.com/eric-vergo/PILean whose audit can read the records of the project, and
   write down that commit with the result. Do not take
   the revision from the project: then the author selects your audit, and the author can select an
   old audit with known faults. The first line of the output gives the layout of the records that
   the audit reads ("it reads figure records of layout N"). When a module of the project has
   records of a different layout, the audit refuses to run and gives the module and the layouts.
   An audit whose first line gives no layout is older than layout 2. Such an audit has known
   faults: it can print `ok` for a figure whose theorem the kernel did not check. An audit by such
   a PILean establishes nothing.
   `pilean-audit --identity` prints the identity of its sources and of its Lean. Lake builds the
   program again when one of its source files changes. The program stops when the source files in
   its checkout do not have its identity.
2. Get the project at its commit and build it in a sandbox or a container that cannot read your
   private files. The build runs the author's code as you. Without such a sandbox, that code can
   read your files. It can also give one of your files a second name (a hard link) in a build
   folder. The audit stops when it finds such a file. The audit needs the project's `.olean` files,
   and those of each package that it requires except PILean. The sandbox does not make the
   `.olean` files safe: the author's code writes them, so it can write a crafted file. Do not keep
   the project in `~/Documents`, `~/Desktop`, `~/Downloads` or another private folder. The audit
   does not read these folders. Move or clone the project to a different folder. Build in a new
   clone, or delete the build folders first (`.lake/build` of the project and of each package). A
   build folder keeps the `.olean` files of earlier builds, also the files that a different version
   of Lean wrote. The audit stops when it finds such a file, and it names the file. A run names
   only the first such file. Thus, for an old tree, delete all the build folders, or use a new
   clone. Then build the project again, and run the audit again.
3. Run the audit from your PILean, not from the project: `~/PILean/.lake/build/bin/pilean-audit
   --project PROJECT --manifest PROJECT/figures/manifest.json > audit.txt`. `--project` reads the
   build folder of the project and of each package in `PROJECT/.lake/packages`. For a package in a
   folder below its repository, it finds the folder in the project's `lake-manifest.json`, which
   it reads as data. It ignores a regular file in `PROJECT/.lake/packages`, such as `.DS_Store`.
   Add `--lib DIR` for the
   `.olean` folder of a package that the project names by a path: `--project` does not look
   outside the project's folder. Add `--module M` for each module that has figures when two
   folders have a module with the same name, for example two programs that each have a module
   `Main`. The audit refuses a run that imports such a module. Do not run `lake exe pilean-audit`
   in the project: that builds the project's copy of PILean, and the audit then says that it
   establishes nothing. Read the output with line wrapping off, for example with `less -S
   audit.txt`, or with a script that reads it line by line. A terminal wraps a long line, and the
   part after the wrap is not a line. Read the exit code in the last line (`exit=`). A pipe into a
   pager does not show the exit code of the program. To stop a run, push Ctrl-C. The audit then
   stops its second process, prints one refusal that names the signal, and gives the exit code 2.
4. Start the program that you built directly, from a clean shell. Do not start it through Lake,
   elan, a script or a command of the project. Such a wrapper runs the author's code before the
   audit starts. It can load code into the first process of the audit, for example with the
   variable `DYLD_INSERT_LIBRARIES`. The system loads that code before the audit starts, so no
   check of the audit can stop it. The audit reads all of the environment that it was started
   with. It stops when a variable whose name starts with `DYLD_` is set, or a variable of Lean, of
   Lake or of elan, and it names the variable. This finds a careless wrapper. It does not find a
   hostile one, because the loaded code runs before the check.
5. Read the output. Each line starts with a word from a fixed set, such as `ok:`, `difference:` or
   `refused:`. Each name and each other text from the project is in double quotes. In the quotes,
   the audit writes each character that can start a line, end a line, or hide text as an escape,
   for example `\n`. The audit's code writes only these lines, also when an error of the system
   stops it. It writes nothing to the standard error. Only the Lean runtime and the system can
   write there, with fixed words: for example on a stack overflow, when there is not sufficient
   memory, or on a panic of the runtime. The lines `reads:` tell which folders and files the
   second process can read. A line `not used:` names a build folder that holds only the modules of
   PILean's library: the project's copy of PILean. The audit uses its own PILean. The line
   `confined:` tells how the audit reads the files. A line `ok: "DECL" standing` names a figure
   whose standing the audit established. It shows each theorem's statement as the audit prints
   it, its axioms, and what the audit does not check. The lines `statement:` and `axioms:` give
   the full name of the theorem. For a private theorem, that name starts with `_private.`, the
   module and `0`. The line `figure:` gives the name without this prefix, as the records do. A
   line `not classified:` names a figure that the audit cannot classify, for example a figure with
   two linked theorems that have the same name in the records. A line `not listed:` names a figure
   that the
   manifest does not list. A line `not audited:` names the modules that the audit did not import,
   because you named other modules with `--module`. The last line, `summary:`, counts the lines of
   each kind and gives the exit code. If the exit code is 2, if the summary says `self-check=yes`,
   or if a line `nothing established:` is there, the run establishes nothing. The exit code is 0
   when nothing differs, 1 when something differs or the audit found no figure, and 2 when the
   audit refuses to run. The audit refuses to run when it cannot read a file in a folder that you
   give, when a folder has a symbolic link, a FIFO, a socket, a device or a file with more than one
   name, and when a folder has modules of PILean's library and of another library.
6. For each page, find the line `ok:` of its figure. The word after the name of the figure must be
   the label on the page. The theorems that the page names must be the theorems on the line
   `figure:` of the figure. If not, or if no line `ok:` names the figure, the audit does not
   establish the label on the page. The labels are not in an order of strength: a partial theorem
   can say little, and a conditional theorem can say much. Only the same word counts. The line
   `ok: "X" illustration` tells that the audit found no theorem that is linked to `X`. To compare
   names: a name that has only printable ASCII characters, such as `Fig.circle_spec`, is the same
   in the quotes. The audit writes each other character as `\u{H}`, with `H` its code point in
   lowercase hexadecimal. For example, it writes `Fig.«a b»` as `"Fig.\u{ab}a b\u{bb}"`. Each page
   also shows the name of its figure as the audit writes it, under Provenance.
7. Know what the kernel checks. The Lean kernel checks each proof and the axioms that it uses.
   PILean's own rules check the rest: that a statement has no hypothesis, that the type of each
   variable in front of it has an element, that the value is not built from the figure, and that
   the statement has the form that its label needs. The kernel does not check these rules.
8. Compare the statement that the audit prints with the statement on the page. The audit does not
   yet check the pictures, the pages, or the statements that the pages show.

The audit reads the `.olean` files in a second process. Lean does not check the structure of an
`.olean` file, so a crafted file can crash this process or take control of it. On macOS, the
system sandbox prevents this process from writing files, connecting to a network and starting
processes. It can read only Lean's library folder, the audit's PILean folder, the `.olean` folders
of the build, and the manifest and the files that it lists. The first process prints each of these
on a line `reads:` before it starts the second process. The `.olean` folders are each folder that
you give with `--lib`, and the build folders of each project that you give with `--project`. A
build folder that a symbolic link moves outside the project is not read, unless you give it with
`--lib`. A manifest that is a symbolic link is not read. Before the first process gives a folder
to the second process, it examines each entry of the folder. It stops on a symbolic link, a FIFO,
a socket, a device, or a file with more than one name. The audit does not read a folder that is
too broad or private, such as `/`, a folder of the system, a home folder, a folder of another user,
or `~/.ssh`, `~/Library`, `~/Documents`, `~/Desktop` and `~/Downloads`. Before it reads a file of
the project, the second process tries each of the operations above. It continues only when the
sandbox prevents all of them. A crafted file that takes control of the process can still make it
print a false result, also a false `ok`. It cannot print the lines that only the first process
prints, such as `reads:`. The first process reads all of the output of the second process before
it prints a line of it. It prints the lines only when each line follows the grammar and is not
longer than 4 MiB, and the last line is a summary that counts them. Otherwise it prints one
refusal and no line of the second process. The second process does not continue without the first
process. When a signal tells the first process to stop (Ctrl-C, `SIGTERM`, `SIGHUP`, `SIGQUIT`),
the first process stops the second process and its process group, and prints a refusal. When the
first process stops in a different way, for example on `SIGKILL`, the second process finds that its
standard input is closed, and it stops immediately. The second process also stops 5 seconds after
the bound `--wall`. These limits stay: the second process starts this check after its probes, and a
crafted file that takes control of the second process can stop the check. That process stays in the
sandbox ({name}`PILean.Trust.confinedWatch`, {name}`PILean.Trust.watchSignals`). A process that no
crafted file controls cannot print a
false line, because each text of the project is in a quoted field of a line
({name}`PILean.Trust.AuditLine`, {name}`PILean.Trust.Untrusted`, {name}`PILean.Trust.childVerdict`).
On other systems the audit refuses to run, unless you add `--unconfined`. Then the audit has no
sandbox, and it says so on each run ({name}`PILean.Trust.confinementProfile`,
{name}`PILean.Trust.confinementProbes`).

The audit reads Lean's libraries only from the Lean that built it, and PILean's library only from
its own build. It runs none of the project's code: no initializer, no extension, no macro, no
delaborator, and none of the compiled code that the project's `.olean` files hold, which a command
of the project can replace. To draw a picture it has the kernel reduce the picture's value and
rebuilds the picture from the kernel's term ({name}`PILean.Trust.Decode.rebuild`); the build checks
that its own compiled code gives that picture ({name}`PILean.Trust.compiledPictureProblem?`). It
classifies each figure again. The classification gives the
declarations of the theorems by their full names ({name}`PILean.Trust.figureStandingDecls`). The
audit sends these declarations, and everything that the standing rests on, to the kernel again,
also the lemmas of other packages, and collects the axioms again. It prints the statements of
these declarations. Thus the declaration that got the label, the declaration that the kernel
checked and the declaration whose statement you read are the same declaration. A record gives a
theorem by a name without the prefix of a private name. Thus two different theorems can have the
same name in a record. PILean refuses a figure that has links to two such theorems: the table of
figures fails, and the audit does not classify the figure
({name}`PILean.Trust.sameRecordedName?`). Lean also writes some different names with the same
characters. PILean refuses two figures whose names are written with the same characters: the table
of figures fails, and the audit refuses to run ({name}`PILean.Trust.figuresAlike?`). The audit
prints a line `established:` only together with a line `statement:` for each theorem. A library that
the author chose to trust is taken as given
only when you add `--trust
Mathlib=mathlib`. The audit does not give you this flag filled in. The package name comes from the
author's files, and the package can be the author's own code. Make sure where its files come from
before you trust it. The audit also shows each axiom that a theorem gets through a trusted library.

The instance that draws the figure must be the same where the link is made and where the table of
figures is made (`figures%`, `site_figures%`). A scoped, local or other instance at the table makes
the table fail ({name}`PILean.Trust.figureStandingDecls`).

## Examples

This is the command on the function plot of the gallery. A true statement about a series that the
plot uses does not name the plot, and it is refused:

```lean +error (name := refusedLink)
figure_links provedFunction cubicSeries_size
```

```leanResult refusedLink
```

A statement that names the plot only as the argument of a `fun` that discards it is also refused:

```lean +error (name := refusedBeta)
figure_links provedFunction cubicSeries_size_beta
```

```leanResult refusedBeta
```

The empty statement `provedFunction = provedFunction` names the plot. But it does not give the
value of the plot, so `figure_links` refuses it:

```lean +error (name := selfLink)
theorem provedFunction_self : provedFunction = provedFunction := rfl

figure_links provedFunction provedFunction_self
```

```leanResult selfLink
```

A statement under a false hypothesis can give the plot any value. `figure_links` refuses it:

```lean +error (name := falseLink)
theorem provedFunction_false (h : 1 = 2) :
    provedFunction.title = "Another title" :=
  absurd h (by decide)

figure_links provedFunction provedFunction_false
```

```leanResult falseLink
```

`figure_links_weak` links both statements. PILean gives the first the class partial and the
second the class conditional. You must still read the statement:

```lean (name := conditionalLink)
figure_links_weak provedFunction provedFunction_self
figure_links_weak provedFunction provedFunction_false
#eval "linked: the first as partial, the second as conditional"
```

```leanResult conditionalLink
```

The theorems of the gallery and of the examples say more than the rule asks, and a check makes
sure of it. Each theorem starts with the figure written out, `fig = …`. Then comes each definition
of the modules of the gallery that it uses (`c = …`, or `∀ x, c x = …` for a function). Then come
the definitions that those use, until only the definitions of the libraries are left.

The command `#assert_figures_pinned A B …` ({name}`PILean.Trust.figurePinProblem?`) fails unless
each theorem that `figure_links` linked to a figure of the modules `A`, `B`, … has this form. It
also refuses a hypothesis in front of the statement, as `figure_links` does. It does not examine
the links of `figure_links_weak`. The core's tests, the Mathlib package, the LeAnTeX
package's tests, the tests of the two Verso examples and this manual run it.

A proved statement of this form gives the whole value of the figure. That is its title,
description, size, axes, legend and colors by role. It is also each frame of an animation or an
explorer, and each label. A
change to the definitions of the gallery that changes one of them breaks the theorem.

The code of the libraries stays outside all theorems:

* how the builders draw
* the color values of the styles of the library
* the lettering and the typesetting
* the drawing in floating point, down to the pixels.

The goldens test this code. `docs/PROOFS.md` ("What a gallery theorem pins")
has the fields of each kind of figure.

# What Is Proved
%%%
tag := "proofs-proved"
%%%

Each theorem of the library depends on no axiom other than the three standard axioms of Lean
(`propext`, `Classical.choice`, `Quot.sound`). {ref "proofs-trusted"}[What Is Trusted] lists what
you must then still trust: the kernel, the compiler and the runtime of Lean.

The test build of the repository checks this for each declaration of the library and of the test
modules that the test driver imports ({sourceFile}`PILeanTest/Axioms.lean`). It examines all kinds
of declarations: theorems, definitions, opaque constants, and inductive types with their
constructors and recursors. It uses no list of names, and it reports each `axiom` that they
declare, used or not. It also checks that no file of the library, and no test module that the
test driver imports, is missing from that check.

The build of the manual runs the same command over the modules of the library that it imports.
These are `PILean` (which imports all other modules of the core) and `PILean.Trust.Attr`. The
command prints nothing when it passes, and it fails the build if not. The line after it is only a
label, printed after the command passed:

```lean (name := axiomsCheck)
#assert_standard_axioms PILean
#eval "every declaration of the modules PILean.* uses \
  at most the three standard axioms"
```

```leanResult axiomsCheck
```

These are the theorems, as the library states them:

## Function Plots
%%%
tag := "proofs-proved-function"
%%%

{docstring PILean.Exact.grid_length}

{docstring PILean.Exact.gridPoint_eq}

{docstring PILean.Exact.mem_samples}

{docstring PILean.Exact.samples_fst}

{docstring PILean.Plot.Series.ofExact_points}

{docstring PILean.Plot.Series.ofExact_size}

{docstring PILean.Plot.Series.ofExact_draw}

These are not proved: all facts about the curve between two samples, and all facts about a
function that is not rational-valued.

## Data Plots
%%%
tag := "proofs-proved-data"
%%%

{docstring PILean.Plot.Series.ofIntPoints_points}

{docstring PILean.Plot.Series.ofIntPairs_recover}

{docstring PILean.Plot.Series.ofSamples_draw}

{docstring PILean.Plot.runs_sublist}

## Graphs
%%%
tag := "proofs-proved-graph"
%%%

{docstring PILean.Graph.mem_relationPairs}

{docstring PILean.Graph.relationPairs_nodup}

{docstring PILean.Graph.ofRelation_layout_edges}

{docstring PILean.Graph.layout_edge_endpoints}

{docstring PILean.Graph.Layout.draw_edges}

{docstring PILean.Graph.assignLayers_lt}

`assignLayers_lt` is true by construction. The layering ends with a repair pass
({name}`PILean.Graph.fixLayers`) that moves a node down until its incoming edges point down. The
theorem is about that pass. Nothing is proved about the layers that network simplex and balancing
make before it. A test checks, on random graphs, the fixtures and the import graphs, that the
repair changes nothing there.

These are not proved: the routes of the edges, and the sifting and the seeded starts of the
crossing reduction. Also the packing of components, mirrored layouts and the SVG for web pages. The coordinates
are floating point.

## Animations
%%%
tag := "proofs-proved-anim"
%%%

{docstring PILean.Animation.exactTime_eq}

{docstring PILean.Animation.time_eq_exactTime}

{docstring PILean.Animation.frameSeq_getElem}

{docstring PILean.Animation.frameTrees_getElem}

# Where Floating Point Begins
%%%
tag := "proofs-float"
%%%

The exact numbers are changed into `Float` in one place, {name}`PILean.Exact.toFloat`. It converts
the numerator and the denominator of the fraction in lowest terms, and then divides. All that the
theorems say about the *data* is before that point. After it:

* The series holds exactly the converted samples, in order
  ({name}`PILean.Plot.Series.ofExact_points`, {name}`PILean.Plot.Series.ofIntPoints_points`).
* The drawing code maps each point to the page with {name}`PILean.Plot.PanelLayout.pos`. It breaks
  the line where a point has no position. Such a point has a value that is not a number, or a
  value that is not positive on a logarithmic axis.
* Consider the case when all points have a position. Then
  {name}`PILean.Plot.Series.ofExact_draw` and {name}`PILean.Plot.Series.ofSamples_draw` say that
  the picture is one polyline through the page positions of exactly those points in order.
* When some points have no position, {name}`PILean.Plot.runs_sublist` and
  {name}`PILean.Plot.runs_length` say that the runs that stay add nothing and keep the order. They
  also say that each run has two points or more. These theorems do not state that a run is a part
  of consecutive points, or which points are left out. This follows from the definition, and it
  is tested.

These parts are floating point, and they are tested, not proved:

* the value of `Exact.toFloat`, that is, how near it is to the rational number
* the position of a point: the axis scale, and clamping to the page
* all steps after it.

When the numerator and the denominator each have 53 significant bits or fewer, the two
conversions are exact. Then IEEE 754 division gives the floating-point number nearest to the
rational. That is an argument about the arithmetic of the machine, not a theorem of this library.

```lean (name := toFloatEx)
#eval Exact.toFloat (1 / 3)
#eval Exact.toFloat (2 / 6) == Exact.toFloat (1 / 3)
#eval Exact.toFloat (-3 / 2)
```

```leanResult toFloatEx
```

# What Is Tested, Not Proved
%%%
tag := "proofs-tested"
%%%

* The rasterizer (coverage, compositing, color conversion), the PNG, APNG and GIF encoders and
  decoders, and the SVG writer. They are tested against published values, other software and the
  golden files of the gallery.
* The quality of a graph layout (layers, crossings, coordinates, curves), also against the
  recorded measures of Graphviz. Also the sifting, the packing of components, mirrored layouts and
  the SVG for web pages. Only the set of drawn edges and the downward direction of the layers (by
  the repair pass) are proved.
* The floating-point conversion and the page mapping. The tests check values of the conversion
  and the positions of the points of the gallery.
* The adaptive sampler of `Series.function`.
* `Animation.frameCount`, which rounds the duration times the frame rate as floating-point
  numbers.
* The hypotheses of the drawing theorems on the pictures of the gallery (each converted point has
  a page position). `lake test` checks them at run time.

# What Is Trusted
%%%
tag := "proofs-trusted"
%%%

* *Lean itself*: the kernel that checks the proofs, and the compiler and the runtime that execute
  the code. A theorem is about the Lean definition. That the compiled program calculates it is the
  responsibility of Lean. Also the standard library, and the three standard axioms.
* *The build*: that the bytes in a file are the bytes that the build made from the declaration
  that they name. {ref "trust-build"}[Builds, Fingerprints and Checks] tells how you can check
  this. The theorem of a gallery picture that has one is in the module of the picture, so the
  build of that module checks it. `pilean-build --check` finds a file that was edited after the
  build. `pilean-verify` also finds it, unless the manifest was also edited.
* *The viewer* that shows the file. A browser, an image program or a printer draws the SVG or the
  PNG in its own way.
* *The reader of the theorem*: that the statement says what you mean. The statements are short
  and use plain definitions on purpose. The `example` next to each one shows that they are not
  empty.

# How to Read a Picture's Guarantee
%%%
tag := "proofs-read"
%%%

1. Find its source record with `lake exe pilean-info FILE`. In a manual built with
   `pilean-verso-manual`, the caption of a figure also shows the declaration, its file and its
   line. The record is a claim by the writer of the file. `pilean-build --check` checks that the
   file is what the declaration renders now ({ref "trust-check"}[What the Answers Establish]).
2. Read the theorem next to the declaration. It names the exact function, list, relation or time.
   `figure_links picture theorem` links the two. It fails the build unless the theorem is proved
   from the standard axioms and its statement names the picture itself. It also fails unless the
   statement is an unconditional equation `picture = t` that writes out `t`. That check cannot
   tell what the rest of the statement says. `figure_links_weak` links other theorems with a
   weaker label. A partial statement has no hypothesis, but PILean did not examine what it says. A
   theorem under hypotheses can have false hypotheses, and then it says nothing about the picture.
   Thus you must still read the statement.
3. Run `lake build` on that module. The build checks the theorem.
4. For the part after floating point starts, the tests and `docs/TRUST.md` tell what is compared.

# Plots Against the Real Numbers
%%%
tag := "proofs-real"
%%%

The core has no real numbers, so it cannot say that a curve is near `sin`. The optional package
`pilean-mathlib` (the folder {sourceFile}`with-mathlib`, which uses Mathlib) adds a specification
over ℝ, and theorems that connect the exact samples to it. This manual does not build that
package, because it uses Mathlib. When the manual is built, the names below are checked against
the source of the package. The statements are paraphrased from its documentation, not printed
from Lean.

* *The specification.*
  {inSource "with-mathlib/PILeanMathlib/Polyline.lean"}`PILean.polyline` is the union of the
  segments that join consecutive points of a list.
  {inSource "with-mathlib/PILeanMathlib/ExactPlot.lean"}`PILean.Exact.plot` is the polyline through
  the exact samples of a function. `PILean.IsVerticallyWithin S f s δ` says three things. Each point
  of `S` has its abscissa in `s`. Above each abscissa of `s`, there is a point of `S`. Each point
  `(x, y)` of `S` has `|y - f x| ≤ δ`.
* *Why vertical distance.* You read a plot above an abscissa. A vertical distance of `δ` or less
  gives a Hausdorff distance of `δ` or less for the maximum metric
  ({inSource "with-mathlib/PILeanMathlib/Polyline.lean"}`IsVerticallyWithin.hausdorffDist_le`). The
  converse is false where the graph is steep.
* *The general theorem*, {inSource "with-mathlib/PILeanMathlib/ExactPlot.lean"}`PILean.Exact.isVerticallyWithin_plot`.
  Let `g : ℚ → ℚ` be plotted with `n ≥ 1` steps on `[lo, hi]`, `lo < hi`. Let `f : ℝ → ℝ` be
  continuous on `[lo, hi]` and twice differentiable on `(lo, hi)`, with `|f''| ≤ M` there. Let
  `|g x - f x| ≤ ε` at each grid point `x`. Then the polyline through the exact samples of `g` is
  vertically within `ε + M h² / 8` of the graph of `f` over `[lo, hi]`. Here `h = (hi - lo) / n`.
  The proof uses {inSource "with-mathlib/PILeanMathlib/Interpolation.lean"}`PILean.abs_chord_sub_le`.
  That is the classical bound `M (v - u)² / 8` for the error of linear interpolation, proved there
  by Rolle's theorem.
* *The example*, {inSource "with-mathlib/PILeanMathlib/Examples/Sine.lean"}`sineFigure_spec`. The
  figure plots the Taylor polynomial of the sine of degree 15, which has rational coefficients.
  It uses the grid of 96 steps from −3 to 3. The theorem says that the polyline through its 97
  exact samples is vertically within `1/2000` of the graph of the real sine over `[−3, 3]`.

This does not prove anything after the exact samples. Three parts use the same tested,
unproved code as all other pictures. These are the conversion of each sample to a floating-point
number, the position on the page, and the rasterizer. The theorem gives a limit for the distance
from the *exact* polyline to the sine. That the pixels show that polyline is tested.
