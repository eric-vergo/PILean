/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Anim.Smil

/-!
# An animated tree at a time

`snapshot n t` is the tree `n` as a browser shows it at the time `t`: each attribute with an
animation has the value of the animation at `t`, and the animation elements are left out. It is
for tests that compare a written document with what was intended, without a browser.

`Smil.valueAt` gives the numbers of an animated value, and refuses what a browser refuses.
`textAt` puts them back into the text of the value (path data, the numbers of a transformation),
and gives a discrete value as it is written, whether or not it has numbers. An animation that
`valueAt` refuses, an animation element inside no element, and two animations of one attribute are
errors of the snapshot: the file does not show what it says.

An `animateTransform` replaces the attribute `transform` of its element, as an animation without
`additive` does.

## Main definitions

* `Smil.textAt`: the value of an animation element at a time, as the text of the attribute.
* `Smil.snapshot`: the tree at a time.
-/

namespace PILean.Anim.Smil

open Svg

/-- The text `v` with its numbers replaced, in order, by `xs`. -/
def putNumbers (v : String) (xs : Array Float) (decimals : Nat := 6) : String := Id.run do
  let mut out := ""
  let mut i := 0
  let mut last := false
  for (isNum, s) in valuePieces v do
    if isNum then
      -- two numbers with nothing between them stay apart
      if last then out := out ++ " "
      out := out ++ fmtNum (xs.getD i 0) decimals
      i := i + 1
    else out := out ++ s
    last := isNum
  return out

/-- The value of the animation element `n` at the time `t` in seconds, as the text of the attribute
that it animates (for an `animateTransform`, with the name of its type). The result is `none` for
an animation that SMIL makes an error, and after the end of one that does not stay there
(`valueAt`). -/
def textAt (n : Node) (t : Float) : Option String := do
  let .element tag attrs _ := n | none
  let xs ← valueAt n t
  let vs := entries ((attr? attrs "values").getD "")
  let v0 ← vs[0]?
  -- the values must agree in all but their numbers, or the animation is discrete
  let discrete := attr? attrs "calcMode" == some "discrete"
  let text ← if discrete then
      -- the value whose key time is the last at or before the time
      let dur ← clock? ((attr? attrs "dur").getD "")
      let u ← fractionAt attrs dur t
      let kts := (entries ((attr? attrs "keyTimes").getD "")).filterMap decimal?
      vs[((List.range vs.size).filter fun i => kts.getD i 2 ≤ u).getLast?.getD 0]?
    else if vs.all (· == v0) || interpolable vs then some (putNumbers v0 xs) else none
  if tag == "animateTransform" then
    let kind ← attr? attrs "type"
    return kind ++ "(" ++ text ++ ")"
  else return text

/-- The tree at the time `t` in seconds, at most `fuel` elements deep: each animated attribute has
its value at `t`, and the animation elements are left out. The error says which animation a browser
would refuse, or has ended without staying at its last value. -/
def snapshot : Nat → Node → Float → Except String Node
  | 0, _, _ => throw "the tree is too deep"
  | _, .text s, _ => return .text s
  | fuel + 1, .element name attrs children, t => do
    let mut attrs := attrs
    let mut kids : Array Node := #[]
    let mut done : Array String := #[]
    for c in children do
      match c with
      | .element tag as _ =>
        if isAnimation tag then
          let some target := attr? as "attributeName"
            | throw s!"an animation without attributeName inside <{name}>"
          if done.contains target then throw s!"two animations of {target} inside <{name}>"
          done := done.push target
          let some v := textAt c t
            | throw s!"an animation of {target} that has ended or that a browser refuses"
          attrs := (attrs.filter (·.1 != target)).push (target, v)
        else kids := kids.push (← snapshot fuel c t)
      | .text s => kids := kids.push (.text s)
    return .element name attrs kids

end PILean.Anim.Smil
