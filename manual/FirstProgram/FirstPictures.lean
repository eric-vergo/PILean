/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean

open PILean PILean.Picture

/-- The vertices of the triangle. -/
def A : QPoint := (0, 0)
def B : QPoint := (6, 0)
def C : QPoint := (4, 5)

/-- The circumcenter of the triangle. -/
def O : QPoint := Geo.circumcenter A B C

/-- The foot of the altitude from `C`. -/
def F : QPoint := Geo.foot C A B

/-- The triangle with its circumcircle and an altitude. -/
def triangle : Picture Rat where
  title := "A triangle, its circumcircle and an altitude"
  elems :=
    [ circle O A |>.faint,
      polygon [A, B, C],
      segment C F |>.dashed,
      rightAngle C F B,
      dot A |>.label "$A$" .belowLeft,
      dot B |>.label "$B$" .belowRight,
      dot C |>.label "$C$" .above,
      dot F |>.label "$F$" .below,
      dot O |>.label "$O$" .right |>.faint ]

open PILean.Plot in
/-- The sine and the cosine on [-3.14, 3.14]. -/
def trig : Figure where
  title := "Trigonometric functions"
  panels := #[{
    x := { label := "x" }, y := { label := "y" },
    series := #[.function "sin x" Float.sin (-3.14) 3.14,
      .function "cos x" Float.cos (-3.14) 3.14] }]

/-- Four copies of a right triangle in the corners of a square of side 7. -/
def p : List QPoint := [(0, 0), (4, 0), (0, 3)]
def q : List QPoint := [(4, 0), (7, 0), (7, 4)]
def r : List QPoint := [(7, 4), (7, 7), (3, 7)]
def s : List QPoint := [(0, 3), (3, 7), (0, 7)]

open PILean.Scene in
/-- Four copies of a right triangle in a square leave the area `c²`.
After three moves they leave `a² + b²`. -/
def pythagoras : Scene Rat where
  title := "The theorem of Pythagoras by rearrangement"
  frame := { center := (7 / 2, 7 / 2), height := 15 / 2, aspect := 1 }
  width := 360
  stage :=
    [ rect at(0, 0) at(7, 7),
      polygonOf p |>.tint |>.named "p",
      polygonOf q |>.tint |>.named "q",
      polygonOf r |>.tint,
      polygonOf s |>.tint |>.named "s",
      formula "c" "c^2" |>.pos at(7 / 2, 7 / 2) |>.textSize 24,
      formula "a" "a^2" |>.pos at(3 / 2, 11 / 2) |>.textSize 24,
      formula "b" "b^2" |>.pos at(5, 2) |>.textSize 24 ]
  play :=
    [ wait 1, fadeOut "c",
      slide "p" (3, 4), slide "s" (0, -3), slide "q" (-4, 0),
      together [fadeIn "a", fadeIn "b"], wait 2 ]
  loop := some (.crossfade 1)

/-- Writes the files of the three examples into the current folder; exit
status 1 if the plot cannot be drawn as PNG. -/
def main : IO UInt32 := do
  IO.FS.writeFile "triangle.svg" (← IO.ofExcept triangle.toSvg)
  IO.FS.writeFile "trig.svg" trig.toSvg
  IO.FS.writeFile "trig-dark.svg" { trig with style := Style.dark }.toSvg
  let film ← IO.ofExcept pythagoras.web
  IO.FS.writeFile "pythagoras.svg" film.svg
  let some png := trig.toPng
    | IO.eprintln "the plot could not be drawn as PNG"; return 1
  IO.FS.writeBinFile "trig.png" png
  return 0
