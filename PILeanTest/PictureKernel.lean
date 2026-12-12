/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILean.Picture

/-!
# The kernel evaluates a picture of hundreds of elements

`chain` is a picture of 299 elements written out, 449 with the elements of its scopes: a hundred
nodes, each placed from the one before it, the arrows between them, fifty markers with labels,
and fifty named scopes turned a quarter turn, each with a coordinate, a segment and a circle. The
theorems below are checked by the kernel of Lean (`decide +kernel`), which evaluates the plan of
the picture: that no part is floating, that there is no problem, where the last node is, and that
the marks have the ids of the picture. If a change to the picture core makes resolution something
that the kernel cannot evaluate, this module does not compile.

The kernel turns each name into its key once, and that conversion of a string takes most of the
time of each check.

## Main results

* `chain_exact`, `chain_problems`, `chain_last`, `chain_ids`.
-/

namespace PILeanTest.PictureKernel

open PILean PILean.Picture

set_option maxRecDepth 100000 in
/-- A chain of a hundred nodes with arrows, fifty markers and fifty turned scopes. -/
def chain : Picture Rat where
  elems :=
    [ node "n0" "$x_0$",
      node "n1" "$x_{1}$" |>.rightOf "n0",
      node "n2" "$x_{2}$" |>.rightOf "n1",
      node "n3" "$x_{3}$" |>.rightOf "n2",
      node "n4" "$x_{4}$" |>.rightOf "n3",
      node "n5" "$x_{5}$" |>.rightOf "n4",
      node "n6" "$x_{6}$" |>.rightOf "n5",
      node "n7" "$x_{7}$" |>.rightOf "n6",
      node "n8" "$x_{8}$" |>.rightOf "n7",
      node "n9" "$x_{9}$" |>.rightOf "n8",
      node "n10" "$x_{10}$" |>.rightOf "n9",
      node "n11" "$x_{11}$" |>.rightOf "n10",
      node "n12" "$x_{12}$" |>.rightOf "n11",
      node "n13" "$x_{13}$" |>.rightOf "n12",
      node "n14" "$x_{14}$" |>.rightOf "n13",
      node "n15" "$x_{15}$" |>.rightOf "n14",
      node "n16" "$x_{16}$" |>.rightOf "n15",
      node "n17" "$x_{17}$" |>.rightOf "n16",
      node "n18" "$x_{18}$" |>.rightOf "n17",
      node "n19" "$x_{19}$" |>.rightOf "n18",
      node "n20" "$x_{20}$" |>.rightOf "n19",
      node "n21" "$x_{21}$" |>.rightOf "n20",
      node "n22" "$x_{22}$" |>.rightOf "n21",
      node "n23" "$x_{23}$" |>.rightOf "n22",
      node "n24" "$x_{24}$" |>.rightOf "n23",
      node "n25" "$x_{25}$" |>.rightOf "n24",
      node "n26" "$x_{26}$" |>.rightOf "n25",
      node "n27" "$x_{27}$" |>.rightOf "n26",
      node "n28" "$x_{28}$" |>.rightOf "n27",
      node "n29" "$x_{29}$" |>.rightOf "n28",
      node "n30" "$x_{30}$" |>.rightOf "n29",
      node "n31" "$x_{31}$" |>.rightOf "n30",
      node "n32" "$x_{32}$" |>.rightOf "n31",
      node "n33" "$x_{33}$" |>.rightOf "n32",
      node "n34" "$x_{34}$" |>.rightOf "n33",
      node "n35" "$x_{35}$" |>.rightOf "n34",
      node "n36" "$x_{36}$" |>.rightOf "n35",
      node "n37" "$x_{37}$" |>.rightOf "n36",
      node "n38" "$x_{38}$" |>.rightOf "n37",
      node "n39" "$x_{39}$" |>.rightOf "n38",
      node "n40" "$x_{40}$" |>.rightOf "n39",
      node "n41" "$x_{41}$" |>.rightOf "n40",
      node "n42" "$x_{42}$" |>.rightOf "n41",
      node "n43" "$x_{43}$" |>.rightOf "n42",
      node "n44" "$x_{44}$" |>.rightOf "n43",
      node "n45" "$x_{45}$" |>.rightOf "n44",
      node "n46" "$x_{46}$" |>.rightOf "n45",
      node "n47" "$x_{47}$" |>.rightOf "n46",
      node "n48" "$x_{48}$" |>.rightOf "n47",
      node "n49" "$x_{49}$" |>.rightOf "n48",
      node "n50" "$x_{50}$" |>.rightOf "n49",
      node "n51" "$x_{51}$" |>.rightOf "n50",
      node "n52" "$x_{52}$" |>.rightOf "n51",
      node "n53" "$x_{53}$" |>.rightOf "n52",
      node "n54" "$x_{54}$" |>.rightOf "n53",
      node "n55" "$x_{55}$" |>.rightOf "n54",
      node "n56" "$x_{56}$" |>.rightOf "n55",
      node "n57" "$x_{57}$" |>.rightOf "n56",
      node "n58" "$x_{58}$" |>.rightOf "n57",
      node "n59" "$x_{59}$" |>.rightOf "n58",
      node "n60" "$x_{60}$" |>.rightOf "n59",
      node "n61" "$x_{61}$" |>.rightOf "n60",
      node "n62" "$x_{62}$" |>.rightOf "n61",
      node "n63" "$x_{63}$" |>.rightOf "n62",
      node "n64" "$x_{64}$" |>.rightOf "n63",
      node "n65" "$x_{65}$" |>.rightOf "n64",
      node "n66" "$x_{66}$" |>.rightOf "n65",
      node "n67" "$x_{67}$" |>.rightOf "n66",
      node "n68" "$x_{68}$" |>.rightOf "n67",
      node "n69" "$x_{69}$" |>.rightOf "n68",
      node "n70" "$x_{70}$" |>.rightOf "n69",
      node "n71" "$x_{71}$" |>.rightOf "n70",
      node "n72" "$x_{72}$" |>.rightOf "n71",
      node "n73" "$x_{73}$" |>.rightOf "n72",
      node "n74" "$x_{74}$" |>.rightOf "n73",
      node "n75" "$x_{75}$" |>.rightOf "n74",
      node "n76" "$x_{76}$" |>.rightOf "n75",
      node "n77" "$x_{77}$" |>.rightOf "n76",
      node "n78" "$x_{78}$" |>.rightOf "n77",
      node "n79" "$x_{79}$" |>.rightOf "n78",
      node "n80" "$x_{80}$" |>.rightOf "n79",
      node "n81" "$x_{81}$" |>.rightOf "n80",
      node "n82" "$x_{82}$" |>.rightOf "n81",
      node "n83" "$x_{83}$" |>.rightOf "n82",
      node "n84" "$x_{84}$" |>.rightOf "n83",
      node "n85" "$x_{85}$" |>.rightOf "n84",
      node "n86" "$x_{86}$" |>.rightOf "n85",
      node "n87" "$x_{87}$" |>.rightOf "n86",
      node "n88" "$x_{88}$" |>.rightOf "n87",
      node "n89" "$x_{89}$" |>.rightOf "n88",
      node "n90" "$x_{90}$" |>.rightOf "n89",
      node "n91" "$x_{91}$" |>.rightOf "n90",
      node "n92" "$x_{92}$" |>.rightOf "n91",
      node "n93" "$x_{93}$" |>.rightOf "n92",
      node "n94" "$x_{94}$" |>.rightOf "n93",
      node "n95" "$x_{95}$" |>.rightOf "n94",
      node "n96" "$x_{96}$" |>.rightOf "n95",
      node "n97" "$x_{97}$" |>.rightOf "n96",
      node "n98" "$x_{98}$" |>.rightOf "n97",
      node "n99" "$x_{99}$" |>.rightOf "n98",
      arrow "n0" "n1" |>.label "$f$",
      arrow "n1" "n2" |>.label "$f$",
      arrow "n2" "n3" |>.label "$f$",
      arrow "n3" "n4" |>.label "$f$",
      arrow "n4" "n5" |>.label "$f$",
      arrow "n5" "n6" |>.label "$f$",
      arrow "n6" "n7" |>.label "$f$",
      arrow "n7" "n8" |>.label "$f$",
      arrow "n8" "n9" |>.label "$f$",
      arrow "n9" "n10" |>.label "$f$",
      arrow "n10" "n11" |>.label "$f$",
      arrow "n11" "n12" |>.label "$f$",
      arrow "n12" "n13" |>.label "$f$",
      arrow "n13" "n14" |>.label "$f$",
      arrow "n14" "n15" |>.label "$f$",
      arrow "n15" "n16" |>.label "$f$",
      arrow "n16" "n17" |>.label "$f$",
      arrow "n17" "n18" |>.label "$f$",
      arrow "n18" "n19" |>.label "$f$",
      arrow "n19" "n20" |>.label "$f$",
      arrow "n20" "n21" |>.label "$f$",
      arrow "n21" "n22" |>.label "$f$",
      arrow "n22" "n23" |>.label "$f$",
      arrow "n23" "n24" |>.label "$f$",
      arrow "n24" "n25" |>.label "$f$",
      arrow "n25" "n26" |>.label "$f$",
      arrow "n26" "n27" |>.label "$f$",
      arrow "n27" "n28" |>.label "$f$",
      arrow "n28" "n29" |>.label "$f$",
      arrow "n29" "n30" |>.label "$f$",
      arrow "n30" "n31" |>.label "$f$",
      arrow "n31" "n32" |>.label "$f$",
      arrow "n32" "n33" |>.label "$f$",
      arrow "n33" "n34" |>.label "$f$",
      arrow "n34" "n35" |>.label "$f$",
      arrow "n35" "n36" |>.label "$f$",
      arrow "n36" "n37" |>.label "$f$",
      arrow "n37" "n38" |>.label "$f$",
      arrow "n38" "n39" |>.label "$f$",
      arrow "n39" "n40" |>.label "$f$",
      arrow "n40" "n41" |>.label "$f$",
      arrow "n41" "n42" |>.label "$f$",
      arrow "n42" "n43" |>.label "$f$",
      arrow "n43" "n44" |>.label "$f$",
      arrow "n44" "n45" |>.label "$f$",
      arrow "n45" "n46" |>.label "$f$",
      arrow "n46" "n47" |>.label "$f$",
      arrow "n47" "n48" |>.label "$f$",
      arrow "n48" "n49" |>.label "$f$",
      arrow "n49" "n50" |>.label "$f$",
      arrow "n50" "n51" |>.label "$f$",
      arrow "n51" "n52" |>.label "$f$",
      arrow "n52" "n53" |>.label "$f$",
      arrow "n53" "n54" |>.label "$f$",
      arrow "n54" "n55" |>.label "$f$",
      arrow "n55" "n56" |>.label "$f$",
      arrow "n56" "n57" |>.label "$f$",
      arrow "n57" "n58" |>.label "$f$",
      arrow "n58" "n59" |>.label "$f$",
      arrow "n59" "n60" |>.label "$f$",
      arrow "n60" "n61" |>.label "$f$",
      arrow "n61" "n62" |>.label "$f$",
      arrow "n62" "n63" |>.label "$f$",
      arrow "n63" "n64" |>.label "$f$",
      arrow "n64" "n65" |>.label "$f$",
      arrow "n65" "n66" |>.label "$f$",
      arrow "n66" "n67" |>.label "$f$",
      arrow "n67" "n68" |>.label "$f$",
      arrow "n68" "n69" |>.label "$f$",
      arrow "n69" "n70" |>.label "$f$",
      arrow "n70" "n71" |>.label "$f$",
      arrow "n71" "n72" |>.label "$f$",
      arrow "n72" "n73" |>.label "$f$",
      arrow "n73" "n74" |>.label "$f$",
      arrow "n74" "n75" |>.label "$f$",
      arrow "n75" "n76" |>.label "$f$",
      arrow "n76" "n77" |>.label "$f$",
      arrow "n77" "n78" |>.label "$f$",
      arrow "n78" "n79" |>.label "$f$",
      arrow "n79" "n80" |>.label "$f$",
      arrow "n80" "n81" |>.label "$f$",
      arrow "n81" "n82" |>.label "$f$",
      arrow "n82" "n83" |>.label "$f$",
      arrow "n83" "n84" |>.label "$f$",
      arrow "n84" "n85" |>.label "$f$",
      arrow "n85" "n86" |>.label "$f$",
      arrow "n86" "n87" |>.label "$f$",
      arrow "n87" "n88" |>.label "$f$",
      arrow "n88" "n89" |>.label "$f$",
      arrow "n89" "n90" |>.label "$f$",
      arrow "n90" "n91" |>.label "$f$",
      arrow "n91" "n92" |>.label "$f$",
      arrow "n92" "n93" |>.label "$f$",
      arrow "n93" "n94" |>.label "$f$",
      arrow "n94" "n95" |>.label "$f$",
      arrow "n95" "n96" |>.label "$f$",
      arrow "n96" "n97" |>.label "$f$",
      arrow "n97" "n98" |>.label "$f$",
      arrow "n98" "n99" |>.label "$f$",
      dot at(0, 3) |>.label "$p$" .above,
      dot at(1, 3) |>.label "$p$" .above,
      dot at(2, 3) |>.label "$p$" .above,
      dot at(3, 3) |>.label "$p$" .above,
      dot at(4, 3) |>.label "$p$" .above,
      dot at(5, 3) |>.label "$p$" .above,
      dot at(6, 3) |>.label "$p$" .above,
      dot at(7, 3) |>.label "$p$" .above,
      dot at(8, 3) |>.label "$p$" .above,
      dot at(9, 3) |>.label "$p$" .above,
      dot at(10, 3) |>.label "$p$" .above,
      dot at(11, 3) |>.label "$p$" .above,
      dot at(12, 3) |>.label "$p$" .above,
      dot at(13, 3) |>.label "$p$" .above,
      dot at(14, 3) |>.label "$p$" .above,
      dot at(15, 3) |>.label "$p$" .above,
      dot at(16, 3) |>.label "$p$" .above,
      dot at(17, 3) |>.label "$p$" .above,
      dot at(18, 3) |>.label "$p$" .above,
      dot at(19, 3) |>.label "$p$" .above,
      dot at(20, 3) |>.label "$p$" .above,
      dot at(21, 3) |>.label "$p$" .above,
      dot at(22, 3) |>.label "$p$" .above,
      dot at(23, 3) |>.label "$p$" .above,
      dot at(24, 3) |>.label "$p$" .above,
      dot at(25, 3) |>.label "$p$" .above,
      dot at(26, 3) |>.label "$p$" .above,
      dot at(27, 3) |>.label "$p$" .above,
      dot at(28, 3) |>.label "$p$" .above,
      dot at(29, 3) |>.label "$p$" .above,
      dot at(30, 3) |>.label "$p$" .above,
      dot at(31, 3) |>.label "$p$" .above,
      dot at(32, 3) |>.label "$p$" .above,
      dot at(33, 3) |>.label "$p$" .above,
      dot at(34, 3) |>.label "$p$" .above,
      dot at(35, 3) |>.label "$p$" .above,
      dot at(36, 3) |>.label "$p$" .above,
      dot at(37, 3) |>.label "$p$" .above,
      dot at(38, 3) |>.label "$p$" .above,
      dot at(39, 3) |>.label "$p$" .above,
      dot at(40, 3) |>.label "$p$" .above,
      dot at(41, 3) |>.label "$p$" .above,
      dot at(42, 3) |>.label "$p$" .above,
      dot at(43, 3) |>.label "$p$" .above,
      dot at(44, 3) |>.label "$p$" .above,
      dot at(45, 3) |>.label "$p$" .above,
      dot at(46, 3) |>.label "$p$" .above,
      dot at(47, 3) |>.label "$p$" .above,
      dot at(48, 3) |>.label "$p$" .above,
      dot at(49, 3) |>.label "$p$" .above,
      scope [coord "c" at(1, 2), segment at(0, 1) "c" |>.named "s", circle at(0, 1) "c"]
        |>.rotate (1 / 4) |>.named "g0",
      scope [coord "c" at(2, 2), segment at(1, 1) "c" |>.named "s", circle at(1, 1) "c"]
        |>.rotate (1 / 4) |>.named "g1",
      scope [coord "c" at(3, 2), segment at(2, 1) "c" |>.named "s", circle at(2, 1) "c"]
        |>.rotate (1 / 4) |>.named "g2",
      scope [coord "c" at(4, 2), segment at(3, 1) "c" |>.named "s", circle at(3, 1) "c"]
        |>.rotate (1 / 4) |>.named "g3",
      scope [coord "c" at(5, 2), segment at(4, 1) "c" |>.named "s", circle at(4, 1) "c"]
        |>.rotate (1 / 4) |>.named "g4",
      scope [coord "c" at(6, 2), segment at(5, 1) "c" |>.named "s", circle at(5, 1) "c"]
        |>.rotate (1 / 4) |>.named "g5",
      scope [coord "c" at(7, 2), segment at(6, 1) "c" |>.named "s", circle at(6, 1) "c"]
        |>.rotate (1 / 4) |>.named "g6",
      scope [coord "c" at(8, 2), segment at(7, 1) "c" |>.named "s", circle at(7, 1) "c"]
        |>.rotate (1 / 4) |>.named "g7",
      scope [coord "c" at(9, 2), segment at(8, 1) "c" |>.named "s", circle at(8, 1) "c"]
        |>.rotate (1 / 4) |>.named "g8",
      scope [coord "c" at(10, 2), segment at(9, 1) "c" |>.named "s", circle at(9, 1) "c"]
        |>.rotate (1 / 4) |>.named "g9",
      scope [coord "c" at(11, 2), segment at(10, 1) "c" |>.named "s", circle at(10, 1) "c"]
        |>.rotate (1 / 4) |>.named "g10",
      scope [coord "c" at(12, 2), segment at(11, 1) "c" |>.named "s", circle at(11, 1) "c"]
        |>.rotate (1 / 4) |>.named "g11",
      scope [coord "c" at(13, 2), segment at(12, 1) "c" |>.named "s", circle at(12, 1) "c"]
        |>.rotate (1 / 4) |>.named "g12",
      scope [coord "c" at(14, 2), segment at(13, 1) "c" |>.named "s", circle at(13, 1) "c"]
        |>.rotate (1 / 4) |>.named "g13",
      scope [coord "c" at(15, 2), segment at(14, 1) "c" |>.named "s", circle at(14, 1) "c"]
        |>.rotate (1 / 4) |>.named "g14",
      scope [coord "c" at(16, 2), segment at(15, 1) "c" |>.named "s", circle at(15, 1) "c"]
        |>.rotate (1 / 4) |>.named "g15",
      scope [coord "c" at(17, 2), segment at(16, 1) "c" |>.named "s", circle at(16, 1) "c"]
        |>.rotate (1 / 4) |>.named "g16",
      scope [coord "c" at(18, 2), segment at(17, 1) "c" |>.named "s", circle at(17, 1) "c"]
        |>.rotate (1 / 4) |>.named "g17",
      scope [coord "c" at(19, 2), segment at(18, 1) "c" |>.named "s", circle at(18, 1) "c"]
        |>.rotate (1 / 4) |>.named "g18",
      scope [coord "c" at(20, 2), segment at(19, 1) "c" |>.named "s", circle at(19, 1) "c"]
        |>.rotate (1 / 4) |>.named "g19",
      scope [coord "c" at(21, 2), segment at(20, 1) "c" |>.named "s", circle at(20, 1) "c"]
        |>.rotate (1 / 4) |>.named "g20",
      scope [coord "c" at(22, 2), segment at(21, 1) "c" |>.named "s", circle at(21, 1) "c"]
        |>.rotate (1 / 4) |>.named "g21",
      scope [coord "c" at(23, 2), segment at(22, 1) "c" |>.named "s", circle at(22, 1) "c"]
        |>.rotate (1 / 4) |>.named "g22",
      scope [coord "c" at(24, 2), segment at(23, 1) "c" |>.named "s", circle at(23, 1) "c"]
        |>.rotate (1 / 4) |>.named "g23",
      scope [coord "c" at(25, 2), segment at(24, 1) "c" |>.named "s", circle at(24, 1) "c"]
        |>.rotate (1 / 4) |>.named "g24",
      scope [coord "c" at(26, 2), segment at(25, 1) "c" |>.named "s", circle at(25, 1) "c"]
        |>.rotate (1 / 4) |>.named "g25",
      scope [coord "c" at(27, 2), segment at(26, 1) "c" |>.named "s", circle at(26, 1) "c"]
        |>.rotate (1 / 4) |>.named "g26",
      scope [coord "c" at(28, 2), segment at(27, 1) "c" |>.named "s", circle at(27, 1) "c"]
        |>.rotate (1 / 4) |>.named "g27",
      scope [coord "c" at(29, 2), segment at(28, 1) "c" |>.named "s", circle at(28, 1) "c"]
        |>.rotate (1 / 4) |>.named "g28",
      scope [coord "c" at(30, 2), segment at(29, 1) "c" |>.named "s", circle at(29, 1) "c"]
        |>.rotate (1 / 4) |>.named "g29",
      scope [coord "c" at(31, 2), segment at(30, 1) "c" |>.named "s", circle at(30, 1) "c"]
        |>.rotate (1 / 4) |>.named "g30",
      scope [coord "c" at(32, 2), segment at(31, 1) "c" |>.named "s", circle at(31, 1) "c"]
        |>.rotate (1 / 4) |>.named "g31",
      scope [coord "c" at(33, 2), segment at(32, 1) "c" |>.named "s", circle at(32, 1) "c"]
        |>.rotate (1 / 4) |>.named "g32",
      scope [coord "c" at(34, 2), segment at(33, 1) "c" |>.named "s", circle at(33, 1) "c"]
        |>.rotate (1 / 4) |>.named "g33",
      scope [coord "c" at(35, 2), segment at(34, 1) "c" |>.named "s", circle at(34, 1) "c"]
        |>.rotate (1 / 4) |>.named "g34",
      scope [coord "c" at(36, 2), segment at(35, 1) "c" |>.named "s", circle at(35, 1) "c"]
        |>.rotate (1 / 4) |>.named "g35",
      scope [coord "c" at(37, 2), segment at(36, 1) "c" |>.named "s", circle at(36, 1) "c"]
        |>.rotate (1 / 4) |>.named "g36",
      scope [coord "c" at(38, 2), segment at(37, 1) "c" |>.named "s", circle at(37, 1) "c"]
        |>.rotate (1 / 4) |>.named "g37",
      scope [coord "c" at(39, 2), segment at(38, 1) "c" |>.named "s", circle at(38, 1) "c"]
        |>.rotate (1 / 4) |>.named "g38",
      scope [coord "c" at(40, 2), segment at(39, 1) "c" |>.named "s", circle at(39, 1) "c"]
        |>.rotate (1 / 4) |>.named "g39",
      scope [coord "c" at(41, 2), segment at(40, 1) "c" |>.named "s", circle at(40, 1) "c"]
        |>.rotate (1 / 4) |>.named "g40",
      scope [coord "c" at(42, 2), segment at(41, 1) "c" |>.named "s", circle at(41, 1) "c"]
        |>.rotate (1 / 4) |>.named "g41",
      scope [coord "c" at(43, 2), segment at(42, 1) "c" |>.named "s", circle at(42, 1) "c"]
        |>.rotate (1 / 4) |>.named "g42",
      scope [coord "c" at(44, 2), segment at(43, 1) "c" |>.named "s", circle at(43, 1) "c"]
        |>.rotate (1 / 4) |>.named "g43",
      scope [coord "c" at(45, 2), segment at(44, 1) "c" |>.named "s", circle at(44, 1) "c"]
        |>.rotate (1 / 4) |>.named "g44",
      scope [coord "c" at(46, 2), segment at(45, 1) "c" |>.named "s", circle at(45, 1) "c"]
        |>.rotate (1 / 4) |>.named "g45",
      scope [coord "c" at(47, 2), segment at(46, 1) "c" |>.named "s", circle at(46, 1) "c"]
        |>.rotate (1 / 4) |>.named "g46",
      scope [coord "c" at(48, 2), segment at(47, 1) "c" |>.named "s", circle at(47, 1) "c"]
        |>.rotate (1 / 4) |>.named "g47",
      scope [coord "c" at(49, 2), segment at(48, 1) "c" |>.named "s", circle at(48, 1) "c"]
        |>.rotate (1 / 4) |>.named "g48",
      scope [coord "c" at(50, 2), segment at(49, 1) "c" |>.named "s", circle at(49, 1) "c"]
        |>.rotate (1 / 4) |>.named "g49" ]

/-- No part of the chain is floating. -/
theorem chain_exact : chain.inexact = [] := by decide +kernel

/-- The chain has no problem. -/
theorem chain_problems : chain.problems = [] := by decide +kernel

/-- The last node of the chain is 99 units to the right of the first. -/
theorem chain_last : chain.plan.center? "n99" = some (.exact ⟨(99, 0), 0⟩) := by decide +kernel

/-- The marks of the chain have the ids of the picture. -/
theorem chain_ids : chain.plan.marks.map (·.id) = chain.ids := by decide +kernel

end PILeanTest.PictureKernel
