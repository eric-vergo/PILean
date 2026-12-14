/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import VersoManual
import PILeanManual.ApiMeta
import PILean.Trust.LeantexBuild

-- Written by `lake exe pilean-manual-pages`; `lake test` fails when it is stale.

open Verso.Genre Manual
open PILeanManual

set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

#doc (Manual) "PILean.Trust.LeantexBuild" =>
%%%
tag := "api-PILean.Trust.LeantexBuild"
shortTitle := "PILean.Trust.LeantexBuild"
%%%

{apiModule PILean.Trust.LeantexBuild}
