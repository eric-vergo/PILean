/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Vergo (Two-Circle Solutions), Claude (Anthropic)
-/
import PILeanVersoManual

/-!
# `site_figures%` refuses two figures whose names are written alike

The declarations `«?a».b` and `«?a.b»` are different, but Lean writes both names as `?a.b`
(`PILean.Trust.figuresAlike?`). A record and a page name a figure by that text, so the site's table
of figures refuses them, as `figures%` does. No other module imports this one.
-/

/-- A figure whose name is the component `?a` and then `b`. -/
@[figure illustration] def «?a».b : PILean.Diagram.Diagram := { marks := [], title := "a" }

/-- A figure whose name is the one component `?a.b`, written like the first. -/
@[figure illustration] def «?a.b» : PILean.Diagram.Diagram := { marks := [], title := "b" }

/--
error: the figures of the modules PILeanVersoManualChecks.SiteAlike and PILeanVersoManualChecks.SiteAlike are different declarations whose names are written alike, ?a.b. PILean refuses a table of figures with them: a record and a page name a figure by that text
-/
#guard_msgs in
example : PILeanVerso.SiteFigures := site_figures%
