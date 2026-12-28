module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Geo/TopSite/Diagram.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.TopSite.Local
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.Topos.Diagram
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence


/-- The site of opens as a diagram indexed by spaces. -/
abbrev topSites : Sites TopCat.{0} where
  obj X := TopSite X
  map f := TopSite.map f.hom
  map_id _ := TopSite.map_id
  map_comp _ _ := TopSite.map_comp _ _

end OAI.NumberTheory.Transcendence
