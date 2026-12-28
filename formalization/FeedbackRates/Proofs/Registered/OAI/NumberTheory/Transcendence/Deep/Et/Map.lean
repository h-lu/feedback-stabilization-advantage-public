module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Deep/Et/Map.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.Topos.Diagram
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.Topos.OverMap
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Deep.Et.Site

/-!
# Induced morphism of small étale sites

We write `EtSite.map f` for the geometric morphism
`etSites.map f`, induced by a scheme morphism `f`.
See `OverMap` for API.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.Transcendence

variable {X Y Z : Scheme.{0}}

abbrev etSites : Sites Scheme.{0} where
  obj := EtSite
  map := OverSite.map _ _
  map_id _ := OverSite.map_id ..
  map_comp := OverSite.map_comp _ _

namespace EtSite

abbrev map (f : X ⟶ Y) : Geom (EtSite X) (EtSite Y) := OverSite.map _ _ f

@[simp]
lemma map_id : map (𝟙 X) = Geom.id (EtSite X) :=
  etSites.map_id X

lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    map (f ≫ g) = (map g).comp (map f) :=
  etSites.map_comp f g

@[simp] lemma map_pt (f : X ⟶ Y) (x : X.GeomPt) : map f x = x.push f := rfl

end EtSite

lemma etSites_map (f : X ⟶ Y) : etSites.map f = EtSite.map f := rfl

end OAI.NumberTheory.Transcendence
