module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Geo/An/Arrow.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.An.Basic
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Geo.Point.SFT

/-! # Bundled analytic arrow of an SFT morphism -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {X Y Z W : SFT S}

/-- The induced continuous map on analytic fibers. -/
@[implicit_reducible]
def Hom.an (f : X ⟶ Y) (s : S.pt ℂ) : C(X.pt s, Y.pt s) :=
  ⟨f.pt, f.hom.continuous_an f.over⟩

lemma Hom.an_apply (f : X ⟶ Y) (s : S.pt ℂ) (x : X.pt s) :
    f.an s x = f.pt x := rfl

@[simp] lemma id_an (X : SFT S) (s : S.pt ℂ) :
    Hom.an (𝟙 X) s = .id (X.pt s) :=
  ContinuousMap.ext pt_id

@[simp] lemma comp_an (f : X ⟶ Y) (g : Y ⟶ Z) (s : S.pt ℂ) :
    (f ≫ g).an s = (g.an s).comp (f.an s) :=
  ContinuousMap.ext (pt_comp f g)

lemma an_comm (s : S.pt ℂ) {f : X ⟶ Y} {g : Y ⟶ Z} {u : X ⟶ W} {v : W ⟶ Z}
    (e : f ≫ g = u ≫ v) :
    (g.an s).comp (f.an s) = (v.an s).comp (u.an s) := by
  rw [← comp_an, ← comp_an, e]

end AlgebraicGeometry.SFT
