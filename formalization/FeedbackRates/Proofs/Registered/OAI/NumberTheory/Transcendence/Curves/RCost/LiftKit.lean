module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Curves/RCost/LiftKit.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit

/-!
# Small lifts of ordinary values and jets to sections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
namespace Cover

class LiftKit : Prop where
  complex {L : Line ℂ} (A : Cover L) {R : ℝ} (hR : 1 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R)
      (hd : ∀ w, ‖w - z‖ < R⁻¹ → L.d.eval w ≠ 0)
      (y : A.Fiber (.id ℂ) z → ℂ) (hy : ∀ p, ‖y p‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + 1),
      (∀ p : A.Fiber (.id ℂ) z, p.val x = y p) ∧
      A.spectral (.id ℂ) x ≤
        (64 * (L.d.natDegree + 2 : ℝ) * (A.deg + 1) * R) ^
          (64 * (L.d.natDegree + 3)^2)
  finite {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
      {Ω : Type} [NontriviallyNormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω]
      {L : Line k} (A : Cover L) (ι : k →+* Ω)
      {g : ℕ} (hg : A.SplittingBudget g) (hu : ‖(g : Ω)‖ = 1)
      {c : k} (hc : ‖ι c‖ ≤ 1) (hd : ∀ w, ‖w - ι c‖ < 1 → L.d.eval₂ ι w ≠ 0)
      (j : ℕ) (y : A.Fiber (.id k) c × Fin j → k) (hy : ∀ i, ‖ι (y i)‖ ≤ 1) :
    ∃ x ∈ A.W (L.d.natDegree + j), A.jets c j x = y ∧ A.spectral ι x ≤ 1

end Cover
end OAI.NumberTheory.Transcendence.Curves
