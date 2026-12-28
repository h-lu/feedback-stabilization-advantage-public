module

public import FeedbackRates.Proofs.HilbertCommon

/-!
# A criterion universal in the embedding, the rank loss and the precision rate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


def clash (q : Shape ι) (t : ι → ℝ) :=
  ∀ (H : Subgroup G) [H.FiniteIndex] (m : ℕ) (B : ℝ), 0 < B →
    ∀ᶠ n : ℕ in atTop, ∃ r : ι → A, marked n t r ∧
      ∃ τ ∈ H, ∀ g : G,
        controlled (discrepancy q n r g g) (36*n) ∧
        small (measured q n r g g) (allowance n m) (exp (-(B*n))) ∧
        high (conjugate (discrepancy q n r g g) τ) m B ∧
        n ≤ (discrepancy q n r g g).rank + allowance n m

theorem criterion (q : Shape ι) [Fintype ι] (v : Clock.covers q)
    (p : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t) :
    clash q t ↔ q.quad t = 0 := by
  constructor
  · intro a
    by_contra h
    obtain ⟨n,⟨r,k,_,_,w⟩,e,o⟩ := ((a ⊤ 3 1 one_pos).and
      ((all_large q h 3 one_pos).and (eventually_gt_atTop 0))).exists
    have r' := e k 1 _ (w 1).2.1
    have := tight o
    omega
  intro e H _ m B b
  filter_upwards [all_low q e m b,all_high (H:=H) q v p u e m b,
    height q p,eventually_gt_atTop 0] with n l y h z
  obtain ⟨r,a⟩ := marking z p
  obtain ⟨τ,d,w⟩ := y a
  refine ⟨r,a,τ,d,fun g => ⟨h a _ _,l a g,w g,?_⟩⟩
  rw [← conjugate_rank _ τ]
  exact (w g).rank

def excluded (q : Shape ι) := ∀ t : ι → ℝ, (∀ i, rationalExp (t i)) →
  (∀ i, 0 < t i) → LinearIndependent ℚ t → ¬clash q t

theorem excluded_iff (q : Shape ι) [Fintype ι] [DecidableEq ι] (v : Clock.covers q) :
    excluded q ↔ q.FixedValue := by
  unfold excluded Shape.FixedValue
  refine forall_congr' fun t => imp_congr_right fun p => imp_congr_right fun _ =>
    imp_congr_right fun u => ?_
  exact not_congr ((criterion q v p u).trans (q.line_zero _).symm)

theorem rigidity : LogTest.Rigidity ↔ excluded chain ∧ excluded grid := by
  rw [excluded_iff _ chain_covers,excluded_iff _ grid_covers,rigidity_shapes]

end Hilbert
end Kummer
end FeedbackProof
end
