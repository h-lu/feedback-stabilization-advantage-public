module

public import FeedbackRates.Proofs.FiberCriterion

/-!
# A single minor for all accuracy levels, with logarithmic size overhead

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

namespace Facing
open Matrix Estimate Clock Transfer
variable {B K Y δ ε : ℝ} {z w : A} {r : ι → A} {t : ι → ℝ}
variable {Z : Sq A m} {τ g : G}

def tariff (B : ℝ) (m : ℕ) := B + 1 + B + log (2*((m:ℝ)+1))

theorem tariff_nonneg (b : 0 ≤ B) (m : ℕ) : 0 ≤ tariff B m := by
  unfold tariff
  have v : 1 ≤ 2*((m:ℝ)+1) := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact add_nonneg (by positivity) (Real.log_nonneg v)

theorem charge_bound (b : 0 ≤ B) (r : ℕ) (u : r ≤ m) :
    expense r (B+1+B) ≤ m * tariff B m := by
  have v : (r:ℝ) ≤ m := by exact_mod_cast u
  refine (expense_le ?_).trans (mul_le_mul_of_nonneg_right v (tariff_nonneg b _))
  exact add_le_add_right (Real.log_le_log (by positivity) (by linarith)) _

theorem minor (b : 0 ≤ B) (e : 0 ≤ ε) (u : controlled Z B) :
    ∃ w : A, IsIntegral ℤ w ∧ w ≠ 0 ∧
    (∀ g, ‖included g w‖ ≤ exp (m * tariff B m)) ∧
    (∀ g K, 0 ≤ K → loses K ε Z g →
      ‖included g w‖ ≤ exp (m * tariff B m - ε*m*K)) := by
  obtain ⟨d,f,o,h⟩ := u.1
  let W := (d:A) • Z
  have r : W.rank = Z.rank := scale_eq (by exact_mod_cast f.ne') _
  obtain ⟨R,C,w⟩ := full_minor W
  let T := W.submatrix R C
  have c := charge_bound b W.rank (by simpa using W.rank_le_card_width)
  have l : ‖(d:ℂ)‖ ≤ exp (B) := by simpa using o
  have a (g) : bounded (conjugate W g) (B+1+B) := by
    dsimp only [W]
    rw [Estimate.clear]
    have v := scale_bound l (u.2 g)
    exact fun i j => (v i j).trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨T.det, integral_det (Z:=T) (fun _ _ => h _ _), w, fun g => ?_, ?_⟩
  · rw [at_det]
    refine (det_coarse (B:=B+1+B) (fun _ _ => a g _ _)).trans
      (Real.exp_le_exp.mpr ?_)
    rwa [Fintype.card_fin]
  rintro g K k ⟨j,hj,v⟩
  rw [← r] at v
  have t : j < W.rank := by
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ ε*m)) v
  have y : approximates (conjugate W g) (B+1+B) K j := by
    dsimp only [W]
    rw [Estimate.clear]
    exact Estimate.scale l (as_approximation (u.2 g) (by positivity) k hj)
  have q : defect (atPlace T g) (B+1+B) K (W.rank-j) :=
    minor_defect R C y (by omega)
  rw [at_det]
  refine (q.det_bound k).trans (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin,Nat.cast_sub t.le]
  exact sub_le_sub c (mul_le_mul_of_nonneg_right (by linarith) k)


end Facing
end Kummer
end FeedbackProof
end
