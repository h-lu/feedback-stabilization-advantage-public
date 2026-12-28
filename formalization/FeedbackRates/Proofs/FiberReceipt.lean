module

public import FeedbackRates.Proofs.FiberLifts

/-!
# One nonzero integral minor charges every large normalized rank loss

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

variable {M N : Matrix (Fin n) (Fin n) ℂ} {Z W : Matrix (Fin n) (Fin n) A}

def loses (K ε : ℝ) (Z : Sq A n) (g : G) : Prop :=
  ∃ k, small (conjugate Z g) k (exp (-K)) ∧ (k:ℝ)+ε*n < Z.rank

def margin (B : ℝ) (n : ℕ) := (2*B+6)*n*n

theorem coarse (p : 0 < n) (a : 0 ≤ B) (r : ℕ) (u : r ≤ n) :
    Estimate.expense r (B*n+1+B*n) ≤ margin B n := by
  have b : (1:ℝ) ≤ n := by exact_mod_cast p
  have y : (r:ℝ) ≤ n := by exact_mod_cast u
  have j : B*n+1+B*n + log (2*((r:ℝ)+1)) ≤ (2*B+6)*n := by
    linarith [Real.log_le_self (by positivity : 0 ≤ 2*((r:ℝ)+1))]
  rw [margin,mul_comm ((2*B+6)*n) (n:ℝ)]
  exact (expense_le j).trans (mul_le_mul_of_nonneg_right y (by positivity))

theorem receipt (p : 0 < n) (b : 0 ≤ B) (e : 0 ≤ ε) (k : 0 ≤ K)
    (u : controlled Z (B*n)) : ∃ z : A, IsIntegral ℤ z ∧ z ≠ 0 ∧
    (∀ g, ‖included g z‖ ≤ exp (margin B n)) ∧
    (∀ g, loses K ε Z g → ‖included g z‖ ≤ exp (margin B n - ε*n*K)) := by
  obtain ⟨d,f,o,h⟩ := u.1
  let W := (d:A) • Z
  have r : W.rank = Z.rank := scale_eq (by exact_mod_cast f.ne') _
  obtain ⟨R,C,w⟩ := full_minor W
  let T := W.submatrix R C
  have c := coarse p b W.rank (by simpa using W.rank_le_card_width)
  have l : ‖(d:ℂ)‖ ≤ exp (B*n) := by simpa using o
  have a (g) : bounded (conjugate W g) (B*n+1+B*n) := by
    dsimp only [W]
    rw [Estimate.clear]
    have v := scale_bound l (u.2 g)
    exact fun i j => (v i j).trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨T.det, integral_det (Z:=T) (fun _ _ => h _ _), w, fun g => ?_, ?_⟩
  · rw [at_det]
    refine (det_coarse (B:=B*n+1+B*n) (fun _ _ => a g _ _)).trans
      (Real.exp_le_exp.mpr ?_)
    rwa [Fintype.card_fin]
  rintro g ⟨j,m,v⟩
  rw [← r] at v
  have t : j < W.rank := by
    exact_mod_cast lt_of_le_of_lt (le_add_of_nonneg_right (by positivity : 0 ≤ ε*n)) v
  have y : approximates (conjugate W g) (B*n+1+B*n) K j := by
    dsimp only [W]
    rw [Estimate.clear]
    exact Estimate.scale l (as_approximation (u.2 g) (by positivity) k m)
  have q : defect (atPlace T g) (B*n+1+B*n) K (W.rank-j) :=
    minor_defect R C y (by omega)
  rw [at_det]
  refine (q.det_bound k).trans (Real.exp_le_exp.mpr ?_)
  rw [Fintype.card_fin,Nat.cast_sub t.le]
  exact sub_le_sub c (mul_le_mul_of_nonneg_right (by linarith) k)

end Transfer
end Kummer
end FeedbackProof
end
