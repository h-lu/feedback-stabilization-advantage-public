module

public import FeedbackRates.Proofs.ExpGrid

/-!
# Rational exponential values on a two by three array

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {t : Fin 2 → ℝ} {u : Fin 3 → ℝ}

theorem two_rows (N : ℕ) : (Fintype.card (Fin 2 → Fin (N^3)) : ℝ) = N^6 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,← pow_mul]
  push_cast
  rfl

theorem three_columns (N : ℕ) : Fintype.card (Fin 2 → Fin (N^3)) = Fintype.card (Fin 3 → Fin (N^2)) := by
  simp only [Fintype.card_fun,Fintype.card_fin,← pow_mul]

theorem scale (C : ℝ) (p : 7 ≤ C) :
    ∃ N : ℕ, 1 ≤ (N:ℝ) ∧ (N:ℝ)^6 ≤ exp (C*N^5) ∧
      1 ≤ C*N^5 ∧ 24*(19*(C*N^5)+1) < (N:ℝ)^6 := by
  obtain ⟨N,n⟩ := exists_nat_gt (24*(19*C+1))
  have b : 1 ≤ (N:ℝ) := by linarith
  have d : 1 ≤ (N:ℝ)^5 := one_le_pow₀ b
  have k : (N:ℝ) ≤ (N:ℝ)^5 := by simpa using pow_le_pow_right₀ b (by decide : 1 ≤ (5:ℕ))
  refine ⟨N,b,?_,by nlinarith,?_⟩
  · rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    push_cast
    nlinarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < N)]
  rw [pow_succ]
  nlinarith [mul_lt_mul_of_pos_left n (show (0:ℝ) < (N:ℝ)^5 by positivity)]

/-- The rational-value case of the six exponentials theorem, over the reals. -/
theorem six (h : LinearIndependent ℚ t) (g : LinearIndependent ℚ u) :
    ¬ ∀ i j, rationalExp (t i * u j) := by
  intro q
  obtain ⟨d,p,v⟩ := funded q
  let C := 7 + |log d| + exp 1 * mass t * mass u
  have pos := mass_pos t
  have pos' := mass_pos u
  have b : 7 ≤ C := by
    unfold C
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (abs_nonneg _)) (by positivity)
  obtain ⟨N,w,n,k,s⟩ := scale C b
  have e : 0 < (N:ℝ) := zero_lt_one.trans_le w
  have e' : 0 < N := by exact_mod_cast e
  have r := entropy (distinct h (N^3)) (distinct g (N^2)) (three_columns N).le
    ((two_rows N).trans_le n) k (by exact mul_pos pos (by positivity : (0:ℝ) < ((N^3:ℕ):ℝ)))
    (fun i => radius i t)
  refine not_le_of_gt s ?_
  rw [← two_rows]
  apply r
  · intro j
    apply (mul_le_mul_of_nonneg_left (radius j u) (by positivity :
      0 ≤ exp 1 * (mass t * ((N^3:ℕ):ℝ)))).trans
    push_cast
    unfold C
    nlinarith [mul_nonneg (abs_nonneg (log d)) (pow_nonneg e.le 5)]
  intro j
  refine ⟨d^(N^3*N^2),by positivity,?_,fun i => v i j⟩
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow,← pow_add]
  push_cast
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold C
  exact (le_abs_self _).trans <| le_add_of_le_of_nonneg (le_add_of_nonneg_left (by norm_num))
    (by positivity)

end LogMatrix
end FeedbackProof
end
