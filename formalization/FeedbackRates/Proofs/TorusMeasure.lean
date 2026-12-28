module

public import FeedbackRates.Proofs.TorusScale

/-!
# Finite irrationality exponents required of both directions of an exceptional grid

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

open LogMatrix
variable {H B : ℝ}

def measure (α : ℝ) :=
  ∃ M : ℝ, 0 < M ∧ ∀ A : ℤ, ∀ b : ℕ, 0 < b →
    exp (-(M*(1+log b))) < |α - A/b|

theorem grid_measure (p : y ≠ 0) (s : Irrational (x/y)) (u : Irrational α)
    (a : rationalExp x) (b : rationalExp y)
    (c : rationalExp (α*x)) (d : rationalExp (α*y)) : measure α := by
  obtain ⟨δ,dp,v⟩ := common a b c d
  let R := mass ![1,α] + 1
  let U := 2*mass ![x,y]
  have m := mass_pos ![1,α]
  have r : 1 ≤ R := le_add_of_nonneg_left m.le
  obtain ⟨M,mp,Y⟩ := window dp r U
  refine ⟨M,mp,fun A n np => ?_⟩
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  have e : 1 ≤ 1 + log n := le_add_of_nonneg_right (Real.log_nonneg n1)
  by_contra! j
  have close : |α - A/n| ≤ 1 := j.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨D,N,L,H,w,E⟩ := Y _ e
  have l : (D:ℝ) ≤ exp H := le_trans (le_self_pow₀ w.dk (by decide : 2 ≠ 0)) w.count
  have bn : (n:ℝ)^L ≤ exp H := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    refine le_trans ?_ w.upper
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have m1 (i : Index D) : |frequency α i| ≤ R*D :=
    (LogMatrix.radius i ![1,α]).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _))
  have m2 (i : Index D) : |frequency (A/n) i| ≤ R*D := by
    have h := (freq_close i α (A/n)).trans
      (mul_le_mul_of_nonneg_right close (Nat.cast_nonneg D))
    rw [abs_sub_comm] at h
    have k := (abs_add_le _ _).trans (add_le_add h (LogMatrix.radius i ![1,α]))
    rw [show form ![1,α] i = frequency α i from rfl,sub_add_cancel] at k
    rw [show R = 1+mass ![1,α] by unfold R; rw [add_comm],add_mul]
    exact k
  have len (i j : Index N) :
      exp 1 * (R*D) * |form ![x,y] i+form ![x,y] j| ≤ H := by
    refine le_trans ?_ w.lengths
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add (LogMatrix.radius i ![x,y]) (LogMatrix.radius j ![x,y])).trans ?_)
    exact le_of_eq (by unfold U; ring)
  exact (obstruction p s u dp v np w.size w.jets w.pos
    (one_le_mul_of_one_le_of_one_le r w.dk) w.count l w.order w.power w.room w.cost bn m1 m2 len).not_ge
      (j.trans (Real.exp_le_exp.mpr (neg_le_neg E)))

theorem both (p : y ≠ 0) (s : Irrational (x/y)) (u : Irrational α)
    (a : rationalExp x) (b : rationalExp y)
    (c : rationalExp (α*x)) (d : rationalExp (α*y)) : measure α ∧ measure (x/y) := by
  refine ⟨grid_measure p s u a b c d,grid_measure (x:=α*y) p ?_ s d b ?_ ?_⟩
  · rwa [mul_div_cancel_right₀ _ p]
  · rw [show x/y*(α*y) = α*x by field_simp]
    exact c
  rwa [div_mul_cancel₀ _ p]

end Torus
end FeedbackProof
end
