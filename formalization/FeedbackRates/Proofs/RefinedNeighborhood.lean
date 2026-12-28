module

public import FeedbackRates.Proofs.RefinedPlane

/-!
# The thickness bound is independent of the degree multiplier

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

namespace Refined
open Real (sqrt)
variable {C : ℕ}

open Kummer.Estimate (trunc trunc_bound trunc_tail)
variable {x y : ℝ} {v : Fin 4 → ℝ}

def radius (C : ℕ) := exp (-(3*(ratio C:ℝ)))

theorem radius_pos (C : ℕ) : 0 < radius C := Real.exp_pos _

theorem pay (h : 8 ≤ C) (p : 0 < T) :
    exp ((T:ℝ)*C) * (exp (2*(2*C*T+4*T)) * (2*exp (4*(T*(C+1))+T-12*C*T))) < 1 := by
  have a : (1:ℝ) ≤ T := by exact_mod_cast p
  have b : (8:ℝ) ≤ C := by exact_mod_cast h
  have g : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g (Real.exp_pos _).le)
    (Real.exp_pos _).le) (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_lt_one_iff]
  linarith [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) T)]

theorem exact_near (h : 8 ≤ C) (s : T = ratio C*n) (p : 0 < T)
    (b : ∀ i, box T (w i)) (m : Fintype.card ι ≤ T^4) (f : cost C t) (u : t 0 ≠ 0)
    (y : |defect t| ≤ radius C)
    (d : Contact.depth w c (12*C*T) (4*(C*n)))
    (l : ∀ i, |c i| ≤ exp (2*C*T+4*T)) (z : ∀ i, Zval (c i)) :
    atExp w c t = 0 := by
  have a : (Fintype.card ι:ℝ) ≤ exp (2*(C:ℝ)*T+4*T) := by
    apply le_trans _ ((volume T).trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))))
    exact Nat.cast_le.mpr (m.trans_eq (count T).symm)
  have e : 12*(C:ℝ)*T ≤ ((12*C*T:ℕ):ℝ) := by push_cast; exact le_rfl
  have q : 12*(C:ℝ)*T ≤ 3*(ratio C:ℝ)*((4*(C*n):ℕ):ℝ) := by
    rw [s]
    push_cast
    exact le_of_eq (by ring)
  have k := tube d u f a l b (by positivity : (0:ℝ) ≤ 3*ratio C) y e q
  obtain ⟨δ,w,v,j⟩ := f.clear b z
  exact by_contra fun x => (integral_lower x w j).not_gt
    ((mul_le_mul v k (abs_nonneg _) (Real.exp_pos _).le).trans_lt (pay h p))

theorem read_near (h : 8 ≤ C) (s : T = ratio C*n) (p : 0 < T) (b : ∀ i, box T (w i))
    (m : Fintype.card ι ≤ T^4) (v : shortArray w T C n a) (f : cost C t)
    (u : t 0 ≠ 0) (y : |defect t| ≤ radius C) {l : Cell} (x : width l ≤ 4*(C*n)) :
    atExp w (multi w (fun i => (a i:ℝ)) l) t = 0 := by
  have d : Contact.depth w (fun i => (a i:ℝ)) (12*C*T+width l) (4*(C*n)+width l) :=
    Contact.restrict (equations.mp v.2.2) (by omega) (by omega)
  obtain ⟨i,j⟩ := multi_bound b (fun _ => Zval.cast _) v.control l
  exact exact_near h s p b m f u y (multi_depth d) j i
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
