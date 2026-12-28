module

public import FeedbackRates.Proofs.RefinedBounds

/-!
# Many short integral equations shared by all exponential points of controlled height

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

def shortArray (w : ι → Cell) (T C n : ℕ) (a : ι → ℤ) :=
  a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 4^(C*T)) ∧
    ∀ e < 8*(C*n)+1, cancellations w (12*C*T+8*(C*n)) (times w a e)

theorem equations {a : ι → ℤ} :
    (∀ e < R, cancellations w L (times w a e)) ↔
      Contact.depth w (fun i => (a i:ℝ)) L R := by
  unfold Contact.depth
  exact forall_congr' fun e => forall_congr' fun _ => by
    rw [cancellations.real]
    simp only [moments,times,weight,Int.cast_mul,Int.cast_pow,Int.cast_natCast]

theorem many (h : 8 ≤ C) (z : 0 < n) (s : T = ratio C*n)
    (b : ∀ i, box T (w i)) (r : 3*T^4 < 4*Fintype.card ι)
    (m : Fintype.card ι ≤ T^4) : ∃ a, shortArray w T C n a := by
  obtain ⟨a,v,l,d⟩ := pick h z s b r m
  refine ⟨a,v,fun i => ?_,equations.mpr ?_⟩
  · have u := l i
    rw [← Int.cast_abs,← Nat.cast_natAbs,← Nat.cast_mul] at u
    exact_mod_cast u.trans (two_bounds (C*T)).1
  have x := Nat.mul_le_mul_left C (left_small (by omega) s)
  have y : 0 < C*T := Nat.mul_pos (by omega) (s ▸ Nat.mul_pos (ratio_pos (by omega)) z)
  have u : 12*C*T + 8*(C*n) + ratio C * (8*(C*n)) < 32*C*T := by
    rw [show ratio C*(8*(C*n)) = 8*(C*T) by rw [s]; ring]
    linarith
  exact Contact.restrict (rectangle d u) (Nat.le_succ _) le_rfl

variable {a : ι → ℤ}

theorem shortArray.control (v : shortArray w T C n a) (i : ι) :
    |(a i:ℝ)| ≤ exp (2*(C:ℝ)*T) := by
  rw [← Int.cast_abs,← Nat.cast_natAbs]
  have b := (two_bounds (C*T)).2
  rw [Nat.cast_mul,← mul_assoc] at b
  exact le_trans (by exact_mod_cast v.2.1 i) b

theorem read (h : 8 ≤ C) (p : 0 < T) (b : ∀ i, box T (w i))
    (m : Fintype.card ι ≤ T^4) (v : shortArray w T C n a) (f : cost C t)
    (u : t 0 ≠ 0) (q : cone t) {l : Cell} (x : width l ≤ 4*(C*n)) :
    atExp w (multi w (fun i => (a i:ℝ)) l) t = 0 := by
  have d : Contact.depth w (fun i => (a i:ℝ)) (12*C*T+width l) (1+width l) :=
    Contact.restrict (equations.mp v.2.2) (by omega) (by omega)
  have z := multi_depth d 0 Nat.zero_lt_one
  have e : moments w (multi w (fun i => (a i:ℝ)) l) (12*C*T) := by
    simpa only [moments,weight,pow_zero,mul_one] using z
  obtain ⟨i,j⟩ := multi_bound b (fun _ => Zval.cast _) v.control l
  apply e.exact q u _ j i b f zero_le_one
  · push_cast
    have r : (8:ℝ) ≤ C := by exact_mod_cast h
    have y := mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) T)
    have a' : exp 1 ≤ 4 := by simpa using (two_bounds 1).1
    have k := mul_le_mul_of_nonneg_right a' (by positivity : 0 ≤ (T:ℝ)*C)
    linarith [Nat.cast_pos (α:=ℝ) |>.mpr p]
  apply le_trans _ ((volume T).trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_left (by positivity))))
  exact Nat.cast_le.mpr (m.trans_eq (count T).symm)
end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
