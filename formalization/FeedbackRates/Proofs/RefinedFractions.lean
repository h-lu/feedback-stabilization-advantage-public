module

public import FeedbackRates.Proofs.RefinedDistance
public import FeedbackRates.Proofs.FiniteComparison

/-!
# Computing binary lengths of reduced numerators and denominators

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

open Eff Computable LogTest
variable {q : Query} {u : ℚ}

def possible (u : ℚ) (n : ℕ) :=
  0 < n ∧ ∃ k < (Eff.pos (pack u) + Eff.neg (pack u))*n + 1, |u| * n = (k:ℚ)

theorem at_den (u : ℚ) : |u| * u.den = (u.num.natAbs:ℚ) := by
  rw [Nat.cast_natAbs,Int.cast_abs,← Rat.mul_den_eq_num,abs_mul,Nat.abs_cast]

theorem bounded (u : ℚ) : possible u u.den := by
  refine ⟨u.den_pos,u.num.natAbs,Nat.lt_succ_of_le ?_,at_den u⟩
  suffices (u.num.natAbs:ℚ) ≤
      ((Eff.pos (pack u):ℚ)+Eff.neg (pack u))*u.den by exact_mod_cast this
  rw [← at_den]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  conv_lhs => rw [← unpack u]
  rw [abs_div,Nat.abs_cast]
  have e : (1:ℚ) ≤ Eff.den (pack u) := by exact_mod_cast Eff.den_pos _
  apply (div_le_iff₀ (by linarith)).mpr
  apply le_trans _ (le_mul_of_one_le_right (by positivity) e)
  exact (abs_sub _ _).trans_eq (by simp)

theorem minimal (p : possible u n) : u.den ≤ n := by
  obtain ⟨h,k,_,a⟩ := p
  obtain ⟨b,g⟩ : ∃ b : ℤ, u*(n:ℚ) = b := by
    rcases abs_choice u with l|l
    · exact ⟨k,by rw [← l,a,Int.cast_natCast]⟩
    exact ⟨-(k:ℤ),by rw [l,neg_mul] at a; rw [Int.cast_neg,Int.cast_natCast,← a,neg_neg]⟩
  have m : Rat.divInt b n = u := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,← g,mul_div_cancel_right₀ _ (by positivity)]
  have d := Rat.den_dvd b n
  rw [m] at d
  exact Nat.le_of_dvd h (by exact_mod_cast d)

@[fun_prop] theorem reduced_den : Computable Rat.den := by
  classical
  have h : ComputablePred (fun x : ℚ × ℕ => possible x.1 x.2) := by
    unfold possible
    apply Eff.and (by fun_prop)
    apply ex_lt <;> fun_prop
  have e (x : ℚ) : ∃ k, possible x k := ⟨_,bounded x⟩
  exact (Computable.find h e).of_eq fun x =>
    (Nat.find_min' _ (bounded x)).antisymm (minimal (Nat.find_spec (e x)))

@[fun_prop] theorem reduced_num : Computable (fun x : ℚ => x.num.natAbs) := by
  apply Eff.solve (p:=fun x n => |x| * x.den = (n:ℚ)) (by fun_prop)
  intro x n
  rw [at_den,Nat.cast_inj,eq_comm]

@[fun_prop] theorem log_two : Computable (Nat.log 2) := by
  apply Eff.solve (p:=fun x n => (x = 0 ∧ n = 0) ∨ 2^n ≤ x ∧ x < 2^(n+1)) (by fun_prop)
  intro x n
  rcases Nat.eq_zero_or_pos x with rfl|p
  · have y : 0 < (2:ℕ)^n := by positivity
    simp [y.not_ge]
  rw [eq_comm (a:=n) (b:=Nat.log 2 x),Nat.log_eq_iff (Or.inr ⟨by decide,p.ne'⟩)]
  simp [p.ne']

@[fun_prop] theorem count_digits : Computable digits := by unfold digits; fun_prop

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
