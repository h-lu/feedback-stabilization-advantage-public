module

public import FeedbackRates.Proofs.SieveFixed

/-!
# Choosing the order of the radicals after the analytic constants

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}

def controlsData (t : ι → ℝ) (Y : ℝ) :=
  ∀ i, |t i| ≤ Y ∧ ∃ x : ℚ, exp (t i) = x ∧ (x.den:ℝ) ≤ exp Y ∧
    ((x⁻¹).den:ℝ) ≤ exp Y

theorem sizes (a : ∀ i, rationalExp (t i)) : ∃ Y : ℝ, 0 < Y ∧ controlsData t Y := by
  choose u e using a
  obtain ⟨M,h⟩ := Finite.exists_le fun i =>
    max |t i| (max ((u i).den:ℝ) (((u i)⁻¹).den:ℝ))
  refine ⟨max 1 M,by positivity,fun i => ?_⟩
  have y : M ≤ exp (max 1 M) :=
    (le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  have a := max_le_iff.mp (h i)
  exact ⟨a.1.trans (le_max_right ..),u i,e i,(max_le_iff.mp a.2).1.trans y,
    (max_le_iff.mp a.2).2.trans y⟩

omit [Fintype ι] in
theorem fractions (a : controlsData t Y) (n : ℕ) (i : ι) :
    ∃ x : ℚ, exp (t i) = (x:ℝ) ∧ (x.den:ℝ)^n ≤ allowanceE Y n ∧
    ((x⁻¹).den:ℝ)^n ≤ allowanceE Y n := by
  obtain ⟨_,x,u,d,v⟩ := a i
  rw [allowanceE,mul_comm,Real.exp_nat_mul]
  exact ⟨x,u,pow_le_pow_left₀ (by positivity) d _,pow_le_pow_left₀ (by positivity) v _⟩

theorem reg_bound (h : 2 ≤ E) (p : 2/‖theta‖ ≤ E) (d : 0 < n)
    (x : ℝ) (e : exp |x| ≤ E) : ‖reg x / n‖ ≤ E^2 := by
  have t : 0 < ‖theta‖ := norm_pos_iff.mpr theta_ne
  have y : 0 < E := by linarith
  rw [norm_div,Complex.norm_natCast]
  apply le_trans (div_le_self (norm_nonneg _) (by exact_mod_cast d))
  rw [reg,norm_div,sq]
  have v := (norm_sub_le (exp x:ℂ) 1)
  rw [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,norm_one] at v
  refine le_trans (b:=(2*E)/‖theta‖) (div_le_div_of_nonneg_right ?_ t.le) ?_
  · linarith [Real.exp_le_exp.mpr (le_abs_self x)]
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right p y.le

omit [Fintype ι] in
theorem good_all (h : controlsData t Y) (d : 0 < n) (w : Y ≤ δ/2*‖theta‖*b)
    (y : 2 ≤ allowanceE Y n) (p : 2/‖theta‖ ≤ allowanceE Y n) (i : ι) :
    good n b (t i) (allowanceE Y n) δ := by
  have e : exp |n*t i| ≤ allowanceE Y n := by
    rw [allowanceE,abs_mul,Nat.abs_cast,Real.exp_le_exp,mul_comm Y]
    exact mul_le_mul_of_nonneg_left (h i).1 (by positivity)
  refine ⟨e,reg_bound y p d _ e,?_⟩
  rw [abs_mul,Nat.abs_cast,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left ((h i).1.trans w) (Nat.cast_nonneg n)).trans_eq (by ring)

theorem accuracy (v : N = n*b)
    (h : 40*Y ≤ (σ/2)*b) (u : (pieces ι:ℝ) ≤ allowanceE Y n) :
    pieces ι * ((allowanceE Y n)^39*exp (-(σ*N))) ≤ exp (-(σ/2*N)) := by
  refine (mul_le_mul_of_nonneg_right u (by unfold allowanceE; positivity : 0 ≤
    (allowanceE Y n)^39*exp (-(σ*N)))).trans ?_
  rw [allowanceE,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,v,Nat.cast_mul]
  push_cast
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) n)]

end Sieve
end Clock

end Kummer
end FeedbackProof
end
