module

public import FeedbackRates.Proofs.SeriesCompare

/-!
# A square root scale independent of the replica dimension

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

namespace Window
variable {X : Type}

def budget (n : ℕ) (q : ℚ) (C : ℝ) :=
  20 + 10*C + 5*log n + 3*log q.den + log (q⁻¹).den

def width (d : ℕ) := 2*(d.sqrt+1)

theorem width_one (d : ℕ) : 1 ≤ (width d:ℝ) := by
  have h : (1:ℕ) ≤ width d := by unfold width; omega
  exact_mod_cast h

theorem width_bound (d : ℕ) : 2*(d:ℝ)+2 ≤ (width d:ℝ)^2 := by
  suffices h : 2*d+2 ≤ (width d)^2 by exact_mod_cast h
  have h := Nat.lt_succ_sqrt d
  unfold width
  nlinarith

theorem width_upper (d : ℕ) : (width d:ℝ)^2 ≤ 8*((d:ℝ)+1) := by
  suffices h : (width d)^2 ≤ 8*(d+1) by exact_mod_cast h
  have e := Nat.sqrt_le d
  unfold width
  nlinarith [show 2*d.sqrt ≤ d.sqrt*d.sqrt+1 by
    have u : 2*(d.sqrt:ℤ) ≤ d.sqrt*d.sqrt+1 := by nlinarith [sq_nonneg ((d.sqrt:ℤ)-1)]
    exact_mod_cast u]

theorem budget_base {C : ℝ} (_c : 0 ≤ C) (n : ℕ) (q : ℚ) :
    20+10*C ≤ budget n q C := by
  unfold budget
  linarith [Real.log_natCast_nonneg n,Real.log_natCast_nonneg q.den,
    Real.log_natCast_nonneg (q⁻¹).den]

theorem price_log (p : 0 < n) (q : ℚ) (D : ℕ) :
    log (multiplier n q D) = log n + log q.den +
      (D * log (q⁻¹).den + (2:ℝ)*D*(2*log n + log q.den)) := by
  have v := q.den_pos
  have u := (q⁻¹).den_pos
  simp only [multiplier,denom,Nat.cast_mul,Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,
    Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat]

theorem budget_clears (p : 0 < n) (q : ℚ) {C : ℝ} (c : 0 ≤ C) (h : 0 < D) :
    (multiplier n q D:ℝ) ≤ exp (D * budget n q C) := by
  have h₀ := multiplier_pos p q D
  rw [← Real.log_le_iff_le_exp (by positivity),price_log p,budget]
  have v : 1 ≤ (D:ℝ) := by exact_mod_cast h
  have a := Real.log_natCast_nonneg n
  have b := Real.log_natCast_nonneg q.den
  nlinarith

theorem budget_large (n : ℕ) (q : ℚ) {C Y : ℝ} (c : 0 ≤ C) (h : 0 < D)
    (t : Y ≤ D) : log 2 + C + D*(5+3*C) + Y ≤ D * budget n q C := by
  have b := mul_le_mul_of_nonneg_left (budget_base c n q) (Nat.cast_nonneg (α:=ℝ) D)
  have v : 1 ≤ (D:ℝ) := by exact_mod_cast h
  have e : log 2 ≤ 2 := Real.log_le_self (by norm_num)
  nlinarith

theorem works (m : ℕ) (p : 0 < m) :
    0 < m * width d ∧ (width d:ℝ)^2 ≤ (1/(m:ℝ)^2) * ↑(m*width d)^2 := by
  refine ⟨by unfold width; positivity,?_⟩
  rw [Nat.cast_mul,mul_pow,← mul_assoc,one_div,inv_mul_cancel₀ (by positivity),one_mul]

end Window

end Kummer
end FeedbackProof
end
