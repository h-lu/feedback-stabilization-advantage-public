module

public import FeedbackRates.Proofs.HilbertResolution
public import Mathlib.NumberTheory.Chebyshev

/-!
# An exponential common denominator for the Cauchy entries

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


theorem lcm_bound (n : ℕ) : (n.lcmUpto:ℝ) ≤ exp (7*n) := by
  have a : (0:ℝ) < n.lcmUpto := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n))
  rw [← Real.log_le_log_iff a (Real.exp_pos _),Real.log_exp,← Chebyshev.psi_eq_log_lcmUpto]
  apply (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans
  have y := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem divides (p : i < j) (q : j ≤ n) :
    IsIntegral ℤ ((n.lcmUpto:A) / ((j:A)-i)) := by
  have h : j-i ∣ n.lcmUpto :=
    Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr (by omega : 1 ≤ j-i ∧ j-i ≤ n))
  obtain ⟨d,w⟩ := h
  rw [← Nat.cast_sub p.le,w,Nat.cast_mul,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (by omega : j-i ≠ 0))]
  exact isIntegral_natCast _

theorem lcm_integral (i j : Fin n) :
    IsIntegral ℤ ((n.lcmUpto:A)/((j.val:A)-i.val)) := by
  rcases lt_trichotomy i.val j.val with p|p|p
  · exact divides p j.isLt.le
  · simp [p,isIntegral_zero]
  rw [← neg_sub,div_neg]
  exact (divides p i.isLt.le).neg

def clearing (n : ℕ) (q : ℚ) := n.lcmUpto * (q.den * (q⁻¹).den)

theorem cost (n : ℕ) (q : ℚ) (d : q.den ≤ n) (b : (q⁻¹).den ≤ n) :
    0 < clearing n q ∧ (clearing n q:ℝ) ≤ exp (9*n) := by
  have l := Nat.pos_of_ne_zero (Nat.lcmUpto_ne_zero n)
  refine ⟨Nat.mul_pos l (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)),?_⟩
  have x : (n:ℝ) ≤ exp n := by linarith [Real.add_one_le_exp n]
  rw [clearing,Nat.cast_mul,Nat.cast_mul]
  refine (mul_le_mul (lcm_bound n) (mul_le_mul ((Nat.cast_le.mpr d).trans x)
    ((Nat.cast_le.mpr b).trans x) (Nat.cast_nonneg _) (Real.exp_pos _).le) (by positivity)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add]
  congr 1
  ring

theorem kernel_cleared (p : 0 < n) {q : ℚ} {w : A} (v : w^n = q) :
    clears (clearing n q) (kernel n w) := by
  have a : w⁻¹^n = (↑q⁻¹:A) := by rw [inv_pow,v,Rat.cast_inv]
  intro i j
  have b : IsIntegral ℤ ((q.den:A)*w^i.val) := by
    simpa using clear_one (D:=1) p v (by simp : i.val ≤ 1*n)
  have d : IsIntegral ℤ (((q⁻¹).den:A)*w⁻¹^j.val) := by
    simpa using clear_one (D:=1) p a (by simp : j.val ≤ 1*n)
  convert ((lcm_integral i j).mul (isIntegral_natCast n)).mul (b.mul d) using 1
  rw [clearing,kernel,of_apply,inv_pow,Nat.cast_mul,Nat.cast_mul]
  ring

end Hilbert
end Kummer
end FeedbackProof
end
