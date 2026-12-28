module

public import FeedbackRates.Proofs.LowerPeriods

/-!
# Exact two-point averages when all zeros form a single run

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

def fraction (a b : ℝ) (p j : ℕ) := ((b^j)⁻¹-1)/(a^p-1)

theorem Spin.pos_p (z : Spin a b r s p q Z) : 0 < p := by
  have t : (0:ℝ) < p := z.freq ▸ mul_pos (by exact_mod_cast z.cyc.len) z.ok.freq
  exact_mod_cast t

variable (z : Spin a b r s p q (singleRun p q))
include z

theorem sq_gt : 1 < a^p := one_lt_pow₀ z.ok.a1 z.pos_p.ne'

theorem run_mean (l : j ≤ q) :
    mean a b r s q (singleRun p q) j =
      knot r s 0 + (knot r s p-knot r s 0)*fraction a b p j := by
  let D := (knot r s p-knot r s 0)/(a^p-1)
  have e : knot r s 0 + (knot r s p-knot r s 0)*fraction a b p j =
      (knot r s 0-D) + D * (b^j)⁻¹ := by unfold D fraction; ring
  rw [e,← z.affine,mean,avg,avg]
  apply Finset.sum_congr rfl
  intro i _
  rcases single_window z.cyc.len l i p with a'|a' <;> rw [a']
  · rw [pow_zero]; ring
  have k : D * (a^p-1) = knot r s p-knot r s 0 :=
    div_mul_cancel₀ _ (sub_pos.mpr (sq_gt z)).ne'
  congr 1
  linarith

theorem frac_nn (j : ℕ) : 0 ≤ fraction a b p j :=
  div_nonneg (sub_nonneg.mpr ((one_le_inv₀ (pow_pos z.ok.pb j)).mpr
    (pow_le_one₀ z.ok.pb.le z.ok.b1.le))) (sub_nonneg.mpr (sq_gt z).le)

theorem frac_upper (l : j ≤ q) : fraction a b p j ≤ b^(q-j) := by
  have y := z.ok.pb
  have t : a^p * b^(q-j) = (b^j)⁻¹ := by
    rw [← mul_eq_one_iff_eq_inv₀ (pow_pos y j).ne',mul_assoc,← pow_add,Nat.sub_add_cancel l,z.power]
  rw [fraction,div_le_iff₀' (sub_pos.mpr (sq_gt z)),sub_mul,t,one_mul]
  exact sub_le_sub_left (pow_le_one₀ y.le z.ok.b1.le) _

theorem knot_gap :
    |knot r s p-knot r s 0| ≤ ((p:ℝ)+2)*(max 1 r)^p := by
  have h := z.ok
  by_cases e : r = 1
  · have k := h.small e.ge
    simp [knot,e]
    rw [abs_of_nonneg (sub_nonneg.mpr k.le)]
    nlinarith [h.ps,Nat.cast_nonneg (α := ℝ) p]
  simp only [knot,ite_eq_right e,pow_zero]
  apply (abs_sub _ _).trans
  rw [abs_of_pos (pow_pos h.pr _),abs_one]
  have y : 1 ≤ (max 1 r)^p := one_le_pow₀ (le_max_left _ _)
  have t := pow_le_pow_left₀ h.pr.le (le_max_right 1 r) p
  nlinarith [Nat.cast_nonneg (α := ℝ) p]

def cap (a b r s : ℝ) := max s b * (max 1 r) ^ nu a b

omit z in
theorem cap_pow (z' : Spin a b r s p q Z) :
    cap a b r s ^ q = (max s b)^q * (max 1 r)^p := by
  rw [cap,mul_pow,← Real.rpow_mul_natCast (by exact le_trans zero_le_one (le_max_left _ _)),
    mul_comm (nu a b),z'.freq,Real.rpow_natCast]

theorem run_one (l : j < q) :
    s * |s^j * mean a b r s q (singleRun p q) (j+1) - s^j*knot r s 0| ≤
      ((p:ℝ)+2)*cap a b r s ^ q := by
  have hs := z.ok.ps
  have hb := z.ok.pb
  rw [run_mean z l,← mul_sub,add_sub_cancel_left,abs_mul,abs_mul,abs_of_pos (pow_pos hs j),
    abs_of_nonneg (frac_nn z _),cap_pow z]
  calc
    _ ≤ s * (s^j*(((p:ℝ)+2)*(max 1 r)^p*b^(q-(j+1)))) := by
      have := frac_nn z (j+1)
      gcongr
      · exact knot_gap z
      exact frac_upper z l
    _ = ((p:ℝ)+2)*(s^(j+1)*b^(q-(j+1))*(max 1 r)^p) := by rw [pow_succ]; ring
    _ ≤ _ := by
      conv => rhs; rw [← Nat.add_sub_of_le (show j+1 ≤ q from l),pow_add]
      gcongr <;> simp

end Mech
end FeedbackProof
end
