module

public import FeedbackRates.Proofs.TraceTail

/-!
# The third-point series and strictness of the selected affine branch

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace SpecialEnd
open Real (log exp)
variable {a b r s c d' u v x y z : ℝ} {i j l n p q : ℕ}
open Mech

def ξ := nu 4 (1/3)

theorem valid : seriesData 4 (1/3) (1/3) (1/12) := by
  have t : 0 < ξ := by
    unfold ξ nu
    norm_num
    exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
  exact (mul_le_of_le_one_right (by norm_num) (Real.rpow_le_one
    (by norm_num) (by norm_num) t.le)).trans_lt (by norm_num)

theorem logs : ξ = log 3 / log 4 := by norm_num [ξ,nu]

theorem half : 1/2 < ξ := by
  rw [logs,lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 4))]
  have e := Real.log_lt_log (by norm_num : (0:ℝ)<4) (by norm_num : (4:ℝ) < 3^2)
  rw [Real.log_pow] at e
  push_cast at e
  linarith

theorem upper : ξ < 1 := by
  rw [logs,div_lt_one (Real.log_pos (by norm_num : (1:ℝ)<4))]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem irr : Irrational ξ := by
  by_contra r
  obtain ⟨p,q,e,_,f⟩ := positive_rat valid.freq r
  have g : (4:ℝ)^p = 3^q := by
    rw [← Real.rpow_natCast,← f,valid.power]
    simp [one_div]
  have u : (4:ℕ)^p = 3^q := by exact_mod_cast g
  have d : 2 ∣ 3^q := u ▸ dvd_pow (by decide : 2 ∣ 4) e.ne'
  exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow d)

theorem strict_idx (j : ℕ) : (idx ξ j : ℝ) < ((j+1:ℕ):ℝ)*ξ :=
  (idx_le ξ valid.freq j).lt_of_ne (fun e => (negative_irr (Nat.succ_pos j) e.symm) irr)

theorem third_max (j i : ℕ) (ne : i ≠ idx ξ j) :
    piece 4 (1/3) (1/12) i (((1/3:ℝ) ^ (j+1))⁻¹) < atKnot 4 (1/3) (1/3) (1/12) (j+1) := by
  have B : bend 4 (1/3) = 1 := by norm_num [bend]
  rcases lt_or_gt_of_ne ne with l|l
  · have x : (4:ℝ)^(i+1) < ((1/3:ℝ)^(j+1))⁻¹ := by
      rw [← valid.power,← Real.rpow_natCast 4 (i+1)]
      exact Real.rpow_lt_rpow_of_exponent_lt valid.a1
        ((Nat.cast_le.mpr (show i+1 ≤ idx ξ j from l)).trans_lt (strict_idx j))
    simpa only [B,one_mul] using (to_right valid x).trans_le (maximum_knot valid _ _)
  cases i with
  | zero => omega
  | succ i =>
    have x : ((1/3:ℝ)^(j+1))⁻¹ < (4:ℝ)^(i+1) :=
      (valid.window (j+1)).2.trans_le (pow_le_pow_right₀ valid.a1.le l)
    simpa only [B,one_mul] using (to_left valid x).trans_le (maximum_knot valid _ _)

def score (f : ℕ → ℕ) (j : ℕ) := 11 * part 12 3 f j - 2 * part 4 12 f j

theorem score_value (f : ℕ → ℕ) (j : ℕ) :
    score f j = (9:ℝ) / (12^(j+1)) * piece 4 (1/3) (1/12) (f j) (((1/3:ℝ) ^ (j+1))⁻¹) := by
  norm_num [score,part,scaleD,piece,Mech.slope,knot,pow_succ]
  rw [show (12:ℝ) = 4*3 by norm_num]
  simp only [mul_pow,div_pow,one_pow]
  field_simp
  ring

theorem selected (j : ℕ) :
    score (idx ξ) j = (9/12:ℝ)*summand 4 (1/3) (1/3) (1/12) j := by
  rw [score_value,summand,at_piece valid]
  unfold idx ξ
  rw [pow_succ,div_pow (1:ℝ) 12,one_pow]
  ring

theorem strict_score {f : ℕ → ℕ} (e : f j ≠ idx ξ j) :
    score f j < score (idx ξ) j := by
  rw [score_value,selected,summand,← mul_assoc,← show (9:ℝ) / (12^(j+1)) = 9/12*(1/12)^j by
    rw [pow_succ,div_pow,one_pow]; ring]
  exact mul_lt_mul_of_pos_left (third_max _ _ e) (by positivity)

end SpecialEnd
end FeedbackProof
end
