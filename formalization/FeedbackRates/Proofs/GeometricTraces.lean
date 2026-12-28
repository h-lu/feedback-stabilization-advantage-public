module

public import FeedbackRates.Proofs.MechanicalPrefix

/-!
# A common denominator for each exponential part of the periodic interpolation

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

def scaleD (u v : ℕ) (j k : ℕ) := (u:ℝ)^j * (v:ℝ)^k

def part (u v : ℕ) (f : ℕ → ℕ) (j : ℕ) := (scaleD u v (j+1) (f j))⁻¹

variable {U V : ℕ} (hu : 4 ≤ U) (hv : 1 ≤ V)

theorem scale_mul (U V j i l k : ℕ) :
    scaleD U V (j+i) (l+k) = scaleD U V j l * scaleD U V i k := by
  simp only [scaleD,pow_add]
  ring

include hu hv

theorem scale_le (j k : ℕ) : 4^j ≤ scaleD U V j k := by
  have z : (4:ℝ) ≤ U := by exact_mod_cast hu
  have e : (1:ℝ) ≤ V := by exact_mod_cast hv
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) z j).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ e))

theorem scale_gt (l : 0 < j) (k : ℕ) : 1 < scaleD U V j k :=
  (one_lt_pow₀ (by norm_num : (1:ℝ)<4) l.ne').trans_le (scale_le hu hv _ _)

theorem part_nn (f : ℕ → ℕ) (j : ℕ) : 0 ≤ part U V f j :=
  (inv_pos.mpr (zero_lt_one.trans (scale_gt hu hv (Nat.succ_pos _) _))).le

theorem sum_part (f : ℕ → ℕ) : Summable (part U V f) := by
  apply Summable.of_nonneg_of_le (part_nn hu hv f) _ (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num))
  intro j
  rw [part,one_div,inv_pow]
  simpa only [one_div] using (one_div_le_one_div_of_le (by positivity : (0:ℝ) < 4^j)
    ((pow_le_pow_right₀ (by norm_num) (Nat.le_succ j)).trans
      (scale_le hu hv (j+1) (f j))))

variable {J : ℕ} (g : Good x p q J)
include g

theorem prefix_int (hj : j < q) :
    scaleD U V q p * part U V (extIdx x p q) j =
      ((U^(q-(j+1))*V^(p-idx x j) : ℕ) : ℝ) := by
  have p' := g.bound hj
  have e : j+1+(q-(j+1)) = q := by omega
  have v : idx x j + (p-idx x j) = p := by omega
  have t := scale_mul U V (j+1) (q-(j+1)) (idx x j) (p-idx x j)
  rw [e,v] at t
  rw [t,part,initial hj,mul_comm,← mul_assoc,inv_mul_cancel₀
    (zero_lt_one.trans (scale_gt hu hv (Nat.succ_pos j) _)).ne',one_mul]
  simp [scaleD]

theorem part_int :
    ∃ m : ℤ, (scaleD U V q p - 1) * (∑' j, part U V (extIdx x p q) j) = m := by
  let A := scaleD U V q p
  let f := part U V (extIdx x p q)
  have t : Summable f := sum_part hu hv _
  have recu (j : ℕ) : A * f (j+q) = f j := by
    dsimp [f,A,part]
    rw [g.shift,show j+q+1=j+1+q by omega,scale_mul,mul_inv_rev,
      mul_inv_cancel_left₀ (zero_lt_one.trans (scale_gt hu hv g.hq p)).ne']
  have h : A * (∑' j, f (j+q)) = ∑' j, f j := by rw [← tsum_mul_left]; simp_rw [recu]
  let M (j : ℕ) := (U^(q-(j+1))*V^(p-idx x j) : ℕ)
  have e : A * (∑ j ∈ Finset.range q, f j) = ((∑ j ∈ Finset.range q, M j : ℕ):ℝ) := by
    rw [Finset.mul_sum,Nat.cast_sum]
    exact Finset.sum_congr rfl fun j hj => prefix_int hu hv g (Finset.mem_range.mp hj)
  refine ⟨↑(∑ j ∈ Finset.range q, M j : ℕ),?_⟩
  rw [Int.cast_natCast,← e]
  change (A-1) * (∑' j, f j) = _
  linarith only [h,congrArg (A * ·) (t.sum_add_tsum_nat_add q)]

end SpecialEnd
end FeedbackProof
end
