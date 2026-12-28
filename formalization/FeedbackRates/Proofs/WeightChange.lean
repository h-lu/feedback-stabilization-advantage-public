module

public import FeedbackRates.Proofs.SignedDrift

/-!
# A one-sided comparison of suffix weights under perturbation of the frequency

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

theorem Spin.Wsum (z : Spin a b r s p q Z) :
    ∑ i ∈ Finset.range q, W a b Z (i+1) = total a b q Z := slide z.W_period 1

theorem Spin.trans_eq (z : Spin a b r s p q Z) (t : Track r s q Z f) (u v : ℝ) :
    trans a b u v Z f q = total a b q Z * (v + u * value a b r s p q Z) := by
  rw [trans,mul_add,mul_left_comm _ u,← z.weighted t]
  conv => rhs; lhs; rw [← z.Wsum]
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem Spin.total_one (z : Spin a b r s p q Z) : 1 ≤ total a b q Z := by
  have k := Finset.single_le_sum (f := W a b Z) (fun i _ => (z.W_pos i).le)
    (Finset.mem_range.mpr z.cyc.len)
  simpa only [total,W,z.cyc.zero,pow_zero,mul_one,inv_one] using k

theorem Spin.start_le (z : Spin a b r s p q Z) (t : Track r s q Z f) :
    f 0 ≤ total a b q Z * value a b r s p q Z := by
  have l : ∑ i ∈ Finset.range q, W a b Z (i+1)*f (i+1) =
      ∑ i ∈ Finset.range q, W a b Z i*f i :=
    slide (f := fun i => W a b Z i*f i) (fun i => by rw [z.W_period,t.periodic]) 1
  rw [← z.weighted t,l]
  have k := Finset.single_le_sum (f := fun i => W a b Z i*f i)
    (fun i _ => mul_nonneg (z.W_pos i).le (t.nn i)) (Finset.mem_range.mpr z.cyc.len)
  simpa only [total,W,z.cyc.zero,pow_zero,one_mul,inv_one] using k

variable {B : ℝ} (z : Spin a B r s p q Z) (pb : 0 < b) (bb : b ≤ B)
include z pb bb

theorem W_pair (i : ℕ) (l : i ≤ q) :
    a^p*b^q*W a B Z i ≤ a^p*b^q*W a b Z i ∧ a^p*b^q*W a b Z i ≤ W a B Z i := by
  have pa := z.ok.pa
  have upp := z.ok.pb
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [W,W,inv_le_inv₀ (by positivity) (by positivity)]
    gcongr
  conv => rhs; rw [← one_mul (W _ _ _ _),← z.power]
  rw [W,W,← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [pow_add b,pow_add B]
  have g := pow_le_pow_left₀ pb.le bb m
  linarith only [mul_le_mul_of_nonneg_left g
    (show 0 ≤ a^p * a^(Z i) * b^i * B^i by positivity)]

theorem W_bound (i : ℕ) (l : i ≤ q) (x : ℝ) :
    a^p*b^q*W a b Z i * x ≤ W a B Z i * max (a^p*b^q*x) x := by
  obtain ⟨m,n⟩ := W_pair z pb bb i l
  rcases le_total x 0 with h|h
  · apply (mul_le_mul_of_nonpos_right m h).trans
    rw [mul_comm (a^p*b^q),mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (z.W_pos _).le
  exact (mul_le_mul_of_nonneg_right n h).trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (z.W_pos _).le)

theorem trans_bound (σ u v : ℝ) (t : Track r s q Z f) :
    σ * (a^p*b^q*trans a b u v Z f q) ≤
      total a B q Z * (max (a^p*b^q*(σ*v)) (σ*v) +
        max (a^p*b^q*(σ*u)) (σ*u) * value a B r s p q Z) := by
  rw [← z.trans_eq t,trans,trans,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i k
  have e := Finset.mem_range.mp k
  linarith only [W_bound z pb bb (i+1) e (σ*v),
    mul_le_mul_of_nonneg_right (W_bound z pb bb (i+1) e (σ*u)) (t.nn (i+1))]

end Mech
end FeedbackProof
end
