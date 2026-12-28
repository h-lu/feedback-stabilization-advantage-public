module

public import FeedbackRates.Proofs.KnotPeriod

/-!
# Cyclic weights and the first moment of every window of groups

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

structure Cycle (p q : ℕ) (Z : ℕ → ℕ) : Prop where
  len : 0 < q
  zero : Z 0 = 0
  mono : Monotone Z
  period : ∀ i, Z (i+q) = Z i + p

def count (Z : ℕ → ℕ) (i j : ℕ) := Z (i+j) - Z i

structure Spin (a b r s : ℝ) (p q : ℕ) (Z : ℕ → ℕ) : Prop where
  ok : seriesData a b r s
  cyc : Cycle p q Z
  freq : (q:ℝ)*nu a b = p

theorem Cycle.last (h : Cycle p q Z) : Z q = p := by simpa [h.zero] using h.period 0

theorem Cycle.jump (h : Cycle p q Z) (i j : ℕ) : Z (i+j) = Z i + count Z i j :=
  (Nat.add_sub_of_le (h.mono (Nat.le_add_right i j))).symm

theorem Cycle.split (h : Cycle p q Z) (i j : ℕ) :
    count Z i (j+1) = count Z (i+1) j + count Z i 1 := by
  have u := h.jump i (j+1)
  have v := h.jump (i+1) j
  have w := h.jump i 1
  rw [show i+1+j=i+(j+1) by omega] at v
  omega

theorem Cycle.diff (h : Cycle p q Z) (i j : ℕ) : count Z (i+q) j = count Z i j := by
  rw [count,show i+q+j=i+j+q by omega,h.period,h.period]
  unfold count
  omega

theorem slide (e : ∀ i, f (i+q) = f i) (j : ℕ) :
    ∑ i ∈ Finset.range q, f (i+j) = ∑ i ∈ Finset.range q, f i := by
  have l := Finset.sum_range_add f q j
  have t := Finset.sum_range_add f j q
  simp only [add_comm q _,e] at l
  simp only [add_comm j _] at t
  rw [add_comm j q] at l
  linarith

def W (a b : ℝ) (Z : ℕ → ℕ) (i : ℕ) := (a^(Z i)*b^i)⁻¹
def total (a b : ℝ) (q : ℕ) (Z : ℕ → ℕ) := ∑ i ∈ Finset.range q, W a b Z i
def prob (a b : ℝ) (q : ℕ) (Z : ℕ → ℕ) (i : ℕ) := W a b Z i / total a b q Z
def avg (a b : ℝ) (q : ℕ) (Z : ℕ → ℕ) (j : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range q, prob a b q Z (i+j) * f i

def mean (a b r s : ℝ) (q : ℕ) (Z : ℕ → ℕ) (j : ℕ) :=
  avg a b q Z j (fun i => knot r s (count Z i j))

namespace Spin

variable (z : Spin a b r s p q Z)
include z

theorem power : a^p * b^q = 1 := (balance_iff z.ok _ _).mp z.freq
theorem decay : s^q*r^p < 1 := small_power z.ok z.freq z.cyc.len

theorem W_pos (i : ℕ) : 0 < W a b Z i :=
  inv_pos.mpr (mul_pos (pow_pos z.ok.pa _) (pow_pos z.ok.pb _))

theorem total_pos : 0 < total a b q Z :=
  Finset.sum_pos (fun i _ => z.W_pos i) (Finset.nonempty_range_iff.mpr z.cyc.len.ne')

theorem prob_pos (i : ℕ) : 0 < prob a b q Z i := div_pos (z.W_pos _) z.total_pos

theorem W_eq (i j : ℕ) : W a b Z (i+j) * (a^(count Z i j) * b^j) = W a b Z i := by
  rw [W,z.cyc.jump,pow_add,pow_add,W]
  have := z.ok.pa
  have := z.ok.pb
  field_simp

theorem W_period (i : ℕ) : W a b Z (i+q) = W a b Z i := by
  have t := z.W_eq i q
  simpa only [count,z.cyc.period,Nat.add_sub_cancel_left,z.power,mul_one] using t

theorem prob_period (i : ℕ) : prob a b q Z (i+q) = prob a b q Z i := by
  rw [prob,z.W_period,prob]

theorem prob_sum (j : ℕ) : ∑ i ∈ Finset.range q, prob a b q Z (i+j) = 1 := by
  rw [slide z.prob_period]
  unfold prob
  rw [← Finset.sum_div]
  exact div_self z.total_pos.ne'

theorem moment (j : ℕ) :
    avg a b q Z j (fun i => a^(count Z i j)) = (b^j)⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv₀ (pow_pos z.ok.pb j).ne',avg,Finset.sum_mul,← z.prob_sum 0]
  apply Finset.sum_congr rfl
  intro i _
  rw [prob,prob,Nat.add_zero,mul_assoc,div_mul_eq_mul_div,z.W_eq]

theorem affine (j : ℕ) (u v : ℝ) :
    avg a b q Z j (fun i => u + v * a^(count Z i j)) = u + v * (b^j)⁻¹ := by
  conv => rhs; rw [← z.moment j,← one_mul u,← z.prob_sum j]
  rw [avg,avg,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem piece_avg (j i : ℕ) :
    avg a b q Z j (fun m => piece a r s i (a^(count Z m j))) = piece a r s i ((b^j)⁻¹) := by
  simp only [piece,mul_sub,← add_sub_assoc]
  simp_rw [show ∀ y : ℝ, knot r s i + slope a r s i*y - slope a r s i*a^i =
    (knot r s i - slope a r s i*a^i) + slope a r s i*y from fun _ => by ring]
  exact z.affine _ _ _

end Spin

end Mech
end FeedbackProof
end
