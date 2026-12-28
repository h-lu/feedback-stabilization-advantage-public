module

public import FeedbackRates.Proofs.GoodPeriods

/-!
# The periodic extension coincides through more than two periods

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

def idx (x : ℝ) (j : ℕ) := ⌊((j+1:ℕ):ℝ)*x⌋₊

def extIdx (x : ℝ) (p q j : ℕ) := idx x (j%q) + (j/q)*p

theorem idx_le (x : ℝ) (hx : 0 < x) (j : ℕ) : (idx x j : ℝ) ≤ ((j+1:ℕ):ℝ)*x :=
  Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx.le)

theorem below_idx (x : ℝ) (j : ℕ) : ((j+1:ℕ):ℝ)*x < idx x j + 1 :=
  Nat.lt_floor_add_one _

theorem idx_mono (hx : 0 < x) : Monotone (idx x) := by
  intro m n e
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right e 1) hx.le)

variable {J : ℕ} (g : Good x p q J)
include g

theorem Good.block (hi : 0 < i) (lo : i ≤ q+J) :
    ⌊((i+q:ℕ):ℝ)*x⌋₊ = ⌊(i:ℝ)*x⌋₊ + p := by
  let y := ⌊(i:ℝ)*x⌋₊
  have ip : (0:ℝ) < i := by exact_mod_cast hi
  have qp : (0:ℝ) < q := by exact_mod_cast g.hq
  have l : (y:ℝ) ≤ (i:ℝ)*x := Nat.floor_le (mul_pos ip g.pos).le
  have u : (i:ℝ)*x < (y:ℝ)+1 := Nat.lt_floor_add_one _
  apply Nat.floor_eq_on_Ico
  change ((i+q:ℕ):ℝ)*x ∈ Ico ((y+p:ℕ):ℝ) (((y+p:ℕ):ℝ)+1)
  push_cast
  constructor
  · by_contra! h
    have a : (q:ℝ)*x-p < 0 := by linarith
    have b := g.stable lo y (by
      rw [abs_of_neg a,abs_of_nonneg (sub_nonneg.mpr l)]; linarith)
    exact (mul_neg_of_pos_of_neg ip a).not_ge (b ▸ mul_nonneg qp.le (sub_nonneg.mpr l))
  by_contra! h
  have a : 0 < (q:ℝ)*x-p := by linarith
  have m : (i:ℝ)*x-((y+1:ℕ):ℝ) < 0 := by push_cast; linarith
  have b := g.stable lo (y+1) (by rw [abs_of_neg m,abs_of_pos a]; push_cast; linarith)
  exact (mul_pos ip a).not_ge (b ▸ (mul_neg_of_pos_of_neg qp m).le)

theorem Good.bound (hj : j < q) : idx x j ≤ p := by
  have e := (idx_le x g.pos j).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show j+1 ≤ q from hj)) g.pos.le)
  have l : (idx x j:ℝ) < ((p+1:ℕ):ℝ) := by
    push_cast
    linarith [(abs_lt.mp g.small).2]
  exact Nat.le_of_lt_succ (by exact_mod_cast l)

theorem Good.shift (j : ℕ) : extIdx x p q (j+q) = extIdx x p q j+p := by
  simp [extIdx,Nat.add_div_right _ g.hq,add_mul,add_assoc]

omit g in
theorem initial (e : j < q) : extIdx x p q j = idx x j := by
  simp [extIdx,Nat.mod_eq_of_lt e,Nat.div_eq_of_lt e]

theorem Good.start (hj : j < 2*q+J) : extIdx x p q j = idx x j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases h : j < q
    · exact initial h
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    have d := g.hq
    rw [Nat.add_comm,g.shift,ih m (by omega) (by omega),idx,idx,show m+q+1=m+1+q by omega,
      g.block (by omega) (by omega)]

theorem Good.diff : ∃ j, extIdx x p q j ≠ idx x j := by
  have k : (q:ℝ)*x ≠ p := fun e => (negative_irr g.hq e) g.irr
  obtain ⟨m,lm⟩ := exists_nat_gt (1 / |(q:ℝ)*x-p|)
  have z := (div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr k))).mp lm
  refine ⟨m*q,?_⟩
  intro e
  have l : extIdx x p q (m*q) = idx x 0 + m*p := by
    simp [extIdx,Nat.mul_div_cancel _ g.hq]
  have w := idx_le _ g.pos (m*q)
  have u := below_idx x (m*q)
  rw [← e,l] at w u
  have s := idx_le _ g.pos 0
  have t := below_idx x 0
  push_cast at w u s t
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),← abs_mul] at z
  exact z.not_ge (abs_le.mpr (by constructor <;> linarith))

end SpecialEnd
end FeedbackProof
end
