module

public import FeedbackRates.Proofs.CycleEnds

/-!
# The periodic middle coordinate and its weighted recurrence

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

def liftZ (r : ℝ) (n : ℕ) (y : ℝ) := r ^ n * y + if r = 1 then (n:ℝ) else 0
def liftO (r s : ℝ) (y : ℝ) := s*y + if r = 1 then 0 else 1

theorem lift_zero (r y : ℝ) : liftZ r 0 y = y := by simp [liftZ]

theorem lift_add (r : ℝ) (i j : ℕ) (y : ℝ) :
    liftZ r (i+j) y = liftZ r i (liftZ r j y) := by
  by_cases h : r = 1
  · simp [h,liftZ]; ring
  simp [h,liftZ,pow_add,mul_assoc]

theorem lift_step (r s y : ℝ) (i : ℕ) :
    liftZ r i (liftO r s y) = s * liftZ r i y + knot r s i := by
  by_cases h : r = 1
  · simp [h,liftZ,liftO,knot]; ring
  simp [h,liftZ,liftO,knot]; ring

def follow (r s : ℝ) (Z : ℕ → ℕ) (v : ℝ) : ℕ → ℝ
  | 0 => v
  | i+1 => liftZ r (count Z i 1) (liftO r s (follow r s Z v i))

structure Track (r s : ℝ) (q : ℕ) (Z : ℕ → ℕ) (f : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ f i
  periodic : ∀ i, f (i+q) = f i
  step : ∀ i, f (i+1) = liftZ r (count Z i 1) (liftO r s (f i))

theorem follow_nn (h : seriesData a b r s) (Z : ℕ → ℕ) (l : 0 ≤ v) (i : ℕ) :
    0 ≤ follow r s Z v i := by
  induction i with
  | zero => exact l
  | succ i ih =>
    have := h.pr
    have := h.ps
    rw [follow,liftZ,liftO]
    split <;> positivity

theorem follow_linear (z : Cycle p q Z) (r s v : ℝ) (i : ℕ) :
    follow r s Z v i = s^i * r^(Z i) * v + follow r s Z 0 i := by
  induction i with
  | zero => simp [follow,z.zero]
  | succ i ih =>
    simp only [follow,ih]
    rw [z.jump i 1,pow_add,pow_succ]
    unfold liftZ liftO
    ring

theorem Spin.track (z : Spin a b r s p q Z) : ∃ f, Track r s q Z f := by
  let y := follow r s Z 0 q / (1-s^q*r^p)
  have t := sub_pos.mpr z.decay
  refine ⟨follow r s Z y,follow_nn z.ok _ (div_nonneg (follow_nn z.ok _ le_rfl _) t.le),?_,
    fun _ => rfl⟩
  intro i
  induction i with
  | zero =>
    rw [zero_add,follow_linear z.cyc r s y,z.cyc.last]
    change _ = y
    have k : y * (1-s^q*r^p) = follow r s Z 0 q := div_mul_cancel₀ _ t.ne'
    linarith
  | succ i ih =>
    rw [show i.succ+q=i+q+1 by omega,follow,z.cyc.diff,ih]
    rfl

def potential (a b r : ℝ) (q : ℕ) (Z : ℕ → ℕ) (f : ℕ → ℝ) (j : ℕ) :=
  avg a b q Z j fun i => liftZ r (count Z i j) (f i)

namespace Spin

variable (z : Spin a b r s p q Z)
include z

theorem drop (t : Track r s q Z f) (j : ℕ) :
    potential a b r q Z f j = s * potential a b r q Z f (j+1) + mean a b r s q Z (j+1) := by
  let g (i : ℕ) := prob a b q Z (i+j) * liftZ r (count Z i j) (f i)
  have e (i) : g (i+q) = g i := by
    unfold g
    rw [show i+q+j=i+j+q by omega,z.prob_period,z.cyc.diff,t.periodic]
  rw [potential,avg,← slide e 1,potential,avg,mean,avg,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold g
  rw [show i+1+j=i+(j+1) by omega,t.step,← lift_add,← z.cyc.split,lift_step]
  ring

theorem full_period (f : ℕ → ℝ) :
    potential a b r q Z f q =
      r^p * potential a b r q Z f 0 + (if r = 1 then (p:ℝ) else 0) := by
  let C := if r = 1 then (p:ℝ) else 0
  have k : ∑ i ∈ Finset.range q, prob a b q Z i * C = C := by
    rw [← Finset.sum_mul]
    simpa only [add_zero,one_mul] using congrArg (· * C) (z.prob_sum 0)
  simp only [potential,avg,z.prob_period,Nat.add_zero,count,z.cyc.period,Nat.add_sub_cancel_left,
    Nat.sub_self,lift_zero]
  conv => rhs; rhs; change C; rw [← k]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by unfold C liftZ; ring

theorem potential_eq (t : Track r s q Z f) :
    potential a b r q Z f 0 = value a b r s p q Z := by
  have e : ∑ j ∈ Finset.range q, s^j * mean a b r s q Z (j+1) =
      potential a b r q Z f 0 - s^q*potential a b r q Z f q := by
    have w := Finset.sum_range_sub (fun j => -(s^j*potential a b r q Z f j)) q
    rw [pow_zero,one_mul,neg_sub_neg] at w
    rw [← w]
    apply Finset.sum_congr rfl
    intro j _
    rw [z.drop t j,pow_succ]; ring
  rw [value,eq_div_iff (sub_pos.mpr z.decay).ne',e,z.full_period]
  ring

theorem weighted (t : Track r s q Z f) :
    ∑ i ∈ Finset.range q, W a b Z (i+1)*f (i+1) = total a b q Z * value a b r s p q Z := by
  have e (i) : W a b Z (i+q)*f (i+q) = W a b Z i*f i := by rw [z.W_period,t.periodic]
  rw [slide (f := fun i => W a b Z i*f i) e 1,← z.potential_eq t,potential,avg,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_zero,show count Z i 0 = 0 by simp [count],lift_zero,prob,
    ← mul_assoc,mul_div_cancel₀ _ z.total_pos.ne']

end Spin

end Mech
end FeedbackProof
end
