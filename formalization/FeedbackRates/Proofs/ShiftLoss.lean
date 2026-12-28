module

public import FeedbackRates.Proofs.HoleSteps

/-!
# The prescribed number of shifts suffices at the scale in the statement

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
namespace Net
open MeasureTheory
variable {n k : ℕ} {X Y : Set ℝ} {M γ R η ρ : ℝ}

def exponentAt (γ : ℝ) (i : ℕ) := delta γ * (3/2)^i

def remaining (γ R : ℝ) (i : ℕ) := eta γ R * R^(-exponentAt γ i)

def width (M γ R : ℝ) := eta γ R / (100*M*stages γ)

def shiftCost (M γ : ℝ) := 100*M^2*(stages γ:ℝ)^2

theorem delta_pos (pg : 0 < γ) : 0 < delta γ := by unfold delta; positivity

theorem exp_ge (pg : 0 < γ) (i : ℕ) : delta γ ≤ exponentAt γ i :=
  le_mul_of_one_le_right (delta_pos pg).le (one_le_pow₀ (by norm_num))

theorem stage_count (pg : 0 < γ) : 4 ≤ exponentAt γ (stages γ) := by
  have p := delta_pos pg
  have h := Real.log_pos (show (1:ℝ) < 3/2 by norm_num)
  have l := (div_le_iff₀ h).mp (Nat.le_ceil (Real.log (4/delta γ) / Real.log (3/2)))
  unfold exponentAt
  rw [mul_comm,← div_le_iff₀ p,← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_pow]
  exact l

theorem stages_pos (pg : 0 < γ) (b : γ ≤ 1/2) : 0 < stages γ := by
  by_contra! n
  have e := stage_count pg
  rw [exponentAt,Nat.eq_zero_of_le_zero n,pow_zero,mul_one,delta] at e
  nlinarith

theorem rem_pos (pr : 0 < R) (γ : ℝ) (i : ℕ) : 0 < remaining γ R i :=
  mul_pos (eta_pos γ pr) (Real.rpow_pos_of_pos pr _)

theorem rem_sq (hr : 1 ≤ R) (pg : 0 < γ) {d : ℝ} (i : ℕ) :
    (remaining γ R i)^2 / |d| ≤
      (eta γ R / |d| * R^(-delta γ / 2)) * remaining γ R (i+1) := by
  have pr := zero_lt_one.trans_le hr
  have p := eta_pos γ pr
  have e : -exponentAt γ i + -exponentAt γ i ≤ -delta γ/2 + -exponentAt γ (i+1) := by
    have a : exponentAt γ (i+1) = exponentAt γ i * (3/2) := by
      rw [exponentAt,exponentAt,pow_succ,mul_assoc]
    linarith [exp_ge pg i]
  have b := Real.rpow_le_rpow_of_exponent_le hr e
  rw [Real.rpow_add pr,Real.rpow_add pr] at b
  unfold remaining
  convert! mul_le_mul_of_nonneg_left b (show 0 ≤ (eta γ R)^2 / |d| by positivity) using 1 <;> ring

theorem rem_last (pg : 0 < γ) (hr : 10 ≤ R) :
    remaining γ R (0+stages γ) < eta γ R/(200*R) := by
  have h : 1 ≤ R := by linarith
  have p := zero_lt_one.trans_le h
  rw [zero_add,remaining]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le h (neg_le_neg (stage_count pg))) (eta_pos γ p).le)
  rw [Real.rpow_neg p.le,show (4:ℝ) = ((4:ℕ) : ℝ) by norm_num,Real.rpow_natCast,← div_eq_mul_inv]
  apply div_lt_div_of_pos_left (eta_pos γ p) (by positivity)
  have b := pow_le_pow_left₀ (show (0:ℝ) ≤ 10 by norm_num) hr 3
  rw [pow_succ R 3]
  exact mul_lt_mul_of_pos_right (by linarith) p

theorem width_bounds (pm : 2 ≤ M) (pg : 0 < γ) (g : γ ≤ 1/2) (pr : 0 < R)
    {l h : ℝ} (lo : 1/M ≤ h-l) (hi : h-l ≤ 2*M) :
    let d := width M γ R * (l-h)
    d < 0 ∧ (stages γ:ℝ)*(2*|d|) ≤ eta γ R ∧
      stages γ*(eta γ R/|d|) ≤ shiftCost M γ := by
  have m : 0 < M := by linarith
  have j : 0 < (stages γ:ℝ) := by exact_mod_cast stages_pos pg g
  have p := eta_pos γ pr
  have a := lt_of_lt_of_le (by positivity) lo
  have pw : 0 < width M γ R := by unfold width; positivity
  have e : |width M γ R * (l-h)| = width M γ R * (h-l) := by
    rw [abs_mul,abs_of_pos pw,abs_of_neg (by linarith)]; ring
  refine ⟨mul_neg_of_pos_of_neg pw (by linarith),?_,?_⟩
  · rw [e]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi pw.le) (by norm_num : (0:ℝ) ≤ 2)) j.le)
    unfold width
    field_simp
    linarith
  rw [e]
  apply le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left p.le
    (mul_pos pw (by positivity)) (mul_le_mul_of_nonneg_left lo pw.le)) j.le)
  unfold width shiftCost
  apply le_of_eq
  field_simp


theorem choose_pair (hY : massY Y M γ R) :
    ∃ l ∈ Y, ∃ h ∈ Y, 1/M ≤ h-l ∧ h-l ≤ 2*M := by
  obtain ⟨-,b,⟨y,hy,z,hz,s⟩,-⟩ := hY
  rcases le_total y z with e|e
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at s
    exact ⟨y,hy,z,hz,by linarith,by linarith [(b hy).1,(b hz).2]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at s
  exact ⟨z,hz,y,hy,s,by linarith [(b hz).1,(b hy).2]⟩

def fine (γ R : ℝ) := eta γ R/(200*R)

theorem fine_bounds (h : 1 ≤ R) (γ : ℝ) :
    0 < fine γ R ∧ fine γ R ≤ eta γ R/2 ∧ 2*fine γ R ≤ eta γ R/(50*R) := by
  have p := zero_lt_one.trans_le h
  have a := eta_pos γ p
  unfold fine
  refine ⟨by positivity,div_le_div_of_nonneg_left a.le (by norm_num) (by linarith),?_⟩
  field_simp
  linarith

theorem shifts_done (pm : 2 ≤ M) (pg : 0 < γ) (g : γ ≤ 1/2) (hr : 10 ≤ R)
    {Z H : Set ℝ} {E : Set (Vec (stages γ))} (me : MeasurableSet E)
    (acc : accepts E Z Y (eta γ R) R (width M γ R)) (hY : massY Y M γ R)
    (mH : MeasurableSet H) (fin : volume H ≠ ⊤)
    {a b c : ℝ} (vol : volume.real H ≤ eta γ R * R^(-delta γ))
    (cov : covers Z a b c (fine γ R) H)
    (room : 2 * eta γ R ≤ b-a) :
    1 - shiftCost M γ * R^(-delta γ / 2) ≤ prob E := by
  have h : 1 ≤ R := by linarith
  have pr := zero_lt_one.trans_le h
  obtain ⟨l,lo,t,hi,low,high⟩ := choose_pair hY
  obtain ⟨neg,len,cb⟩ := width_bounds pm pg g pr low high
  obtain ⟨-,fr,fi⟩ := fine_bounds h γ
  let d := width M γ R * (l-t)
  have p := eta_pos γ pr
  have vol' : volume.real H ≤ remaining γ R 0 := by simpa [remaining,exponentAt] using vol
  have e := shifts lo hi neg rfl fr fi (remaining γ R) (rem_pos pr _) (C := eta γ R / |d| * R^(-delta γ/2))
    (by positivity) (rem_sq h pg) 0 _ (rem_last pg hr) me acc mH fin vol' cov (by linarith)
  apply le_trans _ e
  rw [← mul_assoc]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right cb (by positivity)) _

end Net
end FeedbackProof
end
