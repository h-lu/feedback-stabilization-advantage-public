module

public import FeedbackRates.Proofs.ConeTrack

/-!
# Scaled evaluation of an auxiliary polynomial and its first surviving coefficient

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {s : ℕ → Datum} {a v b c H : ℝ} {P : Pattern D} {F : Poly}

namespace Track
variable (h : Track s a v b c)
include h

theorem replace (P : Pattern D) (u : Irrational a) (p : 0 < N) :
    Fast (fun n => (s n).q) (fun n => exp ((s n).q * (b * N)) *
      ((s n).atP P - (s n).atF (expand P (sectionP a N)))) := by
  let F := sectionP a N
  have z (t : Slot D) := ((h.coef_lim (P t)).mul
    ((h.xl.pow (xy t.1).1).mul (h.yl.pow (xy t.1).2)))
  have m (t : Slot D) := ((h.stable u N p).power_error h.w (h.poly_lim F) t.2.val).mul (z t)
  have k := Fast.finite Finset.univ _ (fun t _ => m t)
  apply k.congr
  filter_upwards with n
  simp only [Datum.atP,Datum.atF,expand_output,output,Datum.atC,mono,← Finset.sum_sub_distrib,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  ring

theorem small_value (l : low F N) :
    Fast (fun n => (s n).q) (fun n => exp ((s n).q * (b * N)) * (s n).atF F) := by
  simp only [Datum.evalF,Finset.mul_sum]
  apply Fast.finite F.coeff.support
  intro i t
  have g : ¬ i ≤ (N,N) := fun w => Finsupp.mem_support_iff.mp t (l _ w)
  have r : b*N < c*wt 1 v i := by
    rw [wt_formula,mul_one,mul_add,mul_comm c,← mul_assoc, mul_comm c (i.2:ℝ),mul_assoc]
    have x := h.left
    have y := h.right
    have z := h.pb
    have f : (N < i.1 ∨ N < i.2) := by
      by_contra! u
      exact g ⟨u.1,u.2⟩
    rcases f with w|w
    · have t : (N:ℝ) < i.1 := by exact_mod_cast w
      nlinarith [Nat.cast_nonneg (α := ℝ) i.2]
    have t : (N:ℝ) < i.2 := by exact_mod_cast w
    nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
  apply ((Fast.varying h.grow (sub_pos.mpr r) ((h.rate i).sub_const (b*N))).mul
    (h.coef_lim (F.coeff i))).congr
  filter_upwards with n
  rw [show -((s n).q * ((s n).exponent i - b*N)) =
    (s n).q*(b*N) + -((s n).q * (s n).exponent i) by ring,Real.exp_add]
  ring

theorem small_output (l : low (expand P (sectionP a N)) N) (u : Irrational a) (p : 0 < N) :
    Fast (fun n => (s n).q) (fun n => exp ((s n).q * (b * N)) * (s n).atP P) :=
  ((h.replace P u p).add (h.small_value l)).congr (Eventually.of_forall fun n => by ring)

theorem leading (g : Initial (wt 1 v) F i) :
    Fast (fun n => (s n).q) (fun n => exp ((s n).q * (s n).exponent i) * (s n).atF F -
      (s n).atC (F.coeff i)) := by
  classical
  let S := F.coeff.support.erase i
  have t (j) (hj : j ∈ S) := ((Fast.varying h.grow
    (sub_pos.mpr (mul_lt_mul_of_pos_left (g.lt j (Finset.mem_erase.mp hj).2
      (Finset.mem_erase.mp hj).1) h.pc))
    ((h.rate j).sub (h.rate i))).mul (h.coef_lim (F.coeff j)))
  apply (Fast.finite S _ t).congr
  filter_upwards with n
  rw [Datum.evalF,← Finset.add_sum_erase _ _ g.mem,mul_add,
    mul_left_comm _ ((s n).atC _),Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne',
    mul_one,add_sub_cancel_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show -((s n).q*((s n).exponent j-(s n).exponent i)) =
    (s n).q*(s n).exponent i + -((s n).q*(s n).exponent j) by ring,Real.exp_add]
  ring

end Track

end Cone
end FeedbackProof
end
