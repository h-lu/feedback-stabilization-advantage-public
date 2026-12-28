module

public import FeedbackRates.Proofs.ConeHeight

/-!
# A height bound independent of the rational ray and the sign of the approximation

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

def height (x : ℝ) (D : ℕ) := 1 + 23 * (x+3) * log D

theorem log_nn (p : 0 < D) : 0 ≤ log D := Real.log_nonneg (Nat.one_le_cast.mpr p)

theorem height_pos (q : 0 < x) (p : 0 < D) : 0 < height x D := by
  have := log_nn p
  unfold height
  positivity

theorem Frame.span_bound (f : Frame x σ A B) :
    (A.span:ℝ) ≤ A.q*(x+3) := by
  have g := abs_lt.mp f.small
  unfold Beam.err at g
  unfold Beam.span
  push_cast
  linarith [A.unit]

theorem Frame.height_bound (f : Frame x σ A B) (p : 0 < D) :
    23*A.span*log D ≤ A.q * height x D := by
  have k := mul_le_mul_of_nonneg_right f.span_bound (log_nn p)
  unfold height
  linarith only [k,A.positive]

namespace Clears
variable (d : Clears a b r s D) (h : seriesData a b r s)
include d

theorem basic (f : Frame x σ A B) :
    Budget (A.q*height x D) (A.base r s) ∧ Budget (A.q*height x D) (A.twist a b) := by
  have e : ↑(2*A.span)*(log D) ≤ A.q * height x D := by
    apply le_trans _ (f.height_bound d.pos)
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) A.span])
      (log_nn d.pos)
  exact ⟨((d.base A).budget d.pos).mono e,((d.twist A).budget d.pos).mono e⟩

include h

theorem normalized (u : Irrational (nu a b)) (f : Frame (nu a b) σ A B)
    (p : 0 < c) (e : A.Decays a b r s (2*c)) (g : B.Decays a b r s (2*c)) :
    Budget (A.q*height (nu a b) D) (W a b r s σ A B) :=
  (d.residual h u f p e g).mono (f.height_bound d.pos)

end Clears

def cap (H c : ℝ) := 1 + (H + |log (factor c)|)/c

theorem cap_le (p : 0 < H) (t : 0 < c) : 1 ≤ cap H c := by
  unfold cap
  exact le_add_of_nonneg_right (by positivity)

theorem cap_pos (p : 0 < H) (t : 0 < c) : 0 < cap H c := zero_lt_one.trans_le (cap_le p t)

theorem constrain (p : 0 < c) (l : 1 ≤ x) (m : 0 < y) (r : Budget (x*H) y)
    (u : y ≤ exp (-(ε*c))*factor c) : ε ≤ x * cap H c := by
  have a := r.bound m.ne'
  rw [abs_of_pos m] at a
  have g := a.trans (mul_le_mul_of_nonneg_left u (Real.exp_pos _).le)
  have k := Real.exp_log (factor_pos p)
  conv_rhs at g => rhs; rhs; rw [← k]
  rw [← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff] at g
  have j := (le_abs_self (log (factor c))).trans
    (le_mul_of_one_le_left (abs_nonneg _) l)
  rw [cap,mul_add,mul_one,← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ p]
  linarith only [j,g,mul_nonneg (zero_lt_one.trans_le l).le p.le]

end Cone
end FeedbackProof
end
