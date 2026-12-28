module

public import FeedbackRates.Proofs.ConeJourney

/-!
# Realization of a rationally bounded evaluation family from any limiting slope pair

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
variable {R : Type} [CommRing R] {ι : Type} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

variable {U V : ℕ → Beam} {α θ : ℝ}

namespace Journey
variable (j : Journey a b r s c ε U V)
include j

theorem fast_tail (N : ℕ) (l : 0 < N) :
    Fast (fun n => (observe a b r s U V n).q) (fun n =>
      exp ((observe a b r s U V n).q * (ε*c/2 * N)) * ((observe a b r s U V n).remainder -
      (observe a b r s U V n).atF (sectionP (observe a b r s U V n).slope N))) := by
  have p := mul_pos (half_pos (mul_pos j.eps j.pos)) (Nat.cast_pos.mpr l : (0:ℝ) < N)
  apply ((Fast.decay j.g p).mul (tendsto_const_nhds (x := factor c))).of_le
  filter_upwards [j.pair,j.low] with n h m
  have k := sample_remainder j.data (j.frame n) j.pos h.1 h.2 N
    (mul_le_of_le_one_right (U n).positive.le j.one) ((le_div_iff₀' (U n).positive).mp m)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left k (Real.exp_pos _).le).trans
  rw [← mul_assoc,← Real.exp_add]
  apply le_of_eq
  rw [abs_of_pos (mul_pos (Real.exp_pos _) (factor_pos j.pos))]
  simp only [observe,sample]
  congr 2
  ring

theorem track (p : ε ≤ α) (q : ε ≤ θ)
    (t : Tendsto (fun n => (U n).tilt (V n) (nu a b)) atTop (𝓝 α))
    (w : Tendsto (fun n => (U n).aspect (V n)) atTop (𝓝 θ)) :
    Track (observe a b r s U V) α θ (ε*c/2) (rate a b r s) := by
  have a1 := j.eps.trans_le p
  have a2 := j.eps.trans_le q
  have l := j.less
  have b1 := half_pos (mul_pos j.eps j.pos)
  have r1 := rate_pos j.data
  refine ⟨a1,a2,b1,r1,?_,?_,j.g,t,j.tiny,j.size a1 a2 t w,cost_limit j.first r s,
    ?_,j.small_W,j.fast_tail⟩
  · linarith only [mul_le_of_le_one_left j.pos.le j.one,l,j.pos]
  · linarith only [mul_le_mul_of_nonneg_right q j.pos.le,
      mul_lt_mul_of_pos_right l a2,mul_pos j.pos a2]
  rw [mul_comm (rate _ _ _ _) θ]
  exact w.mul (cost_limit j.second r s)

theorem funded (d : Clears a b r s D) (u : Irrational (nu a b))
    (p : 1 ≤ H) (m : ∀ᶠ n in atTop, (U n).aspect (V n) ≤ H) :
    ∀ᶠ n in atTop, (observe a b r s U V n).Funded (H*height (nu a b) D) := by
  filter_upwards [j.pair,m] with n e k
  exact sample_cost j.data (j.frame n) d u j.pos e.1 e.2 p k

end Journey

end Cone
end FeedbackProof
end
