module

public import FeedbackRates.Proofs.DisplacementLimit

/-!
# One-sided pairing tests at every rational critical ratio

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

open Couple Pivot
variable {T : Family 2 3} {X Y w R : Word 2} {L' V : Vec 3}

theorem control_rat (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0)
    (i : ¬ Irrational (nu a b)) (g : ¬ chartGain a b r s c d' u v) :
    ∃ l y σ, Test (chart a b r s c d' u v) l y σ := by
  obtain ⟨p,q,pp,pq,k⟩ := positive_rat h.freq i
  obtain ⟨X,Y,l,y,z,e⟩ := opposite h k pp pq c d' u v
  change ¬ bothSigns ((fun x => v+u*amp r c d'*x) '' interval a b r s) at g
  obtain ⟨σ,o,t⟩ := (not_both _).mp g
  rw [Set.forall_mem_image] at t
  refine ⟨l,y,σ,z.la,z.xb,o,?_⟩
  intro w
  obtain ⟨R,d,j⟩ := opening pp pq ((balance_iff h _ _).mp k) w
  rw [height_append] at j
  have close (n) : height a b (closeWord X Y w R n) = 1 := by
    simp only [closeWord,height_append,height_pow]
    calc
      _ = (height a b X * height a b Y)^n * (height a b w*height a b R) := by rw [mul_pow]; ring
      _ = 1 := by rw [e,j,one_pow,one_mul]
  have ht : 0 < height a b R := mul_pos (pow_pos h.pa _) (pow_pos h.pb _)
  have f := (disp_lim z w R).const_mul σ
  simp only [pairing,chart_D,chart_top] at f
  rw [← mul_assoc] at f
  apply nonneg_of_mul_nonneg_left _ ht
  apply ge_of_tendsto f
  filter_upwards with n
  have E : ∃ d, closeWord X Y w R n = d ++ [1] := by
    obtain ⟨d,rfl⟩ := d
    rw [closeWord,← List.append_assoc]
    exact ⟨_,rfl⟩
  rw [mul_left_comm]
  have a' := z.high
  rw [chart_top] at a'
  exact mul_nonneg (pow_nonneg (inv_pos.mpr (zero_lt_one.trans a')).le n)
    (gainless_period h m t E (close n))

end Mech
end FeedbackProof
end
