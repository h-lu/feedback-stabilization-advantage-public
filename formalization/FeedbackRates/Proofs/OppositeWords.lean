module

public import FeedbackRates.Proofs.BalancedCompletion

/-!
# Two dominant chart words with exactly reciprocal leading multipliers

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

theorem heights (a b : ℝ) (i j : ℕ) :
    height a b (List.replicate i 0 ++ List.replicate j 1) = a^i*b^j := by
  simp [height,List.count_replicate]

theorem opposite (h : seriesData a b r s) (e : (q:ℝ)*nu a b = p) (pp : 0 < p) (pq : 0 < q)
    (c d' u v : ℝ) : ∃ X Y l y,
    Couple.Data (chart a b r s c d' u v) 0 2 X Y l y ∧ height a b X * height a b Y = 1 := by
  let w : Word 2 := List.replicate p 0 ++ List.replicate q 1
  have fp := (balance_iff h _ _).mp e
  have hw : height a b w = 1 := (heights a b p q).trans fp
  have hr : height r s w = s^q*r^p := (heights r s p q).trans (mul_comm _ _)
  have pr := h.pr
  have ps := h.ps
  have tpos : 0 < height r s w := by rw [hr]; positivity
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one tpos.le (hr.trans_lt (small_power h e pq))
  have b' := pow_pos h.pb q
  have a' := one_lt_pow₀ h.a1 pp.ne'
  obtain ⟨n,x,y⟩ := (((t.mul_const (r^p)).eventually (gt_mem_nhds
      (show 0*r^p < 1 by simp))).and ((t.mul_const (s^q)).eventually
        (gt_mem_nhds (show 0*s^q < b^q by simpa)))).exists
  let X := repeatWord w n ++ List.replicate p (0:Fin 2)
  let Y := repeatWord w n ++ List.replicate q (1:Fin 2)
  have A : height a b X = a^p := by
    rw [height_append,height_pow,hw]; simp [height,List.count_replicate]
  have B : height a b Y = b^q := by
    rw [height_append,height_pow,hw]; simp [height,List.count_replicate]
  have C : height r s X = height r s w^n*r^p := by
    rw [height_append,height_pow]; simp [height,List.count_replicate]
  have D : height r s Y = height r s w^n*s^q := by
    rw [height_append,height_pow]; simp [height,List.count_replicate]
  let T := chart a b r s c d' u v
  have z : positiveTri T := chart_pos h _ _ _ _
  have l : b^q < 1 := pow_lt_one₀ h.pb.le h.b1 pq.ne'
  have dx : dominant T 0 2 X := chart_dom _ _ _ _ _ _ _ _ X
    (by rw [C]; positivity) (by rw [A,C,min_eq_right a'.le]; exact x)
  have dy : dominant T 0 2 Y := chart_dom _ _ _ _ _ _ _ _ Y
    (by rw [D]; positivity) (by rw [B,D,min_eq_left l.le]; exact y)
  have hx : Couple.ratio T 0 2 X = a^p := (chart_top _ _ _ _ _ _ _ _ _).trans A
  have hy : Couple.ratio T 0 2 Y = b^q := (chart_top _ _ _ _ _ _ _ _ _).trans B
  obtain ⟨l',y',k⟩ := Couple.make z.2.1 z.1 (by decide : (0:Fin 3)<2)
    dx dy (a'.trans_eq hx.symm) (b'.trans_eq hy.symm) (hy.trans_lt l)
  exact ⟨X,Y,l',y',Couple.given z.2.1 z.1 (by decide) k,by rwa [A,B]⟩

end Mech
end FeedbackProof
end
