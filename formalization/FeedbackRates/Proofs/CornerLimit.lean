module

public import FeedbackRates.Proofs.CornerState

/-!
# Diagonal padding detects the sign of the middle-block test

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Binary
open Subseq Pivot
variable (P : Counter d) (l : Vec d) (w u : Word 2)

theorem limit (h : invariant P l) :
    Tendsto (fun n : ℕ => S P l (pad n w n) / ((2:ℝ)^n * (1/4)^n)) atTop
      (𝓝 (16/3 * midWeight w * f P l w)) := by
  obtain ⟨a,e⟩ := S_prefix P l w h
  let g (t : ℝ × ℝ) :=
    t.2 * ((1-t.1)*a + t.1 * S P l w) +
    16/3 * (1-t.2) * ((1-t.1)*midWeight w*f P l w + t.1 * H P l w [])
  have cg : Continuous g := by unfold g;fun_prop
  have q := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have r := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  rw [show 16/3 * midWeight w * f P l w = g (0,0) by simp [g,mul_assoc]]
  apply ((cg.tendsto _).comp (q.prodMk_nhds r)).congr'
  filter_upwards with n
  simp only [Function.comp_apply,g,pad,S_suffix _ _ _ h,e,H_prefix _ _ _ _ h,List.append_nil]
  rw [show (1/2:ℝ)^n = 1/2^n by rw [div_pow,one_pow]]
  field_simp

theorem pos_weight : 0 < midWeight w := by unfold midWeight; positivity

theorem transfer (h : invariant P l) (x : ∃ w, 0 < f P l w) :
    bothSigns (Set.range (S P l)) ↔ ∃ w, f P l w < 0 := by
  constructor
  · rintro ⟨⟨_,⟨w,rfl⟩,e⟩,_⟩
    by_contra! k
    exact e.not_ge (mono P l w k).1
  rintro ⟨u,hu⟩
  obtain ⟨v,hv⟩ := x
  have en := (limit P l u h).eventually (gt_mem_nhds
    (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (pos_weight _)) hu))
  have ep := (limit P l v h).eventually (lt_mem_nhds
    (mul_pos (mul_pos (by norm_num) (pos_weight _)) hv))
  obtain ⟨n,c,b⟩ := (en.and ep).exists
  have k : 0 < (2:ℝ)^n * (1/4)^n := by positivity
  exact ⟨⟨_,⟨pad n u n,rfl⟩,by simpa using (div_lt_iff₀ k).mp c⟩,
    ⟨_,⟨pad n v n,rfl⟩,(div_pos_iff_of_pos_right k).mp b⟩⟩

end Binary
end FeedbackProof
end
