module

public import FeedbackRates.Proofs.Repair

/-!
# The explicit penalty for distortion

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Plane
open Real (exp log)
variable {B : Family m 2} {c b : Vec m} {s t u r a h D ε δ : ℝ} {w v : Word m} {x : Vec 2} {n : ℕ}

theorem penalty_estimate {C : ℝ} (u : ∀ i, |c i| ≤ C)
    (q : 0 ≤ D) (g : unimod B) (n : w ≠ []) (j : ℕ) (v : Word m)
    (h : 2*C*v.length ≤ j*D*distortion B w) :
    cost c (repeatWord w j ++ v) ≤
      (cost c w+D*distortion B w)/w.length*(repeatWord w j ++ v).length := by
  let t := (cost c w+D*distortion B w)/w.length
  have e : t*w.length = cost c w+D*distortion B w := div_mul_cancel₀ _ (length_pos n).ne'
  have l : -C ≤ t := by
    apply le_of_mul_le_mul_right _ (length_pos n)
    linarith [(abs_le.mp (cost_abs u w)).1,mul_nonneg q (d_nn g w)]
  rw [cost_append,cost_rep,List.length_append,Nat.cast_add,repeat_length,Nat.cast_mul]
  change _ ≤ t * _
  have y := mul_le_mul_of_nonneg_right l (Nat.cast_nonneg (α := ℝ) v.length)
  linarith [congrArg (fun a : ℝ => a*j) e, (abs_le.mp (cost_abs u v)).2]

theorem penalty_word (g : unimod B) (p : 0 ≤ δ) (lt : δ < 1)
    (b : shortens B (fun _ => 0) 0 δ k) {C : ℝ}
    (pc : 0 ≤ C) (u : ∀ i, |c i| ≤ C) (pd : 0 ≤ D)
    (a : 4*k/(1-δ)*C ≤ D) (n : w ≠ []) :
    H B c ≤ ↑((cost c w + D*distortion B w)/w.length) := by
  obtain ⟨M,r⟩ := repair g p lt b
  apply H_le.mpr
  intro ε pe t ht
  obtain ⟨j,pj,h⟩ := large_rep M pe n
  obtain ⟨v,sv,l,_⟩ := r (repeatWord w j)
  have pl : (repeatWord w j).length ≤ (repeatWord w j ++ v).length := by simp
  have ln := lt_of_lt_of_le (show 0 < (repeatWord w j).length by
    rw [repeat_length]; exact Nat.mul_pos (List.length_pos_iff.mpr n) pj) pl
  have pa := sub_pos.mpr lt
  have b' : 2*C*v.length ≤ j*D*distortion B w := by
    have y := l.trans (mul_le_mul_of_nonneg_left (d_rep g w j) (Nat.cast_nonneg _))
    rw [div_mul_eq_mul_div,div_le_iff₀ pa] at a
    apply le_of_mul_le_mul_right _ pa
    linarith only [mul_le_mul_of_nonneg_left y pc,
      mul_le_mul_of_nonneg_right a (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (d_nn g w))]
  exact ⟨_,List.length_pos_iff.mp ln,sv.trans (h.trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast pl) pe.le)),
    (penalty_estimate u pd g n j v b').trans_lt (mul_lt_mul_of_pos_right ht (by exact_mod_cast ln))⟩

theorem penalty_lower (pd : 0 ≤ D)
    (b : ∀ w : Word m, w ≠ [] → h*w.length ≤ cost c w+D*distortion B w) :
    (h:EReal) ≤ H B c := by
  apply le_H
  intro t lt
  have p : 0 < D+1 := by positivity
  let ε := (h-t)/(D+1)
  have pe : 0 < ε := div_pos (sub_pos.mpr lt) p
  have l : D*ε ≤ h-t := by
    have y : ε*(D+1) = h-t := div_mul_cancel₀ _ p.ne'
    linarith
  refine ⟨ε,pe,fun w n d => ?_⟩
  linarith [b w n,mul_le_mul_of_nonneg_left d pd,mul_le_mul_of_nonneg_right l (length_pos n).le]

end Plane

open Plane

theorem prove_penalty :
  ∀ m : ℕ, 0 < m → ∀ B : Family m 2, unimod B →
    ∀ (k : ℕ) (δ : ℝ), 0 ≤ δ → δ < 1 →
    (∀ x, eucl x = 1 → ∃ w : Word m, w ≠ [] ∧ w.length ≤ k ∧
      eucl ((prod B w).mulVec x) ≤ δ) →
    ∀ (c : Fin m → ℝ) (D : ℝ), (∀ i, 4 * k / (1 - δ) * |c i| ≤ D) →
      H B c = sInf {u : EReal | ∃ w : Word m, w ≠ [] ∧
        u = ↑((cost c w + D * distortion B w) / w.length)} := by
  intro m hm B g k δ p lt cov c D b
  let : NeZero m := ⟨hm.ne'⟩
  have u : shortens B (fun _ => 0) 0 δ k := by
    intro x hx
    obtain ⟨w,n,l,h⟩ := cov x hx
    exact ⟨w,n,l,by simpa [toll,cost,List.map_const'] using h⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun i => |c i|) Finset.univ_nonempty
  have pn := sub_pos.mpr lt
  have pd := (show 0 ≤ 4*k/(1-δ)*|c i| by positivity).trans (b i)
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨w,n,rfl⟩
    exact penalty_word g p lt u (abs_nonneg _) (fun j => hi j (Finset.mem_univ _)) pd (b i) n
  by_contra! h
  obtain ⟨t,l,v⟩ := EReal.exists_between_coe_real h
  apply l.not_ge
  apply penalty_lower pd
  intro w n
  have e := v.trans_le (sInf_le (show (↑((cost c w+D*distortion B w)/w.length) : EReal) ∈ _
    from ⟨w,n,rfl⟩))
  exact ((lt_div_iff₀ (length_pos n)).mp (EReal.coe_lt_coe_iff.mp e)).le

end FeedbackProof
end
