module

public import FeedbackRates.Proofs.Directions

/-!
# The cost infimum along small-distortion words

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

theorem H_le :
    H B c ≤ (h:EReal) ↔ ∀ ε : ℝ, 0 < ε → ∀ t > h, ∃ w : Word m, w ≠ [] ∧
      distortion B w ≤ ε*w.length ∧ cost c w < t*w.length := by
  rw [H,iSup_le_iff]
  constructor
  · intro b ε pe t lt
    obtain ⟨_,⟨w,n,l,rfl⟩,v⟩ := sInf_lt_iff.mp ((b ⟨ε,pe⟩).trans_lt (EReal.coe_lt_coe lt))
    exact ⟨w,n,l,(div_lt_iff₀ (length_pos n)).mp (EReal.coe_lt_coe_iff.mp v)⟩
  intro b ε
  by_contra! lt
  obtain ⟨t,u,v⟩ := EReal.exists_between_coe_real lt
  obtain ⟨w,n,d,f⟩ := b ε.val ε.property t (EReal.coe_lt_coe_iff.mp u)
  exact (lt_irrefl _ ((v.trans_le (sInf_le ⟨w,n,d,rfl⟩)).trans
    (EReal.coe_lt_coe ((div_lt_iff₀ (length_pos n)).mpr f))))

theorem le_H (b : ∀ t < h, ∃ ε : ℝ, 0 < ε ∧ ∀ w : Word m, w ≠ [] →
    distortion B w ≤ ε*w.length → t*w.length ≤ cost c w) :
    (h:EReal) ≤ H B c := by
  by_contra! lt
  obtain ⟨t,u,v⟩ := EReal.exists_between_coe_real lt
  obtain ⟨ε,pe,z⟩ := b t (EReal.coe_lt_coe_iff.mp v)
  rw [H] at u
  have l := (le_iSup (fun ε : {a : ℝ // 0 < a} => sInf {x : EReal | ∃ w : Word m, w ≠ [] ∧
    distortion B w ≤ ε.val*w.length ∧ x = ↑(cost c w/w.length)}) ⟨ε,pe⟩).trans_lt u
  obtain ⟨_,⟨w,n,d,rfl⟩,f⟩ := sInf_lt_iff.mp l
  exact ((div_lt_iff₀ (length_pos n)).mp (EReal.coe_lt_coe_iff.mp f)).not_ge (z w n d)

theorem L_le_H [NeZero m] (g : unimod B) (c : Vec m) :
    (log (L (scale B c)):EReal) ≤ H B c := by
  apply le_H
  intro t l
  exact ⟨_,sub_pos.mpr l,fun w _ d => by linarith [L_lb g c w]⟩

theorem H_finite [NeZero m] (g : unimod B) (f : F B < 1) (c : Vec m) :
    ∃ h : ℝ, H B c = ↑h := by
  have l := unimod_strict g (f.trans_le (unimod_L g))
  let C := sSup (Set.range fun i => |c i|)
  have u : H B c ≤ (C:EReal) := by
    apply H_le.mpr
    intro ε pe t lt
    have b : L B < exp ε := l.trans_lt (Real.one_lt_exp_iff.mpr pe)
    obtain ⟨w,n,e⟩ := (L_iff eucl_norm (Real.exp_pos _)).mp b
    rw [← Real.exp_nat_mul,mul_comm] at e
    refine ⟨w,n,((Real.log_lt_iff_lt_exp (op_pos g _)).mpr e).le,?_⟩
    exact ((le_abs_self _).trans (cost_abs (cost_max c) w)).trans_lt
      (mul_lt_mul_of_pos_right lt (length_pos n))
  exact ⟨_,(EReal.coe_toReal (ne_of_lt (u.trans_lt (EReal.coe_lt_top _)))
    (ne_of_gt ((EReal.bot_lt_coe _).trans_le (L_le_H g c)))).symm⟩

theorem H_hom (hc : H B c = ↑h) (pt : 0 ≤ t) :
    H B (fun i => t*c i) = ↑(t*h) := by
  apply le_antisymm
  · apply H_le.mpr
    intro ε pe a lt
    obtain ⟨b,l,v⟩ : ∃ b > h, t*b < a := by
      rcases pt.eq_or_lt with e|p
      · exact ⟨h+1,by linarith,by simpa [← e] using lt⟩
      obtain ⟨b,u,v⟩ := exists_between ((lt_div_iff₀ p).mpr (by rwa [mul_comm]))
      exact ⟨b,u,by rw [mul_comm]; exact (lt_div_iff₀ p).mp v⟩
    obtain ⟨w,n,d,f⟩ := H_le.mp hc.le ε pe b l
    refine ⟨w,n,d,?_⟩
    rw [cost_mul]
    exact (mul_le_mul_of_nonneg_left f.le pt).trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right v (length_pos n))
  apply le_H
  intro a lt
  rcases pt.eq_or_lt with e|p
  · subst t
    exact ⟨1,zero_lt_one,fun w n _ => by rw [cost_mul,zero_mul]; simpa using mul_le_mul_of_nonneg_right lt.le (length_pos n).le⟩
  by_contra! none
  obtain ⟨b,u,v⟩ := exists_between ((div_lt_iff₀ p).mpr (by rwa [mul_comm _ t]))
  have l : H B c ≤ (b:EReal) := by
    apply H_le.mpr
    intro ε pe d g
    obtain ⟨w,n,z,e⟩ := none ε pe
    rw [cost_mul] at e
    refine ⟨w,n,z,lt_of_mul_lt_mul_left (e.trans ?_) p.le⟩
    rw [← mul_assoc,mul_comm t]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ p).mp (u.trans g)) (length_pos n)
  exact v.not_ge (EReal.coe_le_coe_iff.mp (hc.ge.trans l))

end Plane
end FeedbackProof
end
