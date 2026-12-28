module

public import FeedbackRates.Proofs.Undistorted

/-!
# Vanishing normalized distortion at a strict open-loop optimum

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

theorem scaled_det (g : unimod B) (c : Vec m) (w : Word m) :
    |(prod (scale B c) w).det| = exp (2*cost c w) := by
  rw [prod_scale,Matrix.det_smul,abs_mul,unimod_prod g,mul_one,abs_of_pos (by positivity),
    Fintype.card_fin,← Real.exp_nat_mul]
  norm_num

theorem scaled_second (g : unimod B) (c : Vec m) (w : Word m) :
    second (prod (scale B c) w) = exp (cost c w-distortion B w) := by
  have d := scaled_det g c w
  rw [planar_det,scaled_op g] at d
  apply mul_left_cancel₀ (Real.exp_pos (cost c w+distortion B w)).ne'
  rw [d,← Real.exp_add]
  congr 1
  ring

theorem root_log (n : ℕ) (x : ℝ) : log (root n (exp x)) = x/n := by
  rw [root,Real.log_rpow (Real.exp_pos x),Real.log_exp]
  ring

theorem strict_H [NeZero m] (g : unimod B) (f : F (scale B c) < L (scale B c)) :
    H B c = ↑(log (L (scale B c))) := by
  refine le_antisymm (H_le.mpr ?_) (L_le_H g _)
  intro ε pe t lt
  let A := scale B c
  choose w len e using (fun n => (minOp_least A eucl n).1)
  have ln : Tendsto (fun j => (w j).length) atTop atTop := by
    simp only [len]; exact tendsto_id
  have lim : Tendsto (fun j => root (w j).length (op eucl (prod A (w j)))) atTop
      (𝓝 (L A)) := by simpa only [len, ← e] using L_limit A eucl_norm
  have p := L_pos g c
  have v := ((second_sequence p f w ln lim).log p.ne').eventually_const_lt
    (sub_lt_self (log (L A)) pe)
  have z := (lim.log p.ne').eventually_lt_const (lt_min lt (lt_add_of_pos_right _ pe))
  obtain ⟨n,⟨l,u⟩,pn⟩ := ((v.and z).and (ln.eventually (eventually_gt_atTop 0))).exists
  change 0 < (w n).length at pn
  have pw : 0 < ((w n).length:ℝ) := by exact_mod_cast pn
  simp only [A,scaled_op g,scaled_second g,root_log,lt_min_iff] at l u
  rw [lt_div_iff₀ pw] at l
  rw [div_lt_iff₀ pw,div_lt_iff₀ pw] at u
  exact ⟨_,List.length_pos_iff.mp pn,by linarith,by linarith [d_nn g (w n)]⟩

end Plane
end FeedbackProof
end
