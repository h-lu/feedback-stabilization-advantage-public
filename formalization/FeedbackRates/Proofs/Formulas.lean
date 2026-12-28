module

public import FeedbackRates.Proofs.Transform
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Word formulas, spectral radii and finite horizon limits

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d} {N : Vec d → ℝ}

def repeatWord (w : Word m) (n : ℕ) := (List.replicate n w).flatten

@[simp] theorem repeat_length (w : Word m) (n : ℕ) :
    (repeatWord w n).length = w.length * n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    unfold repeatWord at *
    rw [List.replicate_succ,List.flatten_cons,List.length_append,ih,Nat.mul_succ,Nat.add_comm]

@[simp] theorem prod_repeat (A : Family m d) (w : Word m) (n : ℕ) :
    prod A (repeatWord w n) = prod A w ^ n := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    unfold repeatWord at *
    rw [List.replicate_succ,List.flatten_cons,prod_append,ih,pow_succ]

theorem glb_of_approach {v : ℝ} {S : Set ℝ} (lb : v ∈ lowerBounds S)
    (ap : ∀ r > v, ∃ t ∈ S, t < r) : IsGLB S v := by
  refine ⟨lb, ?_⟩
  intro b hb
  exact le_of_not_gt fun lt => by
    obtain ⟨t,ht,bt⟩ := ap b lt
    exact bt.not_ge (hb ht)

theorem root_limit {v : ℝ} {f : ℕ → ℝ} (nn : ∀ n, 0 ≤ f n) (hv : 0 ≤ v)
    (lb : ∀ n > 0, v^n ≤ f n)
    (ub : ∀ r > v, ∃ s ∈ Ioo 0 r, ∃ C, ∀ n, f n ≤ C * s^n) :
    Tendsto (fun n => root n (f n)) atTop (𝓝 v) ∧
    IsGLB {r | ∃ n > 0, r = root n (f n)} v := by
  have lo (n) (hn : 0 < n) := (le_root (nn n) hv hn).mpr (lb n hn)
  have hi (r) (hr : v < r) : ∀ᶠ n in atTop, root n (f n) < r := by
    obtain ⟨s,hs,C,b⟩ := ub r hr
    filter_upwards [geometric_lt hs.1.le hs.2 C, eventually_gt_atTop 0] with n hn hp
    exact (root_lt (nn n) (hv.trans hr.le) hp).mpr ((b n).trans_lt hn)
  constructor
  · exact tendsto_order.mpr ⟨fun a ha => (eventually_gt_atTop 0).mono
      fun n hn => ha.trans_le (lo n hn),hi⟩
  · apply glb_of_approach
    · rintro _ ⟨n,hn,rfl⟩
      exact lo n hn
    · intro r hr
      obtain ⟨n,hn,hp⟩ := ((hi r hr).and (eventually_gt_atTop 0)).exists
      exact ⟨_,⟨n,hp,rfl⟩,hn⟩

section
open scoped Matrix.Norms.Operator

theorem pi_op [NeZero d] (P : Mat d) : op (fun x => ‖x‖) P = ‖P‖ := by
  refine le_antisymm (pi_norm.op_le P (Matrix.linfty_opNorm_mulVec P)) ?_
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ (pi_norm.op_nn _) (pi_norm.apply_le P)

theorem complex_norm (P : Mat d) : ‖P.map Complex.ofReal‖ = ‖P‖ := by
  simp only [Matrix.linfty_opNorm_def, Matrix.map_apply, Complex.nnNorm_real]

theorem rho_nn (P : Mat d) : 0 ≤ rho P := ENNReal.toReal_nonneg

theorem rho_le_pi [NeZero d] (P : Mat d) : rho P ≤ op (fun x => ‖x‖) P := by
  rw [pi_op,← complex_norm]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnNorm (𝕜 := ℂ) _)

theorem rho_limit [NeZero d] (P : Mat d) :
    Tendsto (fun n => root n (op (fun x => ‖x‖) (P^n))) atTop (𝓝 (rho P)) := by
  let Q := P.map Complex.ofReal
  have ne : spectralRadius ℂ Q ≠ ⊤ :=
    ne_of_lt ((spectralRadius_le_nnNorm Q).trans_lt ENNReal.coe_lt_top)
  have formula := (ENNReal.tendsto_toReal ne).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius Q)
  refine formula.congr' (Eventually.of_forall fun n => ?_)
  have e : (P^n).map Complex.ofReal = Q^n := Matrix.map_pow P Complex.ofRealHom n
  dsimp only [Function.comp_apply]
  simp only [root,pi_op,← complex_norm,e, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

end

section
variable [NeZero m] [NeZero d]

theorem L_op_glb (A : Family m d) (h : IsNorm N) :
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (op N (prod A w))} (L A) := by
  apply glb_of_approach
  · rintro _ ⟨w,hw,rfl⟩
    exact (le_root (h.op_nn _) (L_nn A) (List.length_pos_iff.mpr hw)).mpr (L_pow A h w)
  · intro r hr
    have hp := (L_nn A).trans_lt hr
    obtain ⟨w,hw,bw⟩ := (L_iff h hp).mp hr
    exact ⟨_,⟨w,hw,rfl⟩,(root_lt (h.op_nn _) hp.le (List.length_pos_iff.mpr hw)).mpr bw⟩

theorem L_pow_rho (A : Family m d) (w : Word m) :
    L A ^ w.length ≤ rho (prod A w) := by
  apply ge_of_tendsto (rho_limit _)
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (le_root (pi_norm.op_nn _) (pow_nonneg (L_nn A) _) hn).mpr
  simpa only [repeat_length,prod_repeat,pow_mul] using L_pow A pi_norm (repeatWord w n)

theorem L_rho_glb (A : Family m d) :
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (rho (prod A w))} (L A) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (le_root (rho_nn _) (L_nn A) (List.length_pos_iff.mpr hw)).mpr (L_pow_rho A w)
  · intro b hb
    apply (L_op_glb A pi_norm).2
    rintro _ ⟨w,hw,rfl⟩
    exact (hb ⟨w,hw,rfl⟩).trans (root_le_root (rho_nn _) (rho_le_pi _) _)

theorem L_limit (A : Family m d) (h : IsNorm N) :
    Tendsto (fun n => root n (minOp A N n)) atTop (𝓝 (L A)) := by
  have hn (n) : 0 ≤ minOp A N n := by
    obtain ⟨w,_,e⟩ := (minOp_least A N n).1
    rw [e]
    exact h.op_nn _
  apply (root_limit hn (L_nn A) ?_ ?_).1
  · intro n _
    obtain ⟨w,hw,e⟩ := (minOp_least A N n).1
    rw [e,← hw]
    exact L_pow A h w
  · intro r hr
    obtain ⟨s,⟨hs,σ,C,_,b⟩,lt⟩ := common_below h hr
    refine ⟨s,⟨hs,lt⟩,C,fun n => ?_⟩
    exact ((minOp_least A N n).2 ⟨first σ n,length_first _ _,rfl⟩).trans
      (h.op_le _ fun x => b x n)

theorem F_ball_pow (A : Family m d) (h : IsNorm N) {n : ℕ} (hn : 0 < n) :
    F A^n ≤ ballRadius A N n := by
  obtain ⟨x,hx,b⟩ := (le_F_iff h (F_nn A)).mp le_rfl
  obtain ⟨w,hw,bw⟩ := ball_word A h n hx
  have e := b w (List.length_pos_iff.mp (by rwa [hw]))
  rw [hw] at e
  exact e.trans bw

theorem F_limit (A : Family m d) (h : IsNorm N) :
    Tendsto (fun n => root n (ballRadius A N n)) atTop (𝓝 (F A)) ∧
    IsGLB {r | ∃ n > 0, r = root n (ballRadius A N n)} (F A) := by
  apply root_limit (ball_nn A h) (F_nn A) (fun _ => F_ball_pow A h)
  intro r hr
  obtain ⟨s,hs,C,_,b⟩ := uniform_below h hr
  refine ⟨s,hs,C,fun n => ?_⟩
  obtain ⟨x,hx,e⟩ := (ball_max A h n).1
  obtain ⟨σ,bσ⟩ := b x
  rw [e]
  apply ((reach_least A N n x).2 ⟨first σ n,length_first _ _,rfl⟩).trans
  simpa only [hx,mul_one] using bσ n

theorem F_max (A : Family m d) (h : IsNorm N) :
    IsGreatest {r | ∃ x, N x = 1 ∧ r = sInf {u | ∃ w : Word m, w ≠ [] ∧
      u = root w.length (N ((prod A w).mulVec x))}} (F A) := by
  let S (x : Vec d) := {u | ∃ w : Word m, w ≠ [] ∧ u = root w.length (N ((prod A w).mulVec x))}
  have lb (x) : BddBelow (S x) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,rfl⟩
    exact root_nn (h.nn _) _
  have ub (x) (hx : N x = 1) : sInf (S x) ≤ F A := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro r hr
    obtain ⟨w,hw,bw⟩ := F_contract h hr x hx
    exact (csInf_le (lb x) ⟨w,hw,rfl⟩).trans
      ((root_lt (h.nn _) ((F_nn A).trans hr.le) (List.length_pos_iff.mpr hw)).mpr bw).le
  constructor
  · obtain ⟨x,hx,b⟩ := (le_F_iff h (F_nn A)).mp le_rfl
    refine ⟨x,hx,le_antisymm (le_csInf (s := S x) ⟨_,[0],by simp,rfl⟩ ?_) (ub x hx)⟩
    rintro _ ⟨w,hw,rfl⟩
    exact (le_root (h.nn _) (F_nn A) (List.length_pos_iff.mpr hw)).mpr (b w hw)
  · rintro _ ⟨x,hx,rfl⟩
    exact ub x hx
end

theorem prove_wordFormulas :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ (A : Family m d) (N : Vec d → ℝ), IsNorm N →
    Tendsto (fun n => root n (minOp A N n)) atTop (𝓝 (L A)) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (op N (prod A w))} (L A) ∧
    IsGLB {r | ∃ w : Word m, w ≠ [] ∧ r = root w.length (rho (prod A w))} (L A) ∧
    IsGreatest {r | ∃ x, N x = 1 ∧ r = sInf {u | ∃ w : Word m, w ≠ [] ∧
      u = root w.length (N ((prod A w).mulVec x))}} (F A) ∧
    Tendsto (fun n => root n (ballRadius A N n)) atTop (𝓝 (F A)) ∧
    IsGLB {r | ∃ n > 0, r = root n (ballRadius A N n)} (F A) := by
  intro m d hm hd A N h
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨L_limit A h,L_op_glb A h,L_rho_glb A,F_max A h,F_limit A h⟩

end FeedbackProof
end
