module

public import FeedbackRates.Proofs.StrictDirection

/-!
# Bounded-length corrections in a leading direction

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

def toll (c : Vec m) (t : ℝ) (w : Word m) :=
  max 1 (exp (cost c w - t*w.length))

def shortens (B : Family m 2) (c : Vec m) (t δ : ℝ) (k : ℕ) :=
  ∀ x, eucl x = 1 → ∃ v : Word m, v ≠ [] ∧ v.length ≤ k ∧
    toll c t v * eucl ((prod B v).mulVec x) ≤ δ

theorem toll_pos (c : Vec m) (t : ℝ) (w : Word m) : 0 < toll c t w :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem shortens_of_K (g : unimod B) (h : K B c < (t:EReal)) :
    ∃ (k : ℕ) (δ : ℝ), 0 ≤ δ ∧ δ < 1 ∧ shortens B c t δ k := by
  let I := {i : Word m × ℝ // i.1 ≠ [] ∧ i.2 ∈ Ioo 0 1}
  let U (i : I) := {x | toll c t i.val.1 * eucl ((prod B i.val.1).mulVec x) < i.val.2}
  have op (i) : IsOpen (U i) := isOpen_lt
    (continuous_const.mul (eucl_norm.continuous.comp (continuous_const.matrix_mulVec continuous_id)))
    continuous_const
  have sub : {x : Vec 2 | eucl x = 1} ⊆ ⋃ i, U i := by
    intro x hx
    obtain ⟨w,n,u,v⟩ := (K_lt g).mp h x hx
    have lt : toll c t w * eucl ((prod B w).mulVec x) < 1 := by
      rw [toll,max_mul_of_nonneg _ _ (eucl_norm.nn _),one_mul,max_lt_iff]
      have e : eucl ((prod B w).mulVec x) = exp (directional B x w) :=
        (Real.exp_log (dir_pos g hx w)).symm
      rw [e,← Real.exp_add,Real.exp_lt_one_iff,Real.exp_lt_one_iff]
      exact ⟨u,by linarith⟩
    obtain ⟨a,l,d⟩ := exists_between lt
    exact mem_iUnion.mpr ⟨⟨(w,a),n,(mul_pos (toll_pos _ _ _) (dir_pos g hx w)).trans l,d⟩,l⟩
  obtain ⟨f,b⟩ := eucl_norm.sphere_compact.elim_finite_subcover U op sub
  obtain ⟨x,hx⟩ := eucl_norm.sphere_ne (d := 2)
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (b hx)
  obtain ⟨a,_,le⟩ := f.exists_max_image (fun i => i.val.2) ⟨i,hi⟩
  refine ⟨f.sup (fun i => i.val.1.length),_,a.property.2.1.le,a.property.2.2,fun y hy => ?_⟩
  obtain ⟨j,hj,d⟩ := mem_iUnion₂.mp (b hy)
  exact ⟨_,j.property.1,Finset.le_sup (f := fun i : I => i.val.1.length) hj,
    le_trans (le_of_lt d) (le j hj)⟩

theorem shortens_leading (g : unimod B) (h : shortens B c t δ k)
    (w : Word m) :
    ∃ v : Word m, v.length ≤ k ∧ toll c t v * op eucl (prod B (w ++ v)) ≤
      δ * op eucl (prod B w) + toll c t v * op eucl (prod B v) := by
  obtain ⟨x,hx,b⟩ := rank_estimate (prod B w)
  obtain ⟨y,hy,e⟩ : ∃ y, eucl y = 1 ∧ x = eucl x • y := by
    by_cases z : x = 0
    · exact ⟨_,eucl_axis 0,by simp [z,eucl_norm.zero]⟩
    exact ⟨_,eucl_norm.unit z,(smul_inv_smul₀ (eucl_norm.pos z).ne' x).symm⟩
  obtain ⟨v,n,l,good⟩ := h y hy
  have pl := (toll_pos c t v).le
  have u : second (prod B w) ≤ 1 := by
    have f := unimod_prod g w
    rw [planar_det] at f
    exact (le_mul_of_one_le_left (second_nn _) (unimod_op g w)).trans_eq f
  refine ⟨v,l,?_⟩
  rw [prod_append]
  apply (mul_le_mul_of_nonneg_left (b _) pl).trans
  rw [mul_add]
  apply add_le_add
  · rw [e,Matrix.mulVec_smul,eucl_norm.smul,abs_of_nonneg (eucl_norm.nn _),
      mul_left_comm,mul_comm δ]
    exact mul_le_mul hx good (mul_nonneg pl (eucl_norm.nn _)) (eucl_norm.op_nn _)
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (eucl_norm.op_nn _) u) pl

theorem shortens_step (g : unimod B) (p : 0 ≤ δ) (e : δ < 1)
    (h : shortens B c t δ k) :
    ∃ D : ℝ, ∀ w, D < distortion B w →
      ∃ v : Word m, v.length ≤ k ∧
        distortion B (w ++ v)+(1-δ)/2 ≤ distortion B w ∧
        cost c v + distortion B (w ++ v) ≤ t*v.length + distortion B w := by
  let f (w : Word m) := toll c t w * op eucl (prod B w)
  let W := (Finset.range (k+1)).biUnion (words m)
  have mem {v : Word m} (l : v.length ≤ k) : v ∈ W :=
    Finset.mem_biUnion.mpr ⟨_,Finset.mem_range.mpr (Nat.lt_succ_of_le l),mem_words.mpr rfl⟩
  obtain ⟨z,_,hi⟩ := W.exists_max_image f ⟨[],mem (Nat.zero_le _)⟩
  have h₀ : 0 < f z := mul_pos (toll_pos _ _ _) (op_pos g _)
  have ph : 0 < (1-δ)/2 := by linarith
  refine ⟨log (f z/((1-δ)/2)),fun w b => ?_⟩
  obtain ⟨v,l,u⟩ := shortens_leading g h w
  have q : f v ≤ op eucl (prod B w)*((1-δ)/2) :=
    (hi v (mem l)).trans (le_of_lt ((div_lt_iff₀ ph).mp
      ((Real.log_lt_log_iff (by positivity) (op_pos g w)).mp b)))
  have a : toll c t v * op eucl (prod B (w ++ v)) ≤ (1+δ)/2 * op eucl (prod B w) :=
    u.trans (by unfold f at q; linarith)
  refine ⟨v,l,?_,?_⟩
  · have y := Real.log_le_log (op_pos g (w ++ v))
      ((le_mul_of_one_le_left (op_pos g _).le (show 1 ≤ toll c t v from le_max_left _ _)).trans a)
    have pd : 0 < (1+δ)/2 := by positivity
    rw [Real.log_mul pd.ne' (op_pos g w).ne'] at y
    unfold distortion
    linarith [Real.log_le_sub_one_of_pos pd]
  have y := (mul_le_mul_of_nonneg_right (le_max_right 1 (exp (cost c v-t*v.length)))
    (op_pos g (w ++ v)).le).trans a
  have d := y.trans (mul_le_of_le_one_left (op_pos g w).le (by linarith))
  have m := Real.log_le_log (mul_pos (Real.exp_pos _) (op_pos g _)) d
  rw [Real.log_mul (Real.exp_pos _).ne' (op_pos g _).ne',Real.log_exp] at m
  unfold distortion
  linarith

end Plane
end FeedbackProof
end
