module

public import FeedbackRates.Proofs.Diagonal
public import FeedbackRates.Proofs.Overhead

/-!
# Lift of an arbitrary nonzero list of slopes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Lift
variable {K N n : ℕ} {p r u t z : ℝ} {f : Vec m}

def lift (f : Vec m) (p : ℝ) : Family m 2 :=
  fun i => (|f i| ^ (p - 1)) • !![f i, (i.val:ℝ); 0, 1]

def Crosses (f : Vec m) :=
  (∀ i, f i ≠ 0) ∧ (∃ i, |f i| < 1) ∧ (∃ j, 1 < |f j|)

theorem plus (s : ℝ) (h : s ≠ 0) (p : ℝ) : |s|^(p-1)*|s| = |s|^p := by
  rw [Real.rpow_sub_one (abs_ne_zero.mpr h),div_mul_cancel₀ _ (abs_ne_zero.mpr h)]

theorem axis_step (f : Vec m) (p : ℝ) (i : Fin m) :
    (lift f p i).mulVec (axis 0) = (|f i|^(p-1)*f i) • axis 0 := by
  ext j
  fin_cases j <;> simp [lift,axis]

theorem point_step (f : Vec m) (p : ℝ) (i : Fin m) (t : ℝ) :
    (lift f p i).mulVec (point t) = |f i|^(p-1) • point (f i*t+i.val) := by
  ext j
  fin_cases j <;> simp [lift,point,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem tr (f : Vec m) (p : ℝ) : upper (lift f p) := by
  intro i j k h
  fin_cases j <;> fin_cases k <;> first | exact False.elim ((by decide : ¬_ ) h) | simp [lift] at *

theorem det (f : Vec m) (p : ℝ) (i : Fin m) :
    (lift f p i).det = (|f i|^(p-1))^2 * f i := by
  simp [lift,Matrix.det_fin_two]
  ring

theorem reg (h : ∀ i, f i ≠ 0) (p : ℝ) : regular (lift f p) := by
  intro i
  rw [det]
  exact mul_ne_zero (pow_ne_zero _ (Real.rpow_pos_of_pos (abs_pos.mpr (h i)) _).ne') (h i)

theorem abs_det (h : ∀ i, f i ≠ 0) (p : ℝ) (i : Fin m) :
    |(lift f p i).det| = |f i|^(2*p-1) := by
  have hf := abs_pos.mpr (h i)
  rw [det,abs_mul,abs_of_nonneg (sq_nonneg _),← Real.rpow_mul_natCast hf.le,
    show 2*p-1 = (p-1)*((2:ℕ):ℝ)+1 by push_cast; ring,Real.rpow_add hf,Real.rpow_one]

theorem normal (h : ∀ i, f i ≠ 0) : unimod (lift f (1/2)) := by
  intro i
  rw [abs_det h]
  norm_num

def weight (f : Vec m) (w : Word m) := |(w.map f).prod|

theorem weight_pos (h : ∀ i, f i ≠ 0) (w : Word m) : 0 < weight f w := by
  apply abs_pos.mpr
  induction w with
  | nil => simp
  | cons i w ih => simp [h i,ih]

theorem diagonal (h : ∀ i, f i ≠ 0) (p : ℝ) (w : Word m) :
    |prod (lift f p) w 0 0| = weight f w^p ∧
    |prod (lift f p) w 1 1| = weight f w^(p-1) := by
  induction w with
  | nil => simp [weight]
  | cons i w ih =>
    have e : weight f (i::w) = |f i| * weight f w := by simp [weight,abs_mul]
    have pi := abs_pos.mpr (h i)
    have pw := weight_pos h w
    have hi : (lift f p i).IsUpperTriangular := tr f p i
    rw [prod_cons,e,diagonal_mul (triangular_prod (tr f p) w) hi,
      diagonal_mul (triangular_prod (tr f p) w) hi,abs_mul,abs_mul,ih.1,ih.2,
      Real.mul_rpow pi.le pw.le,Real.mul_rpow pi.le pw.le]
    simp [lift,abs_mul,abs_of_pos (Real.rpow_pos_of_pos pi (p-1)),mul_comm]
    exact Or.inl ((mul_comm _ _).trans (plus _ (h i) _))

theorem balance (h : Crosses f) :
    ∃ a b : ℝ, 0 < a ∧ 1 < b ∧ ∀ n : ℕ, ∃ w : Word m,
      w.length = n ∧ weight f w ∈ Icc a b := by
  obtain ⟨h,⟨i,hi⟩,j,hj⟩ := h
  have pi := abs_pos.mpr (h i)
  refine ⟨|f i|,|f j|,pi,hj,fun n => ?_⟩
  induction n with
  | zero => exact ⟨[],rfl,by simpa [weight] using And.intro hi.le hj.le⟩
  | succ n ih =>
    obtain ⟨w,l,a,b⟩ := ih
    have e (u : Fin m) : weight f (u::w) = |f u| * weight f w := by simp [weight,abs_mul]
    rcases le_total (weight f w) 1 with h|h
    · exact ⟨j::w,by simp [l],by rw [e]; constructor <;> nlinarith⟩
    exact ⟨i::w,by simp [l],by rw [e]; constructor <;> nlinarith⟩

theorem common [NeZero m] (h : Crosses f) (hp : p ∈ Icc (0:ℝ) 1) :
    L (lift f p) = 1 := by
  obtain ⟨a,b,pa,pb,w⟩ := balance h
  obtain ⟨p₀,p₁⟩ := hp
  apply le_antisymm
  · by_contra! lt
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt lt).eventually
      (eventually_gt_atTop (max (b^p) (a^(p-1))))).exists
    obtain ⟨v,l,x,y⟩ := w n
    apply hn.not_ge
    rw [← l]
    apply triangular_L (tr f p) _ (by positivity)
    intro i
    fin_cases i
    · exact (diagonal h.1 p v).1.le.trans (le_max_of_le_left
        (Real.rpow_le_rpow (weight_pos h.1 v).le y p₀))
    exact (diagonal h.1 p v).2.le.trans (le_max_of_le_right
      (Real.rpow_le_rpow_of_nonpos pa x (by linarith)))
  apply diagonal_lower zero_lt_one
  intro v
  rw [one_pow]
  rcases le_total 1 (weight f v) with g|g
  · exact ⟨0,(Real.one_le_rpow g p₀).trans_eq (diagonal h.1 p v).1.symm⟩
  exact ⟨1,(Real.one_le_rpow_of_pos_of_le_one_of_nonpos (weight_pos h.1 v) g
    (by linarith : p-1 ≤ 0)).trans_eq (diagonal h.1 p v).2.symm⟩


theorem first_axis [NeZero m] (h : ∀ i, f i ≠ 0) (pr : 0 < r)
    (b : ∀ i, r ≤ |f i|^p) : r ≤ F (lift f p) := by
  apply axis_lb pr
  refine fun i => ⟨_,axis_step _ _ _,?_⟩
  rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (h i)) _),plus _ (h i)]
  exact b i

theorem at_zero [NeZero m] (h : Crosses f) : F (lift f 0) = 1 := by
  exact le_antisymm ((F_le_L _).trans_eq (common h ⟨le_rfl,zero_le_one⟩))
    (first_axis h.1 zero_lt_one (by simp))

theorem crosses (hm : 2 ≤ m) (hk : admissibleK m K) : Crosses (slope m K) := by
  obtain ⟨_,_,a,b,c⟩ := affine_params hm hk
  refine ⟨slope_ne hm hk,⟨lo hm,?_⟩,hi hm,?_⟩
  · simpa [slope,lo,neg_div,abs_of_pos b]
  simp [slope,hi,abs_of_pos (zero_lt_one.trans a),a]

theorem by_word (K : ℕ) (p : ℝ) (w : Word m) (t : ℝ) :
    (prod (lifts m K p) w).mulVec (point t) =
      |multiplier K w|^(p-1) • point (act K w t) := by
  change (prod (lift (slope m K) p) w).mulVec _ = _
  induction w generalizing t with
  | nil => simp
  | cons i w ih =>
    rw [prod_cons,← Matrix.mulVec_mulVec,point_step,Matrix.mulVec_smul,ih,smul_smul,mult_cons,
      abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _),act_cons]

end Lift
end FeedbackProof
end
