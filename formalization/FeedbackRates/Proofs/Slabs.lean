module

public import FeedbackRates.Proofs.Classes
public import FeedbackRates.Proofs.Singular
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# One and two coordinate slab estimates and the volume argument

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open MeasureTheory
variable {A : Family m d} {N : Vec d → ℝ} {z : ℝ}

def eball (d : ℕ) : Set (Vec d) := {x | eucl x ≤ 1}

def slab (P : Mat d) (z : ℝ) := {x ∈ eball d | eucl (P.mulVec x) ≤ z}

theorem eball_compact : IsCompact (eball d) := by
  apply (isCompact_Icc (a := fun _ : Fin d => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
    (isClosed_le eucl_norm.continuous continuous_const)
  intro x hx
  exact ⟨fun i => (abs_le.mp ((coord_bound x i).trans hx)).1,
    fun i => (abs_le.mp ((coord_bound x i).trans hx)).2⟩

theorem eball_pos (d : ℕ) : 0 < volume.real (eball d) := by
  have pos : 0 < volume (eball d) :=
    volume.measure_pos_of_mem_nhds (x := 0)
      ((eucl_norm.continuous.tendsto 0).eventually (ge_mem_nhds (by rw [eucl_norm.zero]; norm_num)))
  exact ENNReal.toReal_pos pos.ne' eball_compact.measure_lt_top.ne

theorem box_volume (a : Vec d) (ha : ∀ i, 0 ≤ a i) :
    volume.real (Icc (-a) a) = 2^d * ∏ i, a i := by
  rw [measureReal_def,Real.volume_Icc_pi_toReal (show -a ≤ a from fun i => neg_le_self (ha i))]
  simp only [Pi.neg_apply,sub_neg_eq_add,← two_mul,Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]

theorem slab_box (P : Mat d) (a : Vec d) (ha : ∀ i, 0 ≤ a i)
    (b : ∀ x ∈ slab P z, ∀ i, |svCoord P x i| ≤ a i) :
    volume.real (slab P z) ≤ 2^d * ∏ i, a i := by
  let f := (svCoord P).toLinearMap
  have hp : |LinearMap.det f| = 1 := svCoord_det P
  have ne : LinearMap.det f ≠ 0 := abs_pos.mp (hp.symm ▸ zero_lt_one)
  have he : volume (f ⁻¹' Icc (-a) a) = volume (Icc (-a) a) := by
    rw [Measure.addHaar_preimage_linearMap volume ne,abs_inv,hp,inv_one,ENNReal.ofReal_one,one_mul]
  rw [← box_volume a ha, measureReal_def,measureReal_def,← he]
  apply ENNReal.toReal_mono (by rw [he]; exact isCompact_Icc.measure_lt_top.ne)
  apply measure_mono
  intro x hx
  exact ⟨fun i => (abs_le.mp (b x hx i)).1,fun i => (abs_le.mp (b x hx i)).2⟩

theorem slab_one [NeZero d] (P : Mat d) (hp : 0 < op eucl P) (hz : 0 ≤ z) :
    volume.real (slab P z) * op eucl P ≤ 2^d * z := by
  let a : Vec d := fun i => if i = 0 then z / op eucl P else 1
  have ha (i) : 0 ≤ a i := by unfold a; split <;> positivity
  have hb (x) (hx : x ∈ slab P z) (i) : |svCoord P x i| ≤ a i := by
    unfold a
    split
    · rename_i hi
      subst i
      apply (le_div_iff₀ hp).mpr
      rw [mul_comm,op_singular]
      exact (svCoord_bound P x 0).trans hx.2
    · exact (coord_bound _ _).trans ((svCoord_norm P x).le.trans hx.1)
  apply (mul_le_mul_of_nonneg_right (slab_box P a ha hb) hp.le).trans
  simp [a,mul_assoc,div_mul_cancel₀ _ hp.ne']

theorem slab_two [NeZero d] (hd : 2 ≤ d) (P : Mat d) (hp : 0 < op eucl P) (hz : 0 ≤ z) :
    volume.real (slab P z) * (op eucl P * second P) ≤ 2^d * z^2 := by
  rcases (second_nn P).eq_or_lt with hv|hv
  · rw [← hv,mul_zero,mul_zero]
    positivity
  let j : Fin d := ⟨1,hd⟩
  have hj : j ≠ 0 := by intro e; have he := congrArg Fin.val e; simp [j] at he
  let a : Vec d := fun i =>
    (if i = 0 then z / op eucl P else 1) * (if i = j then z / second P else 1)
  have ha (i) : 0 ≤ a i := by unfold a; split <;> split <;> positivity
  have hb (x) (hx : x ∈ slab P z) (i) : |svCoord P x i| ≤ a i := by
    by_cases e : i = 0
    · subst i
      simp only [a,ite_eq_left,ite_eq_right hj.symm,mul_one]
      rw [le_div_iff₀ hp,mul_comm,op_singular]
      exact (svCoord_bound P x 0).trans hx.2
    by_cases f : i = j
    · subst i
      simp only [a,ite_eq_right hj,ite_eq_left,one_mul]
      rw [le_div_iff₀ hv,mul_comm]
      exact (svCoord_bound P x j).trans hx.2
    · simp only [a,ite_eq_right e, ite_eq_right f,one_mul]
      exact (coord_bound _ _).trans ((svCoord_norm P x).le.trans hx.1)
  apply (mul_le_mul_of_nonneg_right (slab_box P a ha hb) (mul_nonneg hp.le hv.le)).trans
  simp only [a,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  exact le_of_eq (by field_simp)

theorem word_ball [NeZero m] [NeZero d] (A : Family m d) (h : IsNorm N) (n : ℕ)
    (x : Vec d) (hx : N x ≤ 1) :
    ∃ w : Word m, w.length = n ∧ N ((prod A w).mulVec x) ≤ ballRadius A N n := by
  by_cases he : x = 0
  · subst x
    exact ⟨List.replicate n 0,List.length_replicate,by simpa [h.zero] using ball_nn A h n⟩
  obtain ⟨w,hw,b⟩ := ball_word A h n (h.unit he)
  rw [Matrix.mulVec_smul,h.smul,abs_of_pos (inv_pos.mpr (h.pos he)),
    inv_mul_le_iff₀ (h.pos he)] at b
  exact ⟨w,hw,b.trans (mul_le_of_le_one_left (ball_nn A h n) hx)⟩

theorem mass_cover [NeZero m] [NeZero d] (p : 0 < L A) (n : ℕ)
    (b : ballRadius A eucl n ≤ z) :
    ∃ w : Word m, w.length = n ∧
      volume.real (eball d) ≤ classes A n * volume.real (slab (prod A w) z) := by
  obtain ⟨rep,good⟩ := representatives p n
  let V (S) := slab (prod A (rep S)) z
  have e : eball d = ⋃ S ∈ classSet A n, V S := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨w,hw,bw⟩ := word_ball A eucl_norm n x hx
      have hw' : scalarClass (prod A w) ∈ classSet A n := class_mem.mpr ⟨w,hw,rfl⟩
      exact mem_iUnion₂.mpr ⟨_,hw',hx,(good _ hw').2.2 w hw rfl x |>.trans (bw.trans b)⟩
    · intro x hx
      obtain ⟨_,_,h⟩ := mem_iUnion₂.mp hx
      exact h.1
  obtain ⟨T,hT,bT⟩ := (classSet A n).exists_max_image (fun S => volume.real (V S)) (class_ne A n)
  refine ⟨rep T,(good T hT).1,?_⟩
  rw [e,class_card]
  apply (measureReal_biUnion_finset_le _ _).trans
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul _ (fun S => volume.real (V S)) _ bT

theorem slab_products [NeZero m] [NeZero d] (hd : 2 ≤ d) (p : 0 < L A) :
    ∃ C > 0, ∀ n z, ballRadius A eucl n ≤ z →
      ∃ w : Word m, w.length = n ∧ op eucl (prod A w) ≤ C * classes A n * z ∧
        op eucl (prod A w) * second (prod A w) ≤ C * classes A n * z^2 := by
  have hv := eball_pos d
  refine ⟨2^d / volume.real (eball d),by positivity,fun n z b => ?_⟩
  obtain ⟨w,hw,bw⟩ := mass_cover p n b
  have hp := (pow_pos p _).trans_le (L_pow A eucl_norm w)
  have hz := (ball_nn A eucl_norm n).trans b
  have aux (u y : ℝ) (hu : 0 ≤ u) (hy : volume.real (slab (prod A w) z) * u ≤ 2^d * y) :
      u ≤ 2^d / volume.real (eball d) * classes A n * y := by
    apply le_of_mul_le_mul_left _ hv
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right bw hu
      _ = (classes A n : ℝ) * (volume.real (slab (prod A w) z) * u) := mul_assoc _ _ _
      _ ≤ (classes A n : ℝ) * (2^d * y) := mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
      _ = _ := by field_simp
  exact ⟨w,hw,aux _ _ hp.le (slab_one _ hp hz),
    aux _ _ (mul_nonneg hp.le (second_nn _)) (slab_two hd _ hp hz)⟩

end FeedbackProof
end
