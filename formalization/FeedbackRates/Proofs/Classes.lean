module

public import FeedbackRates.Proofs.Formulas
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Growth of projective product classes and maximal products

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d}

def scalarClass (P : Mat d) := {Q | ∃ c : ℝ, c ≠ 0 ∧ Q = c • P}

def classSet (A : Family m d) (n : ℕ) : Finset (Set (Mat d)) := by
  classical
  exact (words m n).image fun w => scalarClass (prod A w)

theorem class_mem {n : ℕ} {S : Set (Mat d)} :
    S ∈ classSet A n ↔ ∃ w : Word m, w.length = n ∧ S = scalarClass (prod A w) := by
  classical
  simp [classSet,eq_comm]

theorem class_card (A : Family m d) (n : ℕ) : classes A n = (classSet A n).card := by
  rw [classes,← Set.ncard_coe_finset]
  congr 1
  exact Set.ext fun _ => class_mem.symm

theorem class_self (P : Mat d) : P ∈ scalarClass P := ⟨1,one_ne_zero,by simp⟩

theorem class_smul (P : Mat d) {a : ℝ} (ha : a ≠ 0) :
    scalarClass (a • P) = scalarClass P := by
  ext Q
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b*a,mul_ne_zero hb ha,smul_smul _ _ _⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b/a,div_ne_zero hb ha,by rw [smul_smul,div_mul_cancel₀ _ ha]⟩

theorem class_set_product (P Q : Mat d) :
    {R | ∃ U ∈ scalarClass P, ∃ V ∈ scalarClass Q, R = V * U} = scalarClass (Q * P) := by
  ext R
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,_,⟨b,hb,rfl⟩,rfl⟩
    exact ⟨b*a,mul_ne_zero hb ha,by rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]⟩
  · rintro ⟨a,ha,rfl⟩
    exact ⟨P,class_self P,a • Q,⟨a,ha,rfl⟩,(Matrix.smul_mul _ _ _).symm⟩

theorem class_submul (A : Family m d) :
    Submultiplicative (fun n => (classes A n : ℝ)) := by
  intro n l
  simp only [class_card]
  norm_cast
  rw [← Finset.card_product]
  let f (p : Set (Mat d) × Set (Mat d)) := {R | ∃ U ∈ p.1, ∃ V ∈ p.2, R = V * U}
  apply Finset.card_le_card_of_surjOn f
  intro S hS
  obtain ⟨w,hw,rfl⟩ := class_mem.mp hS
  let u := w.take n
  let v := w.drop n
  refine ⟨(scalarClass (prod A u),scalarClass (prod A v)),Finset.mem_product.mpr
    ⟨class_mem.mpr ⟨u,?_,rfl⟩,class_mem.mpr ⟨v,?_,rfl⟩⟩, ?_⟩
  · simp [u,hw]
  · simp [v,hw]
  · exact (class_set_product (prod A u) (prod A v)).trans (by rw [← prod_append,show u ++ v = w from List.take_append_drop _ _])

theorem classes_le (A : Family m d) (n : ℕ) : classes A n ≤ m^n := by
  classical
  rw [class_card,classSet]
  apply Finset.card_image_le.trans
  rw [words]
  exact Finset.card_image_le.trans (by simp)

theorem class_ne [NeZero m] (A : Family m d) (n : ℕ) : (classSet A n).Nonempty := by
  obtain ⟨w,hw⟩ := words_ne (m := m) n
  exact ⟨_,class_mem.mpr ⟨w,mem_words.mp hw,rfl⟩⟩

theorem class_pos [NeZero m] (A : Family m d) (n : ℕ) : 0 < classes A n := by
  rw [class_card]
  exact Finset.card_pos.mpr (class_ne A n)

theorem representatives [NeZero m] [NeZero d] (p : 0 < L A) (n : ℕ) :
    ∃ rep : Set (Mat d) → Word m, ∀ S ∈ classSet A n,
      (rep S).length = n ∧ S = scalarClass (prod A (rep S)) ∧
      ∀ w : Word m, w.length = n → S = scalarClass (prod A w) →
        ∀ x, eucl ((prod A (rep S)).mulVec x) ≤ eucl ((prod A w).mulVec x) := by
  classical
  have claim (S) (hs : S ∈ classSet A n) :
      ∃ v : Word m, v.length = n ∧ S = scalarClass (prod A v) ∧
        ∀ w : Word m, w.length = n → S = scalarClass (prod A w) →
          ∀ x, eucl ((prod A v).mulVec x) ≤ eucl ((prod A w).mulVec x) := by
    let W := (words m n).filter (fun w => S = scalarClass (prod A w))
    obtain ⟨u,hu,eu⟩ := class_mem.mp hs
    have ne : W.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨mem_words.mpr hu,eu⟩⟩
    obtain ⟨v,hv,bv⟩ := W.exists_min_image (fun v => op eucl (prod A v)) ne
    obtain ⟨hv',ev⟩ := Finset.mem_filter.mp hv
    refine ⟨v,mem_words.mp hv',ev,fun w hw ew x => ?_⟩
    have eq : prod A w ∈ scalarClass (prod A v) := by rw [← ev,ew]; exact class_self _
    obtain ⟨a,_,ha⟩ := eq
    have b := bv w (Finset.mem_filter.mpr ⟨mem_words.mpr hw,ew⟩)
    rw [ha,eucl_norm.op_smul] at b
    rw [ha,Matrix.smul_mulVec,eucl_norm.smul]
    have pos := (pow_pos p _).trans_le (L_pow A eucl_norm v)
    exact le_mul_of_one_le_left (eucl_norm.nn _) (le_of_mul_le_mul_right (by simpa using b) pos)
  choose! f hf using claim
  exact ⟨f,hf⟩

theorem class_limit [NeZero m] (A : Family m d) :
    ∃ h : ℝ, Tendsto (fun n => root n (classes A n)) atTop (𝓝 h) ∧ 1 ≤ h ∧ h ≤ m := by
  have lim : Tendsto (fun n => root n (classes A n)) atTop (𝓝 (class_submul A).lim) := by
    simpa [root,one_div] using (class_submul A).tendsto_lim (fun _ => Nat.cast_nonneg _)
  refine ⟨_,lim,ge_of_tendsto lim ?_, le_of_tendsto lim ?_⟩
  · exact Eventually.of_forall fun n => Real.one_le_rpow (by exact_mod_cast class_pos A n) (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (root_le_root (Nat.cast_nonneg _) (show (classes A n : ℝ) ≤ (m:ℝ)^n from
      by exact_mod_cast classes_le A n) n).trans (root_pow (Nat.cast_nonneg m) hn).le

theorem maxOp_greatest [NeZero m] (A : Family m d) (n : ℕ) :
    IsGreatest {a | ∃ w : Word m, w.length = n ∧ a = op eucl (prod A w)} (maxOp A n) := by
  obtain ⟨u,hu,bu⟩ := (words m n).exists_max_image (fun w => op eucl (prod A w)) (words_ne n)
  have e : IsGreatest {a | ∃ w : Word m, w.length = n ∧ a = op eucl (prod A w)}
      (op eucl (prod A u)) := by
    refine ⟨⟨u,mem_words.mp hu,rfl⟩,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact bu w (mem_words.mpr hw)
  rw [maxOp,e.csSup_eq]
  exact e

theorem maxOp_lb [NeZero m] [NeZero d] (A : Family m d) (n : ℕ) :
    L A^n ≤ maxOp A n := by
  obtain ⟨w,hw,e⟩ := (maxOp_greatest A n).1
  rw [e,← hw]
  exact L_pow A eucl_norm w

theorem maxOp_submul [NeZero m] [NeZero d] (A : Family m d) : Submultiplicative (maxOp A) := by
  intro n l
  obtain ⟨w,hw,e⟩ := (maxOp_greatest A (n+l)).1
  rw [e]
  have eq := congrArg (prod A) (List.take_append_drop n w)
  rw [prod_append] at eq
  rw [← eq,mul_comm (maxOp A n)]
  refine (eucl_norm.op_mul _ _).trans (mul_le_mul
    ((maxOp_greatest A l).2 ⟨w.drop n,by simp [hw],rfl⟩)
    ((maxOp_greatest A n).2 ⟨w.take n,by simp [hw],rfl⟩) (eucl_norm.op_nn _)
    ((pow_nonneg (L_nn _) _).trans (maxOp_lb A _)))

theorem maxOp_limit [NeZero m] [NeZero d] (A : Family m d) :
    ∃ M, Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 M) ∧ L A ≤ M := by
  have lim : Tendsto (fun n => root n (maxOp A n)) atTop (𝓝 (maxOp_submul A).lim) := by
    simpa [root,one_div] using (maxOp_submul A).tendsto_lim
      (fun n => (pow_nonneg (L_nn A) _).trans (maxOp_lb A n))
  refine ⟨_,lim,ge_of_tendsto lim ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_root ((pow_nonneg (L_nn A) _).trans (maxOp_lb A n)) (L_nn A) hn).mpr (maxOp_lb A n)

end FeedbackProof
end
