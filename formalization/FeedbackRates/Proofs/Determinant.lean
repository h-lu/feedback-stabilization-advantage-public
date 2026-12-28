module

public import FeedbackRates.Proofs.Commuting

/-!
# Determinant bound by a finite covering of the unit cube

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open MeasureTheory
variable {A : Family m d}

theorem regular_prod (h : regular A) (w : Word m) : (prod A w).det ≠ 0 := by
  induction w with
  | nil => simp
  | cons i w ih => rw [prod_cons,Matrix.det_mul]; exact mul_ne_zero ih (h i)

theorem unimod_prod (h : unimod A) (w : Word m) : |(prod A w).det| = 1 := by
  induction w with
  | nil => simp
  | cons i w ih => rw [prod_cons,Matrix.det_mul,abs_mul,ih,h i,one_mul]

theorem unimod_regular (h : unimod A) : regular A := fun i => abs_pos.mp (by rw [h i]; norm_num)

theorem sum_words_succ (n : ℕ) (f : Word m → ℝ) :
    ∑ w ∈ words m (n+1), f w = ∑ i, ∑ w ∈ words m n, f (i::w) := by
  let g : Fin m × Word m → Word m := fun p => p.1 :: p.2
  have e : words m (n+1) = (Finset.univ ×ˢ words m n).image g := by
    ext w
    cases w <;> simp [g]
  rw [e,Finset.sum_image,Finset.sum_product]
  · rintro ⟨i,v⟩ _ ⟨j,w⟩ _ h
    simpa [g] using h

theorem sum_det (A : Family m d) (n : ℕ) :
    ∑ w ∈ words m n, |(prod A w).det|⁻¹ = (∑ i, |(A i).det|⁻¹)^n := by
  induction n with
  | zero =>
    have e : words m 0 = {[]} := by ext; simp
    simp [e]
  | succ n ih =>
    rw [sum_words_succ,pow_succ',← ih,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [prod_cons,Matrix.det_mul,abs_mul,mul_inv_rev,Finset.mul_sum]

def cube (d : ℕ) (z : ℝ) : Set (Vec d) := Icc (-(fun _ => z)) (fun _ => z)

theorem cube_iff {x : Vec d} {z : ℝ} (hz : 0 ≤ z) : x ∈ cube d z ↔ ‖x‖ ≤ z := by
  rw [pi_norm_le_iff_of_nonneg hz]
  simp only [cube,mem_Icc,Pi.le_def,Pi.neg_apply,Real.norm_eq_abs,abs_le,forall_and]

theorem volume_cube {z : ℝ} (d : ℕ) (hz : 0 ≤ z) : volume.real (cube d z) = 2^d * z^d := by
  simp [cube,box_volume (fun _ => z : Vec d) (fun _ => hz)]

theorem volume_pre_cube (P : Mat d) (h : P.det ≠ 0) {z : ℝ} (hz : 0 ≤ z) :
    volume.real ((Matrix.toLin' P) ⁻¹' cube d z) = |P.det|⁻¹ * (2^d * z^d) := by
  have ne : LinearMap.det (Matrix.toLin' P) ≠ 0 := by rwa [LinearMap.det_toLin']
  rw [measureReal_def,Measure.addHaar_preimage_linearMap volume ne,LinearMap.det_toLin',
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,← measureReal_def,
    volume_cube d hz]

theorem det_ineq [NeZero m] [NeZero d] (reg : regular A) (n : ℕ) :
    1 ≤ (∑ i, |(A i).det|⁻¹)^n * ballRadius A (fun x => ‖x‖) n ^ d := by
  let z := ballRadius A (fun x => ‖x‖) n
  have hz : 0 ≤ z := ball_nn A pi_norm n
  let U (w : Word m) := Matrix.toLin' (prod A w) ⁻¹' cube d z
  have cov : cube d 1 = ⋃ w ∈ words m n, cube d 1 ∩ U w := by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,b⟩ := word_ball A pi_norm n x ((cube_iff zero_le_one).mp hx)
      exact mem_iUnion₂.mpr ⟨w,mem_words.mpr hw,hx,(cube_iff hz).mpr b⟩
    intro hx
    obtain ⟨_,_,h⟩ := mem_iUnion₂.mp hx
    exact h.1
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^d by positivity)
  calc
    (2:ℝ)^d * 1 = volume.real (cube d 1) := by rw [volume_cube d zero_le_one,one_pow]
    _ ≤ ∑ w ∈ words m n, volume.real (cube d 1 ∩ U w) := by
      conv => lhs; rw [cov]
      exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ w ∈ words m n, |(prod A w).det|⁻¹ * (2^d * z^d) := by
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← volume_pre_cube _ (regular_prod reg w) hz]
      refine measureReal_mono inter_subset_right ?_
      have ne : LinearMap.det (Matrix.toLin' (prod A w)) ≠ 0 := by
        rw [LinearMap.det_toLin']; exact regular_prod reg w
      rw [Measure.addHaar_preimage_linearMap volume ne]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top isCompact_Icc.measure_lt_top.ne
    _ = _ := by rw [← Finset.sum_mul, sum_det]; unfold z; ring


theorem det_lower [NeZero m] [NeZero d] (reg : regular A) :
    (∑ i, |(A i).det|⁻¹) ^ (-(1:ℝ) / d) ≤ F A := by
  let S := ∑ i, |(A i).det|⁻¹
  have ps : 0 < S := Finset.sum_pos (fun i _ => inv_pos.mpr (abs_pos.mpr (reg i)))
    Finset.univ_nonempty
  have pd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply (F_limit A pi_norm).2.2
  rintro _ ⟨n,hn,rfl⟩
  apply (le_root (ball_nn A pi_norm _) (Real.rpow_nonneg ps.le _) hn).mpr
  apply (pow_le_pow_iff_left₀ (pow_nonneg (Real.rpow_nonneg ps.le _) n) (ball_nn A pi_norm _)
    (NeZero.ne d)).mp
  rw [← pow_mul,mul_comm n d,pow_mul,← Real.rpow_mul_natCast ps.le,div_mul_cancel₀ _ pd,
    Real.rpow_neg_one,inv_pow,inv_le_iff_one_le_mul₀ (pow_pos ps _)]
  rw [mul_comm]
  exact det_ineq reg n

theorem prove_commutingAndDet :
  ∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
    ((∀ i j, Commute (A i) (A j)) → F A = L A) ∧
    (regular A → (∑ i, |(A i).det|⁻¹) ^ (-(1 : ℝ) / d) ≤ F A) := by
  intro m d hm hd A
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨commuting_rates,det_lower⟩

end FeedbackProof
end
