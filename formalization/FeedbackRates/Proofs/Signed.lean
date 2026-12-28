module

public import FeedbackRates.Proofs.Approach

/-!
# A signed pair controlled by the order of two consecutive letters

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

def signed (s : ℝ) :=
  duo !![-s ^ 2, (s ^ 4)⁻¹; 0, (s ^ 4)⁻¹] !![-s⁻¹, 0; 0, s ^ 2]

variable {s a t : ℝ}

theorem signed_diag (p : 0 < s) (w : Word 2) :
    let P := prod (signed s) w
    P 1 0 = 0 ∧ P 0 0 ^ 2 * P 1 1 = 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨e,b⟩ := ih
    fin_cases i <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,e,show signed s 0 =
        !![-s ^ 2, (s ^ 4)⁻¹; 0, (s ^ 4)⁻¹] from rfl,show signed s 1 =
        !![-s⁻¹, 0; 0, s ^ 2] from rfl] <;>
      field_simp <;> linarith

theorem signed_period (p : 0 < s) :
    prod (signed s) [0,1,1,0,1,1] = 1 := by
  simp only [prod_cons,prod_nil,one_mul,signed,duo,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  ring

theorem signed_L (p : 0 < s) : L (signed s) = 1 := by
  apply le_antisymm
  · have b := L_pow (signed s) eucl_norm [0,1,1,0,1,1]
    rw [signed_period p,eucl_norm.op_one] at b
    exact (pow_le_pow_iff_left₀ (L_nn _) zero_le_one (by decide :
      ([0,1,1,0,1,1] : Word 2).length ≠ 0)).mp (b.trans_eq (one_pow _).symm)
  by_contra! e
  obtain ⟨w,_,h⟩ := (L_iff eucl_norm zero_lt_one).mp e
  rw [one_pow] at h
  have a := (op_entry _ 0 0).trans_lt h
  have b := (op_entry _ 1 1).trans_lt h
  have sq := pow_le_pow_left₀ (abs_nonneg _) a.le 2
  rw [sq_abs,one_pow] at sq
  have u := mul_le_of_le_one_left (abs_nonneg (prod (signed s) w 1 1)) sq
  rw [← abs_of_nonneg (sq_nonneg (prod (signed s) w 0 0)),← abs_mul,(signed_diag p w).2,abs_one] at u
  exact b.not_ge u

theorem signed_step (p : 0 < s) (t : ℝ) :
    (signed s 1).mulVec (point t) = (s^2) • point (- (s^3)⁻¹*t) := by
  ext i
  fin_cases i <;> simp [signed,duo,point,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  field_simp

theorem signed_return (p : 0 < s) (t : ℝ) :
    (prod (signed s) [1,0]).mulVec (point t) = (s⁻¹)^2 • point (1+s^3*t) ∧
    (prod (signed s) [0,1]).mulVec (point t) = (s⁻¹)^2 • point (s^3*t-(s^3)⁻¹) := by
  constructor <;> ext i <;> fin_cases i <;>
    simp [signed,duo,point,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    field_simp <;> ring

theorem signed_interval (ha : 1 < a) (b : a ≤ 2) (ht : t ∈ Icc (-1) a⁻¹) :
    1 + a*t ∈ Icc (-1) a⁻¹ ∨ a*t - a⁻¹ ∈ Icc (-1) a⁻¹ := by
  have p := zero_lt_one.trans ha
  have l := mul_le_mul_of_nonneg_left ht.1 p.le
  have u := mul_le_mul_of_nonneg_left ht.2 p.le
  have h : 1 ≤ 2*a⁻¹ := by rw [← div_eq_mul_inv,le_div_iff₀ p]; linarith
  rw [mul_inv_cancel₀ p.ne'] at u
  rcases le_total (1+a*t) a⁻¹ with e|e
  · exact Or.inl ⟨by linarith,e⟩
  exact Or.inr ⟨by linarith,by linarith⟩


theorem signed_axis (s : ℝ) :
    (signed s 0).mulVec (axis 0) = -(s^2) • axis 0 ∧
    (signed s 1).mulVec (axis 0) = -s⁻¹ • axis 0 := by
  constructor <;> ext i <;> fin_cases i <;> simp [signed,duo,axis]

theorem signed_F (hs : 1 < s) (le : s^3 ≤ 2) : F (signed s) = s⁻¹ := by
  have p := zero_lt_one.trans hs
  have pi := inv_pos.mpr p
  apply le_antisymm
  · apply le_of_forall_gt
    intro r hr
    have pr := pi.trans hr
    have a : 1 < s^3 := one_lt_pow₀ hs (by decide)
    have b : (s^3)⁻¹ < 1 := inv_lt_one_of_one_lt₀ a
    have u : |-(s^3)⁻¹| < 1 := by rwa [abs_neg,abs_of_pos (by positivity)]
    apply shrinks_F pr.le
    apply plane_cases (fun _ h => shrinks_smul h)
    · exact shrinks_eigen 1 (signed_axis s).2 (by rwa [abs_neg,abs_of_pos pi])
    apply shrinks_entry pr 1 u (fun y => ⟨_,signed_step p y⟩)
      (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by positivity : 0 < (s^3)⁻¹))
    intro y hy
    have c : (s⁻¹)^2 / r^2 < 1 :=
      (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hr pi.le (by decide))
    apply shrinks_return (S := Icc (-1) (s^3)⁻¹) pr (by positivity) c (fun _ h => abs_le.mpr ⟨h.1,h.2.trans b.le⟩) hy
    intro z hz
    have eq : |(s⁻¹)^2| ≤ (s⁻¹)^2 / r^2 * r^2 := by
      rw [abs_of_pos (by positivity),div_mul_cancel₀ _ (by positivity)]
    rcases signed_interval a le hz with f|f
    · exact ⟨[1,0],_,_,f,(signed_return p z).1,eq⟩
    exact ⟨[0,1],_,_,f,(signed_return p z).2,eq⟩
  apply axis_lb pi
  intro i
  fin_cases i
  · refine ⟨_,(signed_axis s).1,?_⟩
    rw [abs_neg,abs_of_pos (by positivity)]
    exact (inv_lt_one_of_one_lt₀ hs).le.trans (one_le_pow₀ hs.le)
  exact ⟨_,(signed_axis s).2,by rw [abs_neg,abs_of_pos pi]⟩

theorem prove_signedPair :
  ∀ s : ℝ, 1 < s → s ^ 3 ≤ 2 →
    let A := duo !![-s ^ 2, (s ^ 4)⁻¹; 0, (s ^ 4)⁻¹] !![-s⁻¹, 0; 0, s ^ 2]
    L A = 1 ∧ F A = s⁻¹ := by
  intro s hs b
  exact ⟨signed_L (zero_lt_one.trans hs),signed_F hs b⟩

end FeedbackProof
end
