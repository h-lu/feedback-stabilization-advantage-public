module

public import FeedbackRates.Proofs.Pairing

/-!
# A vector with a uniform lower bound when the pairings are one-sided

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

theorem kept_norm (y' : supported a b y) (P : Mat d) :
    ‖(keep a b P).mulVec y‖ ≤ ‖P.mulVec y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  by_cases h : a ≤ i ∧ i ≤ b
  · have e : (keep a b P).mulVec y i = P.mulVec y i := by
      simp only [Matrix.mulVec,dotProduct]
      apply Finset.sum_congr rfl
      intro j _
      by_cases k : a ≤ j ∧ j ≤ b
      · simp [keep,mask,h.1,h.2,k.1,k.2]
      simp [y' j k]
    rw [e]
    exact norm_le_pi_norm _ _
  rw [outside_row _ _ _ _ h,y' i h,mul_zero,norm_zero]
  exact norm_nonneg _

def size (l : Vec d) := max 1 (∑ i, |l i|)

theorem size_ge (l : Vec d) : 1 ≤ size l := le_max_left _ _

theorem dot_bound (l x : Vec d) : |dotProduct l x| ≤ size l * ‖x‖ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (coord_pi x i) (abs_nonneg _)

theorem amplified (z : Data A a b X Y l x) (s : ℝ) (w : Word 2)
    (h : 0 ≤ ratio A a b w * (s * pairing A a b l x w)) :
    |ratio A a b w| ≤ size l * ‖(D A a b w).mulVec (axis a + s • x)‖ := by
  apply le_trans _ (dot_bound l _)
  rw [Matrix.mulVec_add,col_a z.tri,Matrix.mulVec_smul,dotProduct_add,
    dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,coord_axis,z.la,mul_one]
  change |ratio A a b w| ≤ |ratio A a b w + s * pairing A a b l x w|
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs,sq_abs]
  nlinarith [sq_nonneg (s * pairing A a b l x w)]

theorem fixed_coord (z : Data A a b X Y l x) (s' : |s| = 1) (w : Word 2) :
    1 ≤ size l * ‖(D A a b w).mulVec (axis a + s • x)‖ := by
  apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) (size_ge l))
  apply le_trans _ (coord_pi _ b)
  rw [coordinate z.reg z.tri]
  simp [axis,Pi.single_eq_of_ne z.lt.ne',z.xb,s']

theorem rescale [NeZero d] (r : regular A) (h : upper A) (y' : supported a b y) (w : Word 2) :
    L A ^ w.length * (factor A b w * ‖(D A a b w).mulVec y‖) ≤ ‖(prod A w).mulVec y‖ := by
  rw [← mul_assoc,factor,mul_div_cancel₀ _ (pow_pos (Plane.regular_L r) _).ne']
  apply le_trans _ (kept_norm y' (prod A w))
  rw [D,keep,fraction,mask_smul,Matrix.smul_mulVec,norm_smul,Real.norm_eq_abs,abs_inv,
    mul_inv_cancel_left₀ (diag_pos r h _ _).ne']

theorem needs_sign [NeZero d] (c : Meet A a b p) (z : Data A a b X Y l x)
    (gap : F A < L A) : bothSigns (signs A a b l x) := by
  by_contra no
  obtain ⟨s,s',m⟩ := z.one_side no
  let y := axis a + s • x
  have hy : supported a b y := by
    intro i ne
    have g : i ≠ a := by rintro rfl; exact ne ⟨le_rfl,c.lt.le⟩
    simp [y,axis,Pi.single_eq_of_ne g,z.xs i ne]
  have pl := Plane.regular_L c.reg
  have pu := zero_lt_one.trans_le (size_ge l)
  apply gap.not_ge (away (x := y) pi_norm pl (inv_pos.mpr pu) ?_)
  intro w
  have line : 1 ≤ factor A b w * (size l * ‖(D A a b w).mulVec y‖) := by
    rcases c.large w with b|b
    · exact b.trans (le_mul_of_one_le_right (scale_pos c.reg c.tri _ _).le (fixed_coord z s' w))
    exact b.trans (mul_le_mul_of_nonneg_left (amplified z s w (z.off_sign m w w))
      (scale_pos c.reg c.tri _ _).le)
  apply le_trans _ (rescale c.reg c.tri hy w)
  rw [inv_mul_le_iff₀ pu]
  exact (le_mul_of_one_le_right (pow_pos pl _).le line).trans_eq (by ring)

end Couple
end FeedbackProof
end
