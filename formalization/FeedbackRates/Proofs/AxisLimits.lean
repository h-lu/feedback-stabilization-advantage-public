module

public import FeedbackRates.Proofs.CornerLimit

/-!
# Exterior coordinate limits for the two binary letters

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Binary
open Subseq Pivot
variable (P : Counter d) (l : Vec d) (w u : Word 2)

open Couple hiding last padded

theorem full : prod (T P l) w = D (B P l) 0 (last d) w := by
  by_cases e : w = []
  · simp [e]
  rw [T,Couple.padded (triangular P l) _ _ e]
  ext i j
  simp [D,keep,mask,show ∀ k, k ≤ last d from Fin.le_last]

theorem top_limit : Tendsto (fun n : ℕ => (((16:ℝ)⁻¹) • T P l 0)^n) atTop (𝓝 (E 0)) := by
  have a := D_upper (triangular P l) 0 (last d) [0]
  rw [← full,prod_cons,prod_nil,Matrix.one_mul] at a
  refine left_limit (scalar_upper _ a) ?_ ?_ ?_ (axis_self 0)
  · intro i h
    induction i using layers_ind
    · contradiction
    all_goals norm_num [t_zero,P.diag]
  · funext i
    rw [Matrix.smul_mulVec,Pi.smul_apply,Matrix.mulVec,coord_axis]
    induction i using layers_ind <;> norm_num [t_zero,axis]
  funext i
  rw [Matrix.vecMul_smul,Pi.smul_apply,Matrix.vecMul,axis_coord]
  induction i using layers_ind <;> norm_num [t_zero,axis]

theorem bottom_limit : Tendsto (fun n : ℕ => (T P l 1)^n) atTop (𝓝 (E (last d))) := by
  have a := D_upper (triangular P l) 0 (last d) [1]
  rw [← full,prod_cons,prod_nil,Matrix.one_mul] at a
  refine right_limit a ?_ ?_ ?_ (axis_self (last d))
  · intro i h
    induction i using layers_ind
    · norm_num [t_one]
    · norm_num [t_one,P.diag]
    contradiction
  · funext i
    rw [Matrix.vecMul,axis_coord]
    induction i using layers_ind <;> norm_num [t_one,axis,Ne.symm end_ne]
  funext i
  rw [Matrix.mulVec,coord_axis]
  induction i using layers_ind <;> norm_num [t_one,axis,Ne.symm end_ne]


variable {X Y : Word 2} {y x : Vec (d+2)} {s : ℝ}

theorem corner_bound (z : Data (B P l) 0 (last d) X Y y x)
    (h : ∀ v, 0 ≤ s * pairing (B P l) 0 (last d) y x v) : 0 ≤ s * S P l w := by
  let g (M : Mat (d+2)) := s * dotProduct y (M.mulVec x)
  have c : Continuous g := by unfold g; fun_prop
  have e : s * S P l w = g (E 0 * prod (T P l) w * E (last d)) := by
    unfold g
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,E_col (last d),z.xb,one_smul,E_col,
      dotProduct_smul,coord_axis,z.la,smul_eq_mul,mul_one,S_col]
    rfl
  rw [e]
  apply ge_of_tendsto ((c.tendsto _).comp
    (((top_limit P l).mul_const (prod (T P l) w)).mul (bottom_limit P l)))
  filter_upwards with n
  have b := mul_nonneg (pow_nonneg (show (0:ℝ) ≤ 16⁻¹ by norm_num) n)
    (h (repeatWord [1] n ++ w ++ repeatWord [0] n))
  rw [pairing,← full,prod_append,prod_append,prod_repeat,prod_repeat] at b
  simp only [prod_cons,prod_nil,Matrix.one_mul] at b
  simp only [Function.comp_apply,g,smul_pow,Matrix.smul_mul,Matrix.smul_mulVec,dotProduct_smul,
    smul_eq_mul,Matrix.mul_assoc]
  rwa [mul_left_comm]

theorem detects (h : invariant P l) (p : ∃ w, 0 < f P l w) :
    F (B P l) < L (B P l) ↔ ∃ w, f P l w < 0 := by
  have c := (critical_rate P l).1
  obtain ⟨X,Y,y,x,e⟩ := (prove_coupling _ _ _ _ c).1
  have z := given c.1 c.2.1 c.2.2.1 e
  rw [((prove_coupling _ _ _ _ c).2 X Y y x e).1]
  constructor
  · rw [z.sign_set]
    rintro ⟨⟨_,⟨w,rfl⟩,t⟩,_⟩
    by_contra! nn
    apply t.not_ge
    apply ge_of_tendsto (One.converges z w)
    filter_upwards with n
    rw [One.approximant,← full]
    exact mul_nonneg (pow_nonneg (inv_pos.mpr (zero_lt_one.trans z.high)).le _)
      (mono P l _ nn).1
  intro neg
  by_contra bad
  obtain ⟨s,hs,b⟩ := z.one_side bad
  obtain ⟨⟨_,⟨u,rfl⟩,t⟩,⟨_,⟨v,rfl⟩,r⟩⟩ := (transfer P l h p).mpr neg
  rcases lt_or_ge s 0 with lt|ge
  · exact (mul_neg_of_neg_of_pos lt r).not_ge (corner_bound P l v z b)
  have q : 0 < s := by rw [abs_of_nonneg ge] at hs; rw [hs]; exact zero_lt_one
  exact (mul_neg_of_pos_of_neg q t).not_ge (corner_bound P l u z b)

end Binary
end FeedbackProof
end
