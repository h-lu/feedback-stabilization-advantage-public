module

public import FeedbackRates.Proofs.ProjectionEvent

/-!
# Tensor blocks and projection onto a common event line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

def simple (x : Vec 3) (y : Vec 2) : Vec (3*2) :=
  fun i => let z : Fin 3 × Fin 2 := finProdFinEquiv.symm i
           x z.1 * y z.2

@[simp] theorem simple_at (x : Vec 3) (y : Vec 2) (i : Fin 3) (j : Fin 2) :
    simple x y (finProdFinEquiv (i,j)) = x i * y j := by simp [simple]

@[simp] theorem simple_zero (x : Vec 3) : simple x 0 = 0 := by ext; simp [simple]

theorem simple_smul (x : Vec 3) (y : Vec 2) (a : ℝ) :
    a • simple x y = simple x (a • y) := by
  ext
  simp [simple,mul_left_comm]

@[simp] theorem simple_norm (x : Vec 3) (y : Vec 2) : ‖simple x y‖ = ‖x‖ * ‖y‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective i
    rw [simple_at,norm_mul]
    exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
  rw [mul_comm,← Real.norm_of_nonneg (norm_nonneg y),← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [Pi.smul_apply,smul_eq_mul,norm_mul,Real.norm_of_nonneg (norm_nonneg _),mul_comm,← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  simpa only [simple_at,Pi.smul_apply,smul_eq_mul] using
    norm_le_pi_norm (simple x y) (finProdFinEquiv (i,j))

def tensor (M : Mat 3) (P : Mat 2) : Mat (3*2) :=
  Matrix.of fun i j => let a : Fin 3 × Fin 2 := finProdFinEquiv.symm i
                       let b : Fin 3 × Fin 2 := finProdFinEquiv.symm j
                       M a.1 b.1 * P a.2 b.2

@[simp] theorem tensor_at (M : Mat 3) (P : Mat 2) (i k : Fin 3) (j l : Fin 2) :
    tensor M P (finProdFinEquiv (i,j)) (finProdFinEquiv (k,l)) = M i k * P j l := by
  simp [tensor]

theorem tensor_act (M : Mat 3) (P : Mat 2) (x : Vec 3) (y : Vec 2) :
    (tensor M P).mulVec (simple x y) = simple (M.mulVec x) (P.mulVec y) := by
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective i
  rw [simple_at]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 2)),Fintype.sum_prod_type,Finset.sum_mul]
  simp only [tensor_at,simple_at,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensor_projection (K : Hist.Kit k) (x : Vec (3*2)) :
    ∃ y : Vec 2, (tensor K.projection 1).mulVec x = simple K.u y := by
  let f (j : Fin 2) (i : Fin 3) := x (finProdFinEquiv (i,j))
  refine ⟨fun j => -dotProduct K.v (f j),?_⟩
  funext i
  obtain ⟨⟨a,b⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := 2)).surjective i
  rw [simple_at,mul_comm (K.u a)]
  change _ = ((-dotProduct K.v (f b)) • K.u) a
  rw [← K.proj_apply]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv (m := 3) (n := 2)),Fintype.sum_prod_type]
  simp only [tensor_at,Matrix.one_apply,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,f]

end Stack
end FeedbackProof
end
