module

public import FeedbackRates.Proofs.ClockInverse

/-!
# Propagation and detection of exponentially accurate low-rank approximations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

def limitOn (M : Matrix (Fin n) (Fin n) ℂ) (B : ℝ) := ∀ i j, ‖M i j‖ ≤ B

theorem limitOn.mul (a : limitOn M B) (b : limitOn N Y) (p : 0 ≤ B) :
    limitOn (M*N) (n*(B*Y)) := by
  intro i j
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B*Y) ?_).trans ?_)
  case refine_2 => rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  intro l _
  rw [norm_mul]
  exact mul_le_mul (a _ _) (b _ _) (norm_nonneg _) p

theorem limitOn.sub (a : limitOn M B) (b : limitOn N Y) :
    limitOn (M-N) (B+Y) := fun i j => (norm_sub_le _ _).trans (add_le_add (a i j) (b i j))

theorem limitOn.diag {f : Fin n → ℂ} (a : ∀ i, ‖f i‖ ≤ B) :
    limitOn (diagonal f) B := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact a _
  rw [norm_zero]
  exact (norm_nonneg _).trans (a i)

theorem small.add (a : small M k B) (b : small N m Y) :
    small (M+N) (k+m) (B+Y) := by
  obtain ⟨X,u,p⟩ := a
  obtain ⟨U,v,q⟩ := b
  refine ⟨X+U,(rank_sum _ _).trans (Nat.add_le_add u v),fun i j => ?_⟩
  rw [Matrix.add_apply,Matrix.add_apply,add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add (p _ _) (q _ _))

theorem small.neg (a : small M k B) : small (-M) k B := by
  obtain ⟨X,u,p⟩ := a
  refine ⟨-X,?_,fun i j => ?_⟩
  · simpa using (scale_le (-1:ℂ) X).trans u
  rw [Matrix.neg_apply,Matrix.neg_apply,neg_sub_neg,norm_sub_rev]
  exact p i j

theorem small.sub (a : small M k B) (b : small N m Y) :
    small (M-N) (k+m) (B+Y) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

theorem small.mul_left (a : small M k B) (b : limitOn N Y) (p : 0 ≤ Y) :
    small (N*M) k (n*(Y*B)) := by
  obtain ⟨X,u,e⟩ := a
  refine ⟨N*X,(rank_mul_le_right _ _).trans u,?_⟩
  change limitOn (N*M-N*X) _
  rw [← mul_sub]
  exact b.mul e p

theorem small.mul_right (a : small M k B) (b : limitOn N Y) (p : 0 ≤ Y) :
    small (M*N) k (n*(Y*B)) := by
  obtain ⟨X,u,e⟩ := a
  refine ⟨X*N,(rank_mul_le_left _ _).trans u,fun i j => ?_⟩
  rw [← Matrix.sub_apply,← sub_mul,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y*B) ?_).trans ?_)
  case refine_2 => rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  intro l _
  rw [norm_mul,mul_comm]
  exact mul_le_mul (b l j) (e i l) (norm_nonneg _) p

theorem products (a : small (M-U) k B) (b : small (N-V) k B)
    (v : limitOn U Y) (w : limitOn N Y) (p : 0 ≤ Y) :
    small (M*N-U*V) (k+k) (2*(n*(Y*B))) := by
  rw [show M*N-U*V = (M-U)*N+U*(N-V) by rw [sub_mul,mul_sub,sub_add_sub_cancel],two_mul]
  exact (a.mul_right w p).add (b.mul_left v p)

end Clock

end Kummer
end FeedbackProof
end
