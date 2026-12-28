module

public import FeedbackRates.Proofs.WeightedCorrections

/-!
# A weighted log volume inequality for spectral tails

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

namespace Window
variable {X : Type}

open Matrix Estimate
variable [Fintype X] [DecidableEq X] {C B Y : ℝ}

variable {U V : Matrix X X ℂ} {u v : X → ℂ} {w : X ⊕ X → ℝ} {K : ℝ}
  {F : Coordinates X} {a b : X → A}

theorem balanced.dual (h : balanced V Y) (e : U*V = 1) : balanced U (-Y) := by
  have t : (exp (2*Y):ℂ) • (U*Uᴴ) = (1 : Matrix X X ℂ) := by
    rw [← Matrix.smul_mul,← Matrix.mul_one U,Matrix.mul_one,
      show (exp (2*Y):ℂ) • U = U * (V*Vᴴ) by rw [h,Matrix.mul_smul,Matrix.mul_one],
      ← Matrix.mul_assoc,e,Matrix.one_mul,← Matrix.conjTranspose_mul,e,Matrix.conjTranspose_one]
  unfold balanced
  rw [← t,mul_neg,Real.exp_neg,Complex.ofReal_inv,inv_smul_smul₀]
  exact_mod_cast (Real.exp_pos _).ne'

theorem weight_bound (l : balanced U (-Y)) (r : balanced V Y)
    (k : ∀ i, |w i| ≤ K) {f : X → ℝ} (p : ∀ i, 0 ≤ f i)
    (h : ∀ i, ‖u i - v i‖ ≤ exp (f i - 2*K)) :
    logVolume (model (U*diagonal u*V) w) - logVolume (model (U*diagonal v*V) w) ≤
      9 * Fintype.card X + ∑ i, f i := by
  have t : U*diagonal u*V = U*diagonal v*V + U*diagonal (fun i => u i - v i)*V := by
    rw [← Matrix.diagonal_sub,Matrix.mul_sub,Matrix.sub_mul,add_sub_cancel]
  have e := add_log_bound (positive _ _) (positive _ _) (correction (U*diagonal v*V)
    U V (fun i => u i - v i) w (Y-K)) (first_energy l k) p (last_energy r k h)
  rw [← t,Fintype.card_sum,Nat.cast_add] at e
  linarith

theorem spectral_tail (orth : orthogonal F) (g : G) (k : ∀ i, |w i| ≤ K)
    {f : X → ℝ} (p : ∀ i, 0 ≤ f i)
    (h : ∀ i, ‖included g (a i) - included g (b i)‖ ≤ exp (f i - 2*K)) :
    |observation (present (F.operator a)) w g - observation (present (F.operator b)) w g| ≤
      9 * Fintype.card X + ∑ i, f i := by
  obtain ⟨y,r⟩ := orth g
  have e : conjugate F.cols g * conjugate F.rows g = 1 := by
    rw [conjugate,conjugate,← Matrix.map_mul,F.dual',Matrix.map_one _ (map_zero _) (map_one _)]
  have l := r.dual e
  have t (a : X → A) : observation (present (F.operator a)) w g =
      logVolume (model (conjugate F.cols g * diagonal (fun i => included g (a i))
        * conjugate F.rows g) w) := by
    rw [observation,present_galois]
    simp only [model,conjugate,Coordinates.operator,Matrix.map_mul,
      Matrix.diagonal_map (map_zero (included g))]
  rw [t,t,abs_sub_le_iff]
  exact ⟨weight_bound l r k p h,weight_bound l r k p (fun i => by rw [norm_sub_rev]; exact h i)⟩

theorem tail_support (orth : orthogonal F) (g : G) (k : ∀ i, |w i| ≤ K)
    (k₀ : 0 ≤ K) {s : Finset X} (e : ∀ i ∉ s, a i = b i)
    {f : X → ℝ} (p : ∀ i, 0 ≤ f i)
    (h : ∀ i, ‖included g (a i)‖ ≤ exp (f i))
    (h' : ∀ i, ‖included g (b i)‖ ≤ exp (f i)) :
    |observation (present (F.operator a)) w g - observation (present (F.operator b)) w g| ≤
      9 * Fintype.card X + ∑ i ∈ s, (2*K + log 2 + f i) := by
  rw [← Finset.sum_ite_mem_eq s (fun i => 2*K + log 2 + f i)]
  apply spectral_tail orth g k
  · intro i
    split
    · have := p i
      have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
      positivity
    exact le_rfl
  intro i
  split
  · refine (norm_sub_le _ _).trans ((add_le_add (h i) (h' i)).trans_eq ?_)
    rw [show 2*K + log 2 + f i - 2*K = log 2 + f i by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0:ℝ) < 2),two_mul]
  next b =>
    rw [e i b,sub_self,norm_zero]; exact (Real.exp_pos _).le

end Window

end Kummer
end FeedbackProof
end
