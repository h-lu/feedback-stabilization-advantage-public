module

public import FeedbackRates.Proofs.ClockHeight
public import FeedbackRates.Proofs.CharacterTransfer

/-!
# Uniform avoidance of short lists of exceptional matrices at one embedding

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

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

theorem as_approximation {M : Matrix (Fin n) (Fin n) ℂ}
    (v : bounded M B) (s : 0 ≤ B) (p : 0 ≤ K) (a : small M k (exp (-K))) :
    approximates M (B+1) K k := by
  obtain ⟨X,l,w⟩ := a
  refine ⟨X,M-X,(add_sub_cancel _ _).symm,l,fun i j => ?_,fun i j => ?_⟩
  · have t := (norm_sub_le (M i j) (M i j-X i j)).trans (add_le_add (v i j) (w i j))
    rw [sub_sub_cancel] at t
    rw [Real.exp_add]
    exact t.trans ((add_le_add le_rfl (Real.exp_le_exp.mpr (by linarith : -K ≤ B))).trans
      (by nlinarith [Real.exp_pos B,Real.add_one_le_exp 1]))
  exact (w i j).trans (Real.exp_le_exp.mpr (by linarith))

theorem overhead (p : 2 ≤ n) {R : ℕ} (r : R ≤ n) :
    (16*log n+1) + (16*log n+1) + log (2*((R:ℝ)+1)) ≤ 40*(1+log n) := by
  have t : (2:ℝ) ≤ n := by exact_mod_cast p
  have u : 0 ≤ log n := Real.log_nonneg (by linarith)
  have v : (R:ℝ) ≤ n := by exact_mod_cast r
  have w := Real.log_le_log (by positivity : 0 < 2*((R:ℝ)+1))
    (by linarith : 2*((R:ℝ)+1) ≤ 4*n)
  rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity)] at w
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]

variable {τ : Type} [Fintype τ]

theorem avoid [H.FiniteIndex] (s : G ⧸ H) (p : 2 ≤ n)
    (b : 0 ≤ K) {P : τ → Matrix (Fin n) (Fin n) A}
    (a : ∀ i, controlled (P i) (16*log n))
    (cost : H.index*(Fintype.card τ*(40*(1+log n))) < K/2) :
    ∃ g : G, (g : G ⧸ H) = s ∧ ∀ i, ∀ k,
      small (conjugate (P i) g) k (exp (-K)) → (P i).rank ≤ 2*k := by
  have e : 0 ≤ log n := Real.log_nonneg (by exact_mod_cast show 1 ≤ n by omega)
  obtain ⟨g,x,h⟩ := chosen s (Z:=P) (Y:=40*(1+log n)) (δ:=1/2)
    (fun i => (a i).mono (le_add_of_nonneg_right zero_le_one))
    b (by positivity) (fun i => overhead p (by simpa using (P i).rank_le_card_width))
    (by linarith)
  refine ⟨g,x,fun i k l => ?_⟩
  have t := h i k (as_approximation ((a i).2 g) (by positivity) b l)
  exact_mod_cast (show ((P i).rank:ℝ) ≤ 2*k by linarith)

end Clock

end Kummer
end FeedbackProof
end
