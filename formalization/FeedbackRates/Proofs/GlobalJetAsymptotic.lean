module

public import FeedbackRates.Proofs.GlobalJetFamily

/-!
# The weighted moment-rank inequality without a coefficient-height term

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

open Kummer (G)
open Kummer.Estimate (included conjugate)
variable {V : Matrix κ ι Kummer.A} {o : κ → ℕ}
variable {D A : ℕ} {P : ι → Kummer.A} {T E : ℕ} {S δ : ℝ}
variable [Fintype κ] [Fintype τ] {s : τ → G} {g : G}

theorem asymptotic (j : 0 < J) (k : 0 < K)
    (y : 0 < D) (u : (D:ℝ) ≤ exp B) (z : 0 ≤ B) (h : ∀ a, o a ≤ J)
    (p : ∀ i, IsIntegral ℤ (D*P i)) (v : ∀ a i, IsIntegral ℤ (V a i))
    (i : Function.Injective P) (n : ∀ u, P u ≠ 0) (w : ample (conjugate V 1) o K)
    (s : τ → G) :
    ∃ g, ∀ a, fits a B g s P V o K → ∀ S, 0 ≤ S →
      (∑ i, (a i).value B) ≤ Fintype.card τ * (Fintype.card ι:ℝ) * K * Casoratian.slope K J B S := by
  obtain ⟨f,m⟩ := recurrent j k y u z h p v i n w s
  let Y := ∑ i, ∑ u, ∑ j, ‖conjugate V (f*s i) u j‖
  have b (i u j) : ‖conjugate V (f*s i) u j‖ ≤ exp Y := by
    let H (i u j) := ‖conjugate V (f*s i) u j‖
    have l : H i u j ≤ Y :=
      (Finset.single_le_sum (f:=H i u) (by intros; unfold H; positivity)
          (Finset.mem_univ j)).trans <|
        (Finset.single_le_sum (f:=fun u => ∑ j, H i u j)
          (by intros; unfold H; positivity) (Finset.mem_univ u)).trans <|
        Finset.single_le_sum (f:=fun i => ∑ u, ∑ j, H i u j)
          (by intros; unfold H; positivity) (Finset.mem_univ i)
    exact l.trans (by linarith only [Real.add_one_le_exp Y])
  refine ⟨f,?_⟩
  intro a t S q
  let N := Fintype.card ι
  let C := Fintype.card τ * (N:ℝ) * K
  apply leading_often (w:=C*2) (x:=C*
    (Y+2*N*B+J*(exp (-S)*N+J)+J+1+2*(N*J*K+1:ℝ)) + ∑ i, (a i).cost J B) j
  refine (m.and_eventually (eventually_gt_atTop 0)).mono fun l r => ?_
  have v1 := r.1 S Y q a t b
  have v2 := mul_le_mul_of_nonneg_left (Casoratian.upper r.2 N J K B S Y)
    (show 0 ≤ C by unfold C; positivity)
  push_cast at v1
  dsimp only [C,N] at v2 ⊢
  linarith only [v1,v2]

end LogMatrix.GlobalJet
end FeedbackProof
end
