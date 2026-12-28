module

public import FeedbackRates.Proofs.GlobalJetRecurrence

/-!
# Charging each embedding its chosen rank loss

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

structure Plan (ι : Type) where
  x : ι → ℂ
  T : ℕ
  R : ℝ
  sigma : ℝ
  gap : ℝ

def Plan.value (a : Plan ι) (B : ℝ) :=
  a.gap * saving a.T B a.R a.sigma

def Plan.cost (a : Plan ι) (J : ℕ) (B : ℝ) :=
  a.gap * fixedCost (Fintype.card ι) J B a.R a.sigma

def Plan.valid (a : Plan ι) (B : ℝ) (p : ι → ℂ) (W : Matrix κ ι ℂ) (o : κ → ℕ) (K : ℕ) :=
  0 < a.T ∧ 0 ≤ a.sigma ∧ powers a.x = p ∧ (∀ i, (a.x i).re ≤ B) ∧ (∀ i, ‖a.x i‖ ≤ a.R) ∧
    deficit a.x W o a.T K a.gap

def fits (a : τ → Plan ι) (B : ℝ) (g : G) (s : τ → G)
    (P : ι → Kummer.A) (V : Matrix κ ι Kummer.A) (o : κ → ℕ) (K : ℕ) :=
  ∀ i, (a i).valid B (included (g*s i) ∘ P) (conjugate V (g*s i)) o K

def control (M J K : ℕ) (B Y S : ℝ) (g : G) (s : τ → G)
    (P : ι → Kummer.A) (V : Matrix κ ι Kummer.A) (o : κ → ℕ) :=
  ∀ a, fits a B g s P V o K →
    (∀ i u j, ‖conjugate V (g*s i) u j‖ ≤ exp Y) →
    (∑ i, (a i).value B)*M ≤
      Fintype.card τ*(Fintype.card ι:ℝ)*K*price M (Fintype.card ι) (M*K) J B S Y +
      ∑ i, (a i).cost J B

theorem Plan.point {a : Plan ι} (j : 0 < J) (m : J ≤ M) (c : A*J = M*K)
    (u : (D:ℝ) ≤ exp B) (z : 0 ≤ B) (l : 0 ≤ S) (h : ∀ a, o a ≤ J)
    (v : ∀ i j, ‖conjugate V g i j‖ ≤ exp Y)
    (w : a.valid B (included g ∘ P) (conjugate V g) o K)
    (r : Fin (Fintype.card ι * (M*K)) → sample ι κ o M)
    (b : Fin (Fintype.card ι * (M*K)) → ι × Fin (M*K)) :
    ‖(((clearing M (Fintype.card ι) A D J:ℂ) • grid (Casoratian.balanced J)
          (included g ∘ P) (conjugate V g) o M (M*K)).submatrix r b).det‖ ≤
      exp (M * ((Fintype.card ι:ℝ)*K * price M (Fintype.card ι) (M*K) J B S Y -
        a.value B*M + a.cost J B)) := by
  obtain ⟨e,q,x,y,r',d⟩ := w
  have m' := m.trans (Nat.le_mul_of_pos_right M e)
  rw [← x]
  refine (local_bound j m' c u z l q y r' v h d r b).trans_eq ?_
  unfold Plan.value Plan.cost
  congr 1
  ring

end LogMatrix.GlobalJet
end FeedbackProof
end
