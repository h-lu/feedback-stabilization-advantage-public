module

public import FeedbackRates.Proofs.GlobalJetExpansion

/-!
# A common algebraic integral sampling matrix over all embeddings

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

theorem one_entry (l : n < A*J) (e : k < J) (b : m ≤ M+N) {w x : Kummer.A}
    (p : IsIntegral ℤ (D*x)) (v : IsIntegral ℤ w) :
    ∃ z : Kummer.A, IsIntegral ℤ z ∧ ∀ g,
      included g z = (clearing M N A D J:ℂ) *
        ((included g x)^m * included g w * (taylor (m:ℂ) (Casoratian.balanced J n)).coeff k) := by
  obtain ⟨y,cy⟩ := RingHom.mem_range.mp <| Casoratian.extend e.le
    (balanced_clear l m k)
  rw [Int.coe_castRingHom] at cy
  refine ⟨(D:Kummer.A)^(M+N-m) * (D*x)^m * w * y,
    (((isIntegral_natCast D).pow _).mul (p.pow _ ) |>.mul v).mul (isIntegral_intCast _),?_⟩
  intro g
  simp only [map_mul,map_pow,map_natCast,map_intCast,cy,clearing,Nat.cast_mul,Nat.cast_pow,mul_pow]
  rw [show (D:ℂ)^(M+N) = (D:ℂ)^(M+N-m)*(D:ℂ)^m by rw [← pow_add,Nat.sub_add_cancel b]]
  ring

theorem realized (a : M*K ≤ A*J) (h : ∀ u, o u ≤ J)
    (p : ∀ i, IsIntegral ℤ (D*P i)) (v : ∀ u i, IsIntegral ℤ (V u i)) :
    ∃ Z : Matrix (sample ι κ o M) (ι × Fin (M*K)) Kummer.A,
      (∀ i j, IsIntegral ℤ (Z i j)) ∧ ∀ g, conjugate Z g =
        (clearing M (Fintype.card ι) A D J:ℂ) •
          grid (Casoratian.balanced J) (included g ∘ P) (conjugate V g) o M (M*K) := by
  have w (r : sample ι κ o M) (c : ι × Fin (M*K)) :
      ∃ z : Kummer.A, IsIntegral ℤ z ∧ ∀ g, included g z =
        (clearing M (Fintype.card ι) A D J:ℂ) *
          grid (Casoratian.balanced J) (included g ∘ P) (conjugate V g) o M (M*K) r c := by
    obtain ⟨m,u,k⟩ := r
    obtain ⟨i,l⟩ := c
    exact one_entry (l.isLt.trans_le a) (k.isLt.trans_le (h u)) m.isLt.le (p i) (v u i)
  choose Z z f using w
  refine ⟨.of Z,z,fun g => ?_⟩
  ext i j
  exact f i j g

end LogMatrix.GlobalJet
end FeedbackProof
end
