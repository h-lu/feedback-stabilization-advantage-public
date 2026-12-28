module

public import FeedbackRates.Proofs.ClusterCoordinates

/-!
# A necessary rank test involving only finitely many integer substitutions per mask

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Matrix Level
open Kummer.Estimate (approximates expense)
variable {ι κ : Type} [Fintype ι] [Fintype κ]
variable {r : ℝ} {l : Level} {T : Matrix ι κ ℤ[X]}

open Kummer.Estimate (trunc scale_le trunc_bound trunc_tail)
open Kummer.Clock (rank_sum)
variable {u : ι → ℝ} {v : κ → ℝ} {W : Matrix ι κ ℂ} {R σ Y : ℝ} {j : ℕ}

open Patch LogTest
variable {q : Query} {t : Fin 4 → ℝ} {a : ι → Cell} {b : κ → Cell}
variable {F : Matrix ι κ ℤ[X]} {L : ℕ} {U : ℝ}

def testAt (q : Query) (m D j : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (a : I → Cell) (b : J → Cell)
    (F : Matrix I J ℤ[X]) (Z : I → J → ℤ) (L n t : ℕ) (H U R M σ : ℝ),
    short F D H → 0 < L → clears a b q L Z →
    (L:ℝ) ≤ exp U → (∀ i j, |(Z i j:ℝ)| ≤ exp U) →
    0 ≤ σ → |direction q| ≤ M →
    (∀ i, |coordinate (table q) (a i)| ≤ R) → (∀ j, |coordinate (table q) (b j)| ≤ R) →
    exp σ * R + accuracy m D j ≤ σ*n → 0 ≤ R → 0 ≤ fee D H U R M →
    score (fee D H U R M) (output F a b q t).rank ≤ D+(j:ℝ) →
    ∃ k : ℕ, k ≤ 2*(Fintype.card J*(D+1)) ∧
      (1-(m:ℝ)⁻¹)*(output F a b q t).rank ≤ (n:ℝ)*cost F a b k

theorem forced (h : queryData q) (e : exceptionAt q) (i : 0 < m) (d : 0 < D) :
    ∃ᶠ j in atTop, testAt q m D j := by
  apply (uniform (exceptional_cone h e).2.2 i d).mono
  intro j g I J _ _ a b F Z L n t H U R M σ f l y u v s x A B p r c t'
  obtain ⟨k,w,q'⟩ := cost_sample f a b (direction q)
  refine ⟨k,w,?_⟩
  exact (rule g h e f l y u v s x A B p r c t t').trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr q') (Nat.cast_nonneg _))

def separation : Prop :=
  ∀ q : Query, queryData q → ¬ test q →
    ∃ m D : ℕ, 0 < m ∧ 0 < D ∧ ∀ᶠ j in atTop, ¬ testAt q m D j

theorem sufficient (u : separation) : Rigidity := by
  rw [rigidity_iff]
  intro q h e
  obtain ⟨m,D,i,d,g⟩ := u q h e.2
  obtain ⟨j,v,w⟩ := ((forced h e i d).and_eventually g).exists
  exact w v

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
