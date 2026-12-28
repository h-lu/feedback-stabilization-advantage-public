module

public import FeedbackRates.Proofs.ClusterIntegral

/-!
# A displacement inequality for the rational powers of an exceptional input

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

variable {Z : ι → κ → ℤ}

def fee (D : ℕ) (H U R M : ℝ) := 1+R+U+(H+D*(3+M))

theorem rule (g : comparison (direction q) m D j) (h : queryData q) (e : exceptionAt q)
    (f : short F D H) (l : 0 < L) (v : clears a b q L Z)
    (u : (L:ℝ) ≤ exp U) (y : ∀ i j, |(Z i j:ℝ)| ≤ exp U)
    (s : 0 ≤ σ) (x : |direction q| ≤ M)
    (A : ∀ i, |coordinate (table q) (a i)| ≤ R)
    (G : ∀ j, |coordinate (table q) (b j)| ≤ R)
    (w : exp σ *R + accuracy m D j ≤ σ*n)
    (r : 0 ≤ R) (bb : 0 ≤ fee D H U R M)
    (z : ℂ) (t : score (fee D H U R M) (output F a b q z).rank ≤ D+(j:ℝ)) :
    (1-(m:ℝ)⁻¹)*(output F a b q z).rank ≤ (n:ℝ) * cost F a b (direction q) := by
  have lk : (L:ℂ) ≠ 0 := by exact_mod_cast l.ne'
  have eq : (value (cleared F Z) z).rank = (output F a b q z).rank := by
    rw [v.at_point,Kummer.Estimate.scale_eq lk]
  rw [← eq] at t ⊢
  have j' := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α:=ℝ) D)
  have base : 1+R+(U+charge (direction q) H D) ≤ fee D H U R M := by
    unfold fee charge
    linarith
  have m' := g.taylor_test (n:=n) (f.clear y) (v.exponential h F _) s A G
    (f.scale u (direction q)) base (by linarith) (by unfold charge fee; linarith) bb z t
  apply m'.trans
  obtain ⟨p,t',_⟩ := exceptional_cone h e
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  have z' : act ((L:ℂ) • value F (direction q))
       (coordinate (table q) ∘ a) (coordinate (table q) ∘ b) =
       (L:ℂ) • act (value F (direction q))
       (coordinate (table q) ∘ a) (coordinate (table q) ∘ b) := by
    ext i j
    simp only [act,of_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [z',Kummer.Estimate.scale_eq lk]
  exact cone_rank F p t' a b

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
