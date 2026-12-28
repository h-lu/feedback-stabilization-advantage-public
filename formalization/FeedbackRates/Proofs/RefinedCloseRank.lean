module

public import FeedbackRates.Proofs.RefinedNeighborhood

/-!
# Rational rank certificates exclude an entire neighborhood

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

namespace Refined
open Real (sqrt)
variable {C : ℕ}

open Matrix
variable {κ : Type} {θ : κ → Fin 4 → ℝ} {l : κ → Cell}

variable {A : Matrix κ ι ℚ}

theorem evaluates.kills_close (q : evaluates A w θ l) (h : 8 ≤ C) (s : T = ratio C*n) (p : 0 < T)
    (b : ∀ i, box T (w i)) (m : Fintype.card ι ≤ T^4)
    (v : shortArray w T C n a) (f : ∀ y, cost C (θ y))
    (u : ∀ y, θ y 0 ≠ 0) (d : ∀ y, |defect (θ y)| ≤ radius C)
    (x : ∀ y, width (l y) ≤ 4*(C*n)) :
    ∑ i, (a i:ℚ) • A.col i = 0 := by
  funext y
  rw [Finset.sum_apply,Pi.zero_apply,← Rat.cast_eq_zero (α:=ℝ),Rat.cast_sum]
  refine Eq.trans ?_ (read_near h s p b m v (f y) (u y) (d y) (x y))
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Rat.cast_mul,Rat.cast_intCast,q y i]
  simp only [binomial,Fin.prod_univ_four,Rat.cast_mul,Rat.cast_natCast,multi,factor,mul_assoc]

theorem upper_close (h : 8 ≤ C) (z : 0 < n) (s : T = ratio C*n)
    (b : ∀ i, box T (w i)) (m : Fintype.card ι ≤ T^4)
    (q : evaluates A w θ l) (f : ∀ y, cost C (θ y))
    (u : ∀ y, θ y 0 ≠ 0) (d : ∀ y, |defect (θ y)| ≤ radius C)
    (x : ∀ y, width (l y) ≤ 4*(C*n)) :
    4*A.rank ≤ 3*T^4 := by
  classical
  obtain ⟨σ,g,inj,e,i⟩ := exists_linearIndependent' ℚ A.col
  let : Fintype σ := Fintype.ofInjective g inj
  rw [Matrix.rank_eq_finrank_span_cols,← e,finrank_span_eq_card i]
  by_contra! r
  have k := (Fintype.card_le_of_injective g inj).trans m
  obtain ⟨a,v⟩ := many h z s (fun j => b (g j)) r k
  let M : Matrix κ σ ℚ := Matrix.of fun y j => A y (g j)
  have w' : evaluates M (w ∘ g) θ l := fun y j => q y (g j)
  have p : 0 < T := by rw [s]; exact Nat.mul_pos (ratio_pos (by omega)) z
  have a' := Fintype.linearIndependent_iff.mp i (fun i => (a i:ℚ))
    (w'.kills_close h s p (fun j => b (g j)) k v f u d x)
  exact v.1 (funext fun j => Int.cast_eq_zero.mp (a' j))


end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
