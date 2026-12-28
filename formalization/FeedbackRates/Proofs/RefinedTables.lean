module

public import FeedbackRates.Proofs.RefinedPrices

/-!
# Uniform interpolation over every coincident table below a height bound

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
open LogTest
variable {q : Query}

def rowTable (q : κ → Query) (l : κ → Cell) (T : ℕ) : Matrix κ (Grid T) ℚ :=
  Matrix.of fun j i => binomial (cells T i) (l j) * power (q j) (cells T i)

variable {r : κ → Query}

theorem reading (h : ∀ j, queryData (r j)) (l : κ → Cell) (T : ℕ) :
    evaluates (rowTable r l T) (cells T) (table ∘ r) l := by
  intro j i
  simp only [rowTable,Matrix.of_apply,Rat.cast_mul,Function.comp_apply,table.eval (h j)]

theorem family (v : 8 ≤ C) (p : 0 < n) (h : ∀ j, queryData (r j))
    (b : ∀ j, amount (r j) ≤ C) (d : ∀ j, coincident (r j))
    (x : ∀ j, width (l j) ≤ 4*(C*n)) :
    4*(rowTable r l (ratio C*n)).rank ≤ 3*(ratio C*n)^4 :=
  upper v p rfl (covers _) (count _).le (reading h _ _)
    (fun j => weaken (charge (h j)) (Nat.cast_le.mpr (b j)))
    (fun j => (Real.log_pos (base_lower (h j) 0)).ne') (fun j => shape (h j) (d j)) x

theorem data (v : 8 ≤ C) (p : 0 < n) :
    ∃ a : Grid (ratio C*n) → ℤ, shortArray (cells _) (ratio C*n) C n a := by
  have z := Nat.mul_pos (ratio_pos (by omega : 0 < C)) p
  exact many v p rfl (covers _) (by
    rw [count]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)) (count _).le

theorem all_at (v : 8 ≤ C) (p : 0 < n) {a : Grid (ratio C*n) → ℤ}
    (y : shortArray (cells _) (ratio C*n) C n a) (h : queryData q) (b : amount q ≤ C) :
    (coincident q → agrees q a (C*n)) ∧ ¬ agrees q a (ratio C*n) := by
  refine ⟨fun d l x => ?_,rejected h y.1⟩
  rw [← Rat.cast_eq_zero (α:=ℝ),compute h]
  exact read v (Nat.mul_pos (ratio_pos (by omega)) p) (covers _) (count _).le y
    (weaken (charge h) (Nat.cast_le.mpr b)) (Real.log_pos (base_lower h 0)).ne'
    (shape h d) x

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
