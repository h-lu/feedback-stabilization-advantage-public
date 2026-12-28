module

public import FeedbackRates.Proofs.SheetsFamily

/-!
# A rational obstruction from both shapes in the logarithmic rigidity problem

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

open LogMatrix.Patch.Contact
open Contact.Divided
open Contact.Divided.Refined (ratio ratio_pos digits_positive digits_one)
variable [Fintype ρ] {f : ρ → ℝ} {q : ρ → ℚ} {r : ρ → A}
variable {E : Fin 4 → ρ → ℕ} {v : ι → ρ → ℕ}
variable {l : Cell} {R : Cell → ℚ} {F : κ → Cell → ℚ}
variable [DecidableEq ρ] {Q : Shape ρ}

omit [DecidableEq ρ] in
theorem free (u : ∀ i, exp (f i) = q i) (h : LinearIndependent ℚ f) :
    Function.Injective (productAt q) := by
  have l (w : ρ → ℕ) : exp (∑ i, w i * f i) = (↑(productAt q w:ℚ):ℝ) := by
    simp only [Real.exp_sum,Real.exp_nat_mul,u,productAt,Rat.cast_prod,Rat.cast_pow]
  intro x y e
  have a : ∑ i, ((x i:ℚ) - y i) • f i = 0 := by
    simp only [Rat.smul_def,Rat.cast_sub,Rat.cast_natCast,sub_mul,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Real.exp_injective (by rw [l,l,e]))
  exact funext fun i => Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp h _ a i))

def survives (Q : Shape ρ) : Prop :=
  ∃ q : ρ → ℚ, (∀ i, 1 < q i) ∧ Function.Injective (productAt q) ∧
    ∃ D : ℕ, 0 < D ∧ passes Q q D

theorem failure (e : ¬Q.FixedValue) : survives Q := by
  unfold Shape.FixedValue at e
  push Not at e
  obtain ⟨f,w,p,h,v⟩ := e
  choose q u using w
  refine ⟨q,?_,free u h,checks u p h ((Q.line_zero _).mp v)⟩
  intro i
  have k := Real.one_lt_exp_iff.mpr (p i)
  rw [u] at k
  exact_mod_cast k

theorem obstruction (e : ¬LogTest.Rigidity) : survives chain ∨ survives grid := by
  rw [rigidity_shapes,not_and_or] at e
  exact e.imp failure failure

theorem sufficient (h : ¬survives chain) (g : ¬survives grid) : LogTest.Rigidity :=
  of_not_not fun e => (obstruction e).elim h g

end Sheets
end Kummer
end FeedbackProof
end
