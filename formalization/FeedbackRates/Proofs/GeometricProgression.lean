module

public import FeedbackRates.Proofs.RankTest
public import Mathlib.RingTheory.Localization.Module

/-!
# Reduction of the dependent case to a geometric progression of three logarithms

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

theorem rationalExp.add (p : rationalExp x) (q : rationalExp y) : rationalExp (x+y) := by
  obtain ⟨a,t⟩ := p
  obtain ⟨b,u⟩ := q
  exact ⟨a*b,by rw [Real.exp_add,t,u,Rat.cast_mul]⟩

theorem rationalExp.neg (p : rationalExp x) : rationalExp (-x) := by
  simpa using integral_power p (-1)

theorem combination (p : rationalExp x) (q : rationalExp y) (c d : ℤ) :
    rationalExp ((c:ℝ)*x + d*y) :=
  (integral_power p c).add (integral_power q d)

theorem nontrivial (e : y ≠ 0) (i : Irrational (x/y))
    {c d : ℤ} (k : (c:ℝ)*x + d*y = 0) : c = 0 ∧ d = 0 := by
  have u := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr (logs_indep e i)
  have v := Fintype.linearIndependent_iff.mp u ![c,d] (by simpa [Fin.sum_univ_two,zsmul_eq_mul])
  exact ⟨v 0,v 1⟩

def progression (t : ℝ) := ∃ z : ℝ, 0 < z ∧ rationalExp z ∧ rationalExp (t*z) ∧
    rationalExp (t*(t*z))

theorem symmetric_case (e : y ≠ 0) (i : Irrational (x/y))
    (a : rationalExp x) (b : rationalExp y) (c : rationalExp (α*x)) (d : rationalExp (α*y))
    (k : ¬ LinearIndependent ℚ ![x,y,α*x,α*y]) : progression α := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ] at k
  obtain ⟨g,u,j,v⟩ := Fintype.not_linearIndependent_iff.mp k
  simp [Fin.sum_univ_four,zsmul_eq_mul] at u
  let z := (g 2:ℝ)*x + g 3*y
  have m : α*z = -((g 0:ℝ)*x + g 1*y) := by unfold z; linarith
  have n : z ≠ 0 := by
    intro r
    obtain ⟨p,q⟩ := nontrivial e i (c := g 2) (d := g 3) r
    rw [r,mul_zero,eq_comm,neg_eq_zero] at m
    obtain ⟨h,l⟩ := nontrivial e i m
    apply v
    fin_cases j <;> assumption
  have p := combination a b (g 2) (g 3)
  have q : rationalExp (α*z) := m.symm ▸ (combination a b _ _).neg
  have r : rationalExp (α*(α*z)) := by
    rw [m,show α * -((g 0:ℝ)*x + g 1*y) =
        -((g 0:ℝ)*(α*x) + g 1*(α*y)) by ring]
    exact (combination c d _ _).neg
  rcases n.lt_or_gt with l|l
  · exact ⟨-z,neg_pos.mpr l,p.neg,by rw [mul_neg]; exact q.neg,
      by rw [mul_neg,mul_neg]; exact r.neg⟩
  exact ⟨z,l,p,q,r⟩

theorem chain_independent (i : Transcendental ℚ α) (e : x ≠ 0) :
    LinearIndependent ℚ ![x,α*x,α*(α*x)] := by
  apply Fintype.linearIndependent_iff.mpr
  intro g u j
  simp [Fin.sum_univ_succ,Rat.smul_def] at u
  have d : g 2 = 0 := by
    apply quadratic (t := g 1) (r := g 0) i
    apply mul_right_cancel₀ e
    linarith
  have p : Irrational (α*x/x) := by rw [mul_div_cancel_right₀ _ e]; exact i.irrational
  have v := Fintype.linearIndependent_iff.mp (logs_indep e p) ![g 1,g 0] (by
    rw [d,Rat.cast_zero] at u
    simp [Fin.sum_univ_two,Rat.smul_def]
    linarith)
  fin_cases j
  · exact v 1
  · exact v 0
  exact d

end LogMatrix
end FeedbackProof
end
