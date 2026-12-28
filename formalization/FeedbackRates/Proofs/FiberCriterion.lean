module

public import FeedbackRates.Proofs.FiberPolynomial

/-!
# A necessary rank test for both the chain and the grid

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

open Hilbert
variable {t : ι → ℝ} {R : ℕ → ι → A} {z u : ℂ}

variable {W : ℕ → ℝ} {s : ι → ℤ}

variable [Fintype ι] [DecidableEq ι] {q : Shape ι}

theorem polynomial_lower (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    {P : Expr ι} {p : MvPolynomial ι ℂ} (r : represents P p) (v : p ≠ 0)
    (y : 0 < δ) (e : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, D.Coprime n →
        ∃ g : G, Most δ (fun h : ι → Fin n => largeRank K ε (evaluate n g t h 0 P)) := by
  obtain ⟨s,b⟩ := branch_witness t v
  exact generic_lower (s:=s) a k r.1 y e b (fun n _ g => r.2 n g t s)

omit [Fintype ι] in
theorem nonzero_quad (k : LinearIndependent ℚ t) (q : Shape ι) :
    ∃ s : ι → ℤ, q.quad (branch t s) ≠ 0 := by
  by_contra! e
  let s : ι → ℤ := fun i => if i = q.a then 1 else 0
  have y := sub_eq_zero.mpr ((e s).trans (e 0).symm)
  have w : theta*(t q.b:ℂ) ≠ 0 := mul_ne_zero theta_ne (Complex.ofReal_ne_zero.mpr (k.ne_zero _))
  apply w
  simp only [Shape.quad,branch,Hilbert.line,s,ite_true,Pi.zero_apply,
    q.ab.symm,q.ac.symm,q.ad.symm,ite_false,Int.cast_zero,Int.cast_one] at y
  linear_combination y

def strongAt (K δ ε : ℝ) (q : Shape ι) (t : ι → ℝ) (n : ℕ) :=
  Most δ (fun h : ι → Fin n => largeRank K ε (quadMatrix q n t h))

theorem quadratic_lower (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    (q : Shape ι) (y : 0 < δ) (e : 0 < ε) :
    ∃ D : ℕ, 0 < D ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, D.Coprime n → strongAt K δ ε q t n := by
  obtain ⟨s,b⟩ := nonzero_quad k q
  obtain ⟨D,p,K,v,f⟩ := generic_lower (s:=s) a k (quad_ready q) y e b
    (fun n _ g => quad_zero q n g t s)
  refine ⟨D,p,K,v,?_⟩
  filter_upwards [f] with n h
  intro c
  obtain ⟨g,u⟩ := h c
  exact u.mono fun i h => by rwa [quad_at] at h

def fullTests (q : Shape ι) (t : ι → ℝ) :=
  ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ D : ℕ, 0 < D ∧ ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, D.Coprime n → strongAt K δ ε q t n

def candidate (q : Shape ι) :=
  ∃ t : ι → ℝ, (∀ i, rationalExp (t i)) ∧ (∀ i, 0 < t i) ∧ LinearIndependent ℚ t ∧
    q.quad t = 0 ∧ fullTests q t

theorem survives (q : Shape ι) : ¬q.FixedValue ↔ candidate q := by
  constructor
  · unfold Shape.FixedValue
    push Not
    rintro ⟨t,a,p,k,e⟩
    exact ⟨t,a,p,k,(q.line_zero t).mp e,fun _ _ y z => quadratic_lower a k q y z⟩
  rintro ⟨t,a,p,k,e,_⟩ h
  exact h t a p k ((q.line_zero _).mpr e)

theorem criterion : ¬LogTest.Rigidity ↔ candidate chain ∨ candidate grid := by
  rw [rigidity_shapes,← survives,← survives]
  tauto

end Transfer
end Kummer
end FeedbackProof
end
