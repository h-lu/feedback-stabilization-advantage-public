module

public import FeedbackRates.Proofs.SieveSize

/-!
# Bounds for a finite collection of shifted polynomials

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

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}

def allowanceE (Y : ℝ) (n : ℕ) := exp (Y*n)

theorem grows (h : 0 < Y) : Tendsto (allowanceE Y) atTop atTop :=
  Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop h)

theorem more (h : 0 < Y) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a ≤ allowanceE Y n :=
  (grows h).eventually (eventually_ge_atTop _)

theorem beats_power (h : 0 < Y) (a : ℝ) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, a*n^m ≤ allowanceE Y n := by
  filter_upwards [(decay h a m).eventually_lt_const zero_lt_one] with n e
  rw [Real.exp_neg,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at e
  exact e.le

def totalDegree (P : ℤ[X]) := max P.natDegree (lift P).natDegree

theorem eventually_ready (h : 0 < Y) (b : ℕ) (t : ι → ℝ) {f : ℤ[X]} (v : totalDegree f ≤ L) :
    ∀ᶠ n : ℕ in atTop, ready b t (allowanceE Y n) L f := by
  classical
  obtain ⟨x,_,m⟩ := fixed_bound (lift f) b
  have e : ∀ᶠ n : ℕ in atTop, ∀ (l : ι → Fin b) e i,
      ‖(lift f).eval (lifted t (place l e) i)‖ ≤ allowanceE Y n ∧
      ∀ w : ℂ, ‖w‖ ≤ b →
       ‖(divided (lift f) (lifted t (place l e) i)).eval w‖ ≤ allowanceE Y n := by
    apply eventually_all.mpr
    intro l
    apply eventually_all.mpr
    intro e
    apply eventually_all.mpr
    intro i
    obtain ⟨c,_,a⟩ := fixed_bound (divided (lift f) (lifted t (place l e) i)) b
    filter_upwards [more h ‖(lift f).eval (lifted t (place l e) i)‖,more h c]
      with n y z
    exact ⟨y,fun w p => (a w p).trans z⟩
  filter_upwards [more h x,e] with n w y
  exact ⟨(max_le_iff.mp v).1,(max_le_iff.mp v).2,fun r p => (m r p).trans w,y⟩

theorem finite_pack (h : 0 < Y) (b : ℕ) (t : ι → ℝ) (P : τ → Piece) :
    ∃ L, ∀ᶠ n : ℕ in atTop, ∀ i, Pack (ready b t (allowanceE Y n) L) (P i) := by
  obtain ⟨L,w⟩ := Finite.exists_le fun i : τ => max
    (max (totalDegree (P i).left) (totalDegree (P i).right))
    (max (totalDegree (P i).low) (totalDegree (P i).high))
  refine ⟨L,eventually_all.mpr fun i => ?_⟩
  have v := w i
  simp only [max_le_iff] at v
  exact (eventually_ready h b t v.1.1).and ((eventually_ready h b t v.1.2).and
    ((eventually_ready h b t v.2.1).and (eventually_ready h b t v.2.2)))

theorem eventually_clear (o : outcome q P t J) (h : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, clearAt q P t J n (exp (-(σ*n))) := by
  classical
  unfold clearAt
  refine eventually_all.mpr fun l => eventually_all.mpr fun p => eventually_all.mpr fun e => ?_
  have w := norm_pos_iff.mpr (mt (o l e).mp p)
  filter_upwards [(decay h 2 1).eventually_lt_const w] with n y
  exact lt_of_eq_of_lt (by ring) y

end Sieve
end Clock

end Kummer
end FeedbackProof
end
