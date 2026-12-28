module

public import FeedbackRates.Proofs.OrbitDiskSampling

/-!
# The marked real ratio and the logarithms of rotated algebraic nodes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}


open LogMatrix.GlobalJet (trunc trunc_tail)
variable {μ : Type} [Fintype μ] {U V σ R : ℝ} {j b : ℕ}
variable {F : μ → Matrix ι κ A[X]} {c : μ → A} {t : μ → ℂ}
open Patch (Cell)
variable [Fintype ι] [Fintype κ]
variable {a : μ → Cell} {u : μ → ℤ} {W : ℕ}
open GlobalJet (Label Choice branch reads lifts nodes)
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] [NeZero b]
  {Q : Shape ρ} {f : ρ → ℝ} {y : ρ → A} {ζ : A} {ℓ : μ → Fin b} {v : μ → ρ → ℕ}
  {ε : Label ρ b} {h : Choice μ} {C₀ : ℕ}

def ratio (Q : Shape ρ) (f : ρ → ℝ) := f Q.c / f Q.a

omit [Fintype ρ] [DecidableEq ρ] in
theorem parameter (Q : Shape ρ) (s : ∀ i, rationalExp (f i)) (t : LinearIndependent ℚ f) :
    Transcendental ℚ (ratio Q f) := by
  exact LogMatrix.transcendental (irrational_pair t Q.ac.symm) (t.ne_zero Q.a)
    (s _) (by rw [ratio,div_mul_cancel₀ _ (t.ne_zero _)]; exact s _)

def chart (Q : Shape ρ) (a : μ → Cell) := Sheets.powers (Sheets.basic Q) ∘ a

omit [Fintype ι] [Fintype κ] [Fintype μ] in
theorem coordinate (a : μ → Cell) (u : μ → ℤ)
    (t : f Q.a ≠ 0) (p : Q.quad f = 0) :
    (fun i => branch b (pairing b f (chart Q a i)) (u i)) =
      linear a u (ratio Q f) ((f Q.a:ℂ)/b) ((f Q.d:ℂ)/b) (theta/b) := by
  have y : (f Q.a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr t
  have k : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
  have e : (f Q.a:ℂ) * (f Q.b:ℂ) = (f Q.c:ℂ)*(f Q.d:ℂ) := by
    exact_mod_cast (show f Q.a * f Q.b = f Q.c * f Q.d from sub_eq_zero.mp p)
  funext i
  rw [branch,chart,Function.comp_apply,Phases.pull]
  simp only [Patch.coordinate,Sheets.shrink,Sheets.standard,linear,ratio]
  change ((↑(↑(a i 0) * (f Q.a/b) + ↑(a i 1) * (f Q.c/b) +
    ↑(a i 2) * (f Q.d/b) + ↑(a i 3) * (f Q.b/b) : ℝ) : ℂ) + _ = _)
  push_cast
  field_simp
  linear_combination (a i 3:ℂ) * e

omit [Fintype ι] [Fintype κ] [DecidableEq ρ] [Fintype μ] in
theorem weight (d' : ∀ i j, v i j ≤ d*b) (p : marked b f y) (c : Estimate.cost f B)
    (e : IsPrimitiveRoot ζ b) (ℓ : μ → Fin b) (g : G) (i : μ) :
    ‖included g (nodes ζ y v ℓ i)‖ ≤ exp (d*B) := by
  rw [nodes,map_mul,norm_mul,map_pow,norm_pow,
    show ‖included g ζ‖ = 1 from
      (e.map_of_injective (included g).injective).norm'_eq_one (NeZero.ne _),one_pow,one_mul]
  have a : ‖included g (Sheets.productAt y (v i))‖ = exp (pairing b f (v i)) :=
    table_norm (a:=fun i (_ : Unit) => v i) (NeZero.pos b) p g i ()
  rw [a,Real.exp_le_exp]
  exact (le_abs_self _).trans (pair_bound (NeZero.pos b) c (d' _))
end Kummer.OrbitDisk
end FeedbackProof
end
