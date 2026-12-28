module

public import FeedbackRates.Proofs.GlobalJetOrbit

/-!
# Lattice nodes with a separately indexed root of unity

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

open Kummer (G Shape marked primitive)
open Kummer.Estimate (included conjugate pairing)
open Kummer.Sheets (permits transform substitute productAt)
open Patch (linear Cell coordinate cone)
variable {ρ : Type} [Fintype ρ] [NeZero b] {f : ρ → ℝ}
  {r : ρ → Kummer.A} {z : Kummer.A} {g : G}
  {w : ι → Cell} {v : ι → ρ → ℕ} {l : ι → Fin b} {Q : Shape ρ}
open Kummer (theta)

def nodes (z : Kummer.A) (r : ρ → Kummer.A) (v : ι → ρ → ℕ) (l : ι → Fin b) (i : ι) :=
  z ^ (l i).val * productAt r (v i)

omit [Fintype ι] in
theorem common (a : marked b f r) (u : IsPrimitiveRoot z b)
    (h : Kummer.Estimate.cost f B) (size : ∀ i j, v i j ≤ d*b) (l : ι → Fin b) :
    ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (d*B) ∧ ∀ i, IsIntegral ℤ (m*nodes z r v l i) := by
  obtain ⟨m,y,p,w⟩ := (Kummer.Estimate.paid (a := fun i (_ : Unit) => v i)
    (NeZero.pos b) a h (D:=d) (fun i _ j => size i j)).1
  refine ⟨m,y,p,fun i => ?_⟩
  rw [nodes,mul_left_comm]
  exact ((u.isIntegral (NeZero.pos b)).pow _).mul (w i ())

theorem scaling (b : ℕ) (f : ρ → ℝ) (v : ρ → ℕ) :
    pairing b f v = pairing 1 f v / b := by
  simp [pairing,Finset.sum_div,mul_div_assoc]

omit [Fintype ι] in
theorem norm_node (a : marked b f r) (u : IsPrimitiveRoot z b) (v : ι → ρ → ℕ)
    (l : ι → Fin b) (i : ι) : ‖included 1 (nodes z r v l i)‖ = exp (pairing b f (v i)) := by
  rw [nodes,map_mul,map_pow,norm_mul,norm_pow,
    show ‖included 1 z‖ = 1 from (u.map_of_injective (included 1).injective).norm'_eq_one (NeZero.ne _),one_pow,one_mul,
    Kummer.Phases.product_value a,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]

omit [Fintype ι] in
theorem distinct (a : marked b f r) (u : IsPrimitiveRoot z b) (k : LinearIndependent ℚ f)
    (i : Function.Injective (fun t => (v t,l t))) :
    Function.Injective (nodes z r v l) ∧ ∀ j, nodes z r v l j ≠ 0 := by
  have nz (j : ι) : nodes z r v l j ≠ 0 := by
    intro h
    have b := norm_node a u v l j
    rw [h,map_zero,norm_zero] at b
    exact Real.exp_ne_zero _ b.symm
  refine ⟨?_,nz⟩
  intro m n eq
  have q := congrArg (fun x => ‖included 1 x‖) eq
  simp only [norm_node a u,Real.exp_injective.eq_iff,scaling b] at q
  have t : v m = v n := pair_injective k
    ((div_left_inj₀ (Nat.cast_ne_zero.mpr (NeZero.ne b))).mp q)
  have np : productAt r (v m) ≠ 0 := fun w => nz m (by rw [nodes,w,mul_zero])
  rw [nodes,nodes,← t] at eq
  have e : l m = l n := Fin.ext (u.pow_inj (l m).isLt (l n).isLt (mul_right_cancel₀ np eq))
  exact i (Prod.ext t e)

end LogMatrix.GlobalJet
end FeedbackProof
end
