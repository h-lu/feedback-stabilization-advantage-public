module

public import FeedbackRates.Proofs.GlobalJetNodes
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Individual choices of integer lifts at each place and each lattice node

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

def residue (v : ι → ρ → ℕ) (l : ι → Fin b) (a : Label ρ b) (i : ι) : ℕ :=
  a.1.val.val * (l i).val + ∑ j, (a.2 j).val * v i j

def lifts (v : ι → ρ → ℕ) (l : ι → Fin b) (a : Label ρ b) (u : ι → ℤ) (h : ℕ) :=
  ∀ i, |u i| ≤ (h:ℤ)*b ∧ ∃ k : ℤ, u i = residue v l a i + k*b

def branch (b : ℕ) (x : ℝ) (u : ℤ) : ℂ := x + (((u:ℝ)/b:ℝ):ℂ) * theta

omit [Fintype ι] [NeZero b] in
theorem read_node {a : Label ρ b} (e : (z:ℂ) = primitive b) (m : marked b f r)
    (c : reads z r g a) (i : ι) :
    included g (nodes z r v l i) = primitive b ^ residue v l a i * exp (pairing b f (v i)) := by
  have zv : included g z = primitive b ^ a.1.val.val := by
    rw [Kummer.Estimate.inc_apply,c.1,IntermediateField.coe_pow,e]
  rw [nodes,map_mul,map_pow,zv,← pow_mul,residue,pow_add,mul_assoc,
    ← Kummer.Phases.product_value m]
  rw [← Finset.prod_pow_eq_pow_sum,productAt,map_prod,map_prod,← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow,c.2 j,mul_pow,← pow_mul,map_pow]
  rfl

theorem branch_re (b : ℕ) (x : ℝ) (u : ℤ) : (branch b x u).re = x := by
  simp [branch,theta,Complex.mul_re,Complex.mul_im]

theorem branch_exp {u : ℤ} (x : ℝ) (y : ∃ k : ℤ, u = n + k*b) :
    Complex.exp (branch b x u) = primitive b ^ n * exp x := by
  obtain ⟨k,rfl⟩ := y
  rw [branch,Complex.exp_add,← Complex.ofReal_exp,mul_comm (exp x:ℂ),primitive,← Complex.exp_nat_mul]
  have l : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have r : (((((n:ℤ)+k*b:ℤ):ℝ)/b:ℝ):ℂ) * theta = n*(theta/b)+k*theta := by
    push_cast
    field_simp
  rw [r,Complex.exp_add,theta,Complex.exp_int_mul_two_pi_mul_I,mul_one]

theorem branch_size {H' : ℕ} {x : ℝ} {u : ℤ} (p : |x| ≤ B) (h : |u| ≤ (H':ℤ)*b) :
    ‖branch b x u‖ ≤ B+8*H' := by
  have a : ‖theta‖ ≤ 8 := by
    rw [theta,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
    linarith [Real.pi_lt_four]
  have w : |(u:ℝ)/b| ≤ H' := by
    rw [abs_div,Nat.abs_cast]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos b))).mpr (by exact_mod_cast h)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using p
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul a w (abs_nonneg _) (by norm_num)

end LogMatrix.GlobalJet
end FeedbackProof
end
