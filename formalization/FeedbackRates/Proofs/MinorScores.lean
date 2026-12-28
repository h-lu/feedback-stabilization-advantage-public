module

public import FeedbackRates.Proofs.EnergyDefect

/-!
# Comparing weighted systems of columns by a single minor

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

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

open Matrix
variable [Fintype ι] [Fintype κ]
  {M X E : Matrix ι κ ℂ} {Z : Matrix ι κ A}

variable [DecidableEq ι]

def value (Z : Matrix ι κ A) (c : ι ↪ κ) := (Z.submatrix id c).det

abbrev Choice (Z : Matrix ι κ A) := {c : ι ↪ κ // value Z c ≠ 0}

def weight (w : κ → ℝ) (c : ι ↪ κ) := ∑ i, w (c i)

def selected (Z : Matrix ι κ A) (w : κ → ℝ) (c : Choice Z) (g : G) :=
  weight w c.val + log ‖included g (value Z c.val)‖

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem log_pos_val (g : G) {v : A} (u : v ≠ 0) : 0 < ‖included g v‖ :=
  norm_pos_iff.mpr ((map_ne_zero_iff (included g) (included g).injective).mpr u)

def affordable (Z : Matrix ι κ A) (B : ℝ) : Prop :=
  denominator Z B ∧ ∀ (c : ι ↪ κ) (g : G), ‖included g (value Z c)‖ ≤ exp (Fintype.card ι * B)

theorem of_energy (b : denominator Z B)
    (h : ∀ g i, energy ((conjugate Z g).row i) ≤ exp (2*B)) : affordable Z B := by
  refine ⟨b,fun c g => ?_⟩
  rw [value,at_det]
  apply uniform
  exact fun i => (energy_restriction (conjugate Z g) id c i).trans (h g _)

omit [Fintype κ] in
theorem upper_minor (b : affordable Z B) (c : ι ↪ κ) (g : G) :
    ‖included g (value Z c)‖ ≤ exp (Fintype.card ι * B) := b.2 c g

omit [Fintype κ] in
theorem upper (b : affordable Z B) (w : κ → ℝ) (c : Choice Z) (g : G) :
    selected Z w c g ≤ weight w c.val + Fintype.card ι * B := by
  apply add_le_add le_rfl
  exact (Real.log_le_iff_le_exp (log_pos_val g c.property)).mpr (upper_minor b _ g)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem clear_formula {v : A} (u : v ≠ 0) (d : ℕ) (p : 0 < d) (n : ℕ) (g : G) :
    log ‖included g ((d:A)^n * v)‖ = (n:ℝ) * log d + log ‖included g v‖ := by
  rw [map_mul,map_pow,map_natCast,norm_mul,norm_pow,Complex.norm_natCast,
    Real.log_mul (by positivity) (log_pos_val g u).ne',Real.log_pow]

omit [Fintype κ] in
theorem clear_minor (c : ι ↪ κ) (d : ℕ) (e : ∀ i j, IsIntegral ℤ ((d:A)*Z i j)) :
    IsIntegral ℤ ((d:A)^Fintype.card ι * value Z c) := by
  rw [value,← Matrix.det_smul]
  exact integral_det (fun _ _ => e _ _)

omit [Fintype κ] in
theorem witness (b : affordable Z B) (c : Choice Z) :
    ∃ v : A, IsIntegral ℤ v ∧ v ≠ 0 ∧
      (∀ g, ‖included g v‖ ≤ exp (Fintype.card ι * (2*B))) ∧
      ∀ g, log ‖included g v‖ ≤ Fintype.card ι * B + log ‖included g (value Z c.val)‖ := by
  obtain ⟨d,p,h,e⟩ := b.1
  let v := (d:A)^Fintype.card ι * value Z c.val
  have u : v ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast p.ne')) c.property
  have h' : log d ≤ B := (Real.log_le_iff_le_exp (by positivity)).mpr h
  have k (g : G) : log ‖included g v‖ ≤
      Fintype.card ι * B + log ‖included g (value Z c.val)‖ := by
    dsimp only [v]
    rw [clear_formula c.property d p]
    exact add_le_add (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)) le_rfl
  refine ⟨v,clear_minor c.val d e,u,fun g => ?_,k⟩
  rw [← Real.log_le_iff_le_exp (log_pos_val g u),two_mul,mul_add]
  exact (k g).trans (add_le_add le_rfl
    ((Real.log_le_iff_le_exp (log_pos_val g c.property)).mpr (upper_minor b _ g)))

theorem best [Nonempty (Choice Z)] (w : κ → ℝ) :
    ∃ c : Choice Z, ∀ d : Choice Z, weight w d.val ≤ weight w c.val :=
  Finite.exists_max (fun d : Choice Z => weight w d.val)

theorem readout [Nonempty (Choice Z)] (w : κ → ℝ) (g : G) :
    ∃ c : Choice Z, ∀ d : Choice Z, selected Z w d g ≤ selected Z w c g :=
  Finite.exists_max (fun d : Choice Z => selected Z w d g)

def optimum (Z : Matrix ι κ A) [Nonempty (Choice Z)] (w : κ → ℝ) :=
  weight w (best (Z:=Z) w).choose.val

def measured (Z : Matrix ι κ A) [Nonempty (Choice Z)] (w : κ → ℝ) (g : G) :=
  selected Z w (readout (Z:=Z) w g).choose g

theorem measured_le [Nonempty (Choice Z)] (b : affordable Z B) (w : κ → ℝ) (g : G) :
    measured Z w g ≤ optimum Z w + Fintype.card ι * B :=
  (upper b _ _ _).trans (add_le_add ((best (Z:=Z) w).choose_spec _) le_rfl)

end Estimate

end Kummer
end FeedbackProof
end
