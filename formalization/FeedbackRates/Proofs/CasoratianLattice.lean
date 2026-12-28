module

public import FeedbackRates.Proofs.CasoratianProjection
public import FeedbackRates.Proofs.PhasesCriterion

/-!
# Encoding the cost and distinctness hypotheses on a finite lattice

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℝ} {E : ℕ}
variable {A D : ℕ} {S R : ℝ}
variable [Fintype κ] {T : ℕ} {δ : ℝ}
open Kummer (Shape)
open Kummer.Sheets (permits transform substitute)
open Kummer.Estimate (cost pair_bound pairing)
open Patch (linear Cell coordinate cone)
variable {ρ : Type} [Fintype ρ] {f : ρ → ℝ} {E' : Fin 4 → ρ → ℕ}
  {w : ι → Cell} {v : ι → ρ → ℕ} {Q : Shape ρ}

theorem pair_injective (h : LinearIndependent ℚ f) :
    Function.Injective (pairing 1 f) := by
  intro u v l
  have q : ∑ i, ((u i:ℚ) - v i) • f i = 0 := by
    simp only [Rat.smul_def,Rat.cast_sub,Rat.cast_natCast,sub_mul,Finset.sum_sub_distrib]
    simpa only [pairing,Nat.cast_one,div_one,sub_eq_zero] using l
  exact funext fun i => Nat.cast_injective (R:=ℚ) (sub_eq_zero.mp
    (Fintype.linearIndependent_iff.mp h _ q i))

omit [Fintype ι] in
theorem lattice (e : Kummer.Estimate.cost f B) (size : ∀ i j, v i j ≤ d) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ exp (d*B) ∧
    ∀ i, (D:ℂ) * powers (pairing 1 f ∘ v) i ∈ integral := by
  obtain ⟨_,q,u,a,_⟩ := e
  let D := ∏ i, (q i).den
  have p : 0 < D := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨D^d,pow_pos p _,?_,?_⟩
  · have b : (D:ℝ) ≤ exp B := (Real.log_le_iff_le_exp (by positivity : 0 < (D:ℝ))).mp
      (by simpa only [D,Nat.cast_prod] using a)
    rw [Nat.cast_pow,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) b _
  intro i
  simp only [D,Nat.cast_pow,Nat.cast_prod,powers,Function.comp_apply,pairing,Nat.cast_one,div_one,
    Real.exp_sum,Real.exp_nat_mul,u,Complex.ofReal_prod,Complex.ofReal_pow,Complex.ofReal_ratCast,
    ← Finset.prod_pow,← Finset.prod_mul_distrib]
  apply integral.prod_mem
  intro j _
  apply extend (size i j)
  rw [← mul_pow]
  apply integral.pow_mem
  have h : ((q j).den:ℂ)*(q j:ℂ) = (q j).num := by exact_mod_cast (q j).den_mul_eq_num
  exact ⟨_,h.symm⟩

omit [Fintype ι] in
theorem lift (E : Fin 4 → ρ → ℕ) (f : ρ → ℝ) (w : ι → Cell) :
    pairing 1 f ∘ (Kummer.Sheets.powers E ∘ w) = coordinate (transform E f) ∘ w := by
  funext i
  simpa only [Function.comp_apply,show Kummer.Sheets.shrink (transform E f) 1 = transform E f by
    funext j; simp [Kummer.Sheets.shrink]] using Kummer.Phases.pull f E (w i) 1

end LogMatrix.Casoratian
end FeedbackProof
end
