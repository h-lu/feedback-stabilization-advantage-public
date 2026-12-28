module

public import FeedbackRates.Proofs.BandTransfer
public import FeedbackRates.Proofs.RadicalHeight

/-!
# Simultaneous denominators for signed powers of rational radicals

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

def height (t : ι → ℝ) (C : ℝ) :=
  0 ≤ C ∧ ∃ q : ι → ℚ, (∀ i, exp (t i) = q i) ∧
    log (∏ i, ((q i).den:ℝ)*(((q i)⁻¹).den:ℝ)) ≤ C ∧ ∑ i, |t i| ≤ C

theorem exists_height (h : ∀ i, rationalExp (t i)) : ∃ C, height t C := by
  choose q e using h
  exact ⟨_,le_max_of_le_right (Finset.sum_nonneg fun _ _ => abs_nonneg _),q,e,
    le_max_left _ _,le_max_right _ _⟩

def powers (r : ι → A) (a : ι → ℤ) := ∏ i, (r i) ^ a i

def short (n D : ℕ) (a : ι → ℤ) := ∀ i, (a i).natAbs ≤ D*n

omit [Fintype ι] in
theorem signed_clear (p : 0 < n) {q : ℚ} {j : ℤ}
    (e : z^n = q) (v : z ≠ 0) (h : j.natAbs ≤ D*n) :
    IsIntegral ℤ (((q.den:A)*((q⁻¹).den:A))^D * z^j) := by
  have f : (z⁻¹)^n = ((q⁻¹:ℚ):A) := by rw [inv_pow,e,Rat.cast_inv]
  have a := clear_one (D:=D) (m:=j.toNat) p e (by omega)
  have b := clear_one (D:=D) (m:=(-j).toNat) p f (by omega)
  have w : z^j = z^j.toNat * (z⁻¹)^(-j).toNat := by
    rw [inv_pow,← div_eq_mul_inv,← zpow_natCast,← zpow_natCast,
      ← zpow_sub₀ v,Int.toNat_sub_toNat_neg]
  rw [w,mul_pow,mul_mul_mul_comm]
  exact a.mul b

theorem funded [DecidableEq X] (p : 0 < n) (e : marked n t r)
    (c : height t C) (l : ∀ x ∉ s, short n D (w x)) :
    denominator (diagonal (cut s fun x => powers r (w x))) (D*C) := by
  obtain ⟨_,q,f,u,_⟩ := c
  let Q := ∏ i, (q i).den * ((q i)⁻¹).den
  have v : 0 < Q := Finset.prod_pos fun _ _ => Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)
  have b : log Q ≤ C := by simpa [Q] using u
  refine ⟨Q^D,pow_pos v _,?_,fun x y => ?_⟩
  · rw [Nat.cast_pow,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      ((Real.log_le_iff_le_exp (by positivity)).mp b) _
  by_cases h : x = y
  · subst y
    rw [Matrix.diagonal_apply_eq,cut]
    split
    · rw [mul_zero]; exact isIntegral_zero
    next a =>
      simp only [Q,powers,Nat.cast_pow,Nat.cast_prod,Nat.cast_mul,← Finset.prod_pow,
        ← Finset.prod_mul_distrib]
      exact IsIntegral.prod _ fun i _ => signed_clear p
        (constant_power p (f i) (e i).2) (e i).1.1 (l x a i)
  rw [Matrix.diagonal_apply_ne _ h,mul_zero]
  exact isIntegral_zero

end Band

end Kummer
end FeedbackProof
end
