module

public import FeedbackRates.Proofs.KummerCount

/-!
# Uniform index and simultaneous phase shifts for independent rational logarithms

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

def primitive (n : ℕ) := Complex.exp (2 * Real.pi * Complex.I / n)

theorem primitive_lift (p : 0 < n) : ∃ z : A, (z:ℂ) = primitive n ∧ z^n = 1 := by
  have e : primitive n ^ n = 1 := (Complex.isPrimitiveRoot_exp _ p.ne').pow_eq_one
  have u : IsIntegral ℚ (primitive n) := IsIntegral.of_pow p (by rw [e]; exact isIntegral_one)
  refine ⟨⟨_,mem_algebraicClosure_iff.mpr u.isAlgebraic⟩,rfl,?_⟩
  apply Subtype.ext
  simpa using e

variable [Fintype ι]

theorem index_bound (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t) :
    ∃ b : ℕ, ∀ {n : ℕ} [NeZero n] {r : ι → A}, marked n t r →
      (image n r).index ≤ b := by
  classical
  obtain ⟨b,h⟩ := fiber_bound a k
  refine ⟨b,?_⟩
  intro n _ r d
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α:=image n r))
  rw [Subgroup.index_mul_card,Nat.card_fun]
  refine le_trans ?_ (h d)
  rw [Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card]
  exact Nat.pow_le_pow_left (card_rootsOfUnity _ _) _

theorem whole_multiples (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t) :
    ∃ D : ℕ, 0 < D ∧ ∀ {n : ℕ} [NeZero n] {r : ι → A}, marked n t r →
      ∀ h : ι → Roots n, h^D ∈ image n r := by
  obtain ⟨b,f⟩ := index_bound a k
  refine ⟨b.factorial,Nat.factorial_pos b,?_⟩
  intro n _ r d h
  obtain ⟨l,e⟩ := Nat.dvd_factorial Subgroup.index_pos (f d)
  rw [e,pow_mul]
  exact (image n r).pow_mem ((image n r).pow_index_mem h) l

theorem translations (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t) :
    ∃ D : ℕ, 0 < D ∧ ∀ n : ℕ, 0 < n → ∃ r : ι → A, marked n t r ∧
      ∀ h : ι → ℕ, ∃ g : G, cycl n g ∧ ∀ i,
        (g (r i):ℂ) = primitive n ^ (D*h i)*exp (t i/n) := by
  obtain ⟨D,p,f⟩ := whole_multiples a k
  refine ⟨D,p,fun n n0 => ?_⟩
  let : NeZero n := ⟨n0.ne'⟩
  obtain ⟨r,d⟩ := marking n0 a
  obtain ⟨z,e,u⟩ := primitive_lift n0
  let y := rootsOfUnity.mkOfPowEq z u
  have m : scalar n y = z := rfl
  refine ⟨r,d,fun h => ?_⟩
  obtain ⟨g,c,v⟩ := f d (fun i => y^(h i))
  refine ⟨g,c,fun i => ?_⟩
  rw [v i,Pi.pow_apply,map_pow,map_pow,m,← pow_mul,mul_comm (h i)]
  simp only [IntermediateField.coe_mul,IntermediateField.coe_pow,e,(d i).2]

end Kummer
end FeedbackProof
end
