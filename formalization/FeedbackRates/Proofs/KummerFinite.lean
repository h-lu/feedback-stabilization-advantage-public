module

public import FeedbackRates.Proofs.KummerTranslations

/-!
# Simultaneous translations after restriction to any finite-index subgroup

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

theorem lift_power (u : Roots n) (g : G) (c : cycl n g)
    (e : g z = scalar n u * z) (k : ℕ) :
    cycl n (g^k) ∧ (g^k) z = scalar n (u^k)*z := by
  induction k with
  | zero =>
    simp only [pow_zero,map_one,one_mul]
    exact ⟨fun _ _ => rfl,rfl⟩
  | succ k ih =>
    rw [pow_succ',pow_succ,map_mul]
    refine ⟨fun v p => ?_,?_⟩
    · rw [AlgEquiv.mul_apply,ih.1 v p,c v p]
    rw [AlgEquiv.mul_apply,ih.2,map_mul,c _ (scalar_pow _),e,mul_assoc]

theorem uniform_power (H : Subgroup G) [H.FiniteIndex] (g : G) :
    g ^ H.index.factorial ∈ H := by
  obtain ⟨n,p,q,w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H:=H) Subgroup.index_pos.ne' g
  obtain ⟨b,k⟩ := Nat.dvd_factorial p q
  rw [k,pow_mul]
  exact H.pow_mem w _

variable [Fintype ι]

theorem stable_multiples (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ D : ℕ, 0 < D ∧ ∀ {n : ℕ} [NeZero n] {r : ι → A}, marked n t r →
      ∀ h : ι → Roots n, ∃ g ∈ H, cycl n g ∧ ∀ i, g (r i) = scalar n (h i ^ D)*r i := by
  obtain ⟨D,p,f⟩ := whole_multiples a k
  refine ⟨D*H.index.factorial,by positivity,?_⟩
  intro n _ r d h
  obtain ⟨g,c,e⟩ := f d h
  refine ⟨_,uniform_power H g,?_,fun i => ?_⟩
  · intro z u
    generalize H.index.factorial = l
    induction l with
    | zero => rw [pow_zero]; rfl
    | succ l ih => rw [pow_succ',AlgEquiv.mul_apply,ih,c z u]
  rw [pow_mul]
  exact (lift_power _ g c (e i) _).2

def realizes (H : Subgroup G) (n : ℕ) (r : ι → A) (h : ι → ℕ) :=
  ∃ g ∈ H, cycl n g ∧ ∀ i, (g (r i):ℂ) = primitive n ^ (h i) * (r i:ℂ)

theorem stable (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    (H : Subgroup G) [H.FiniteIndex] :
    ∃ D : ℕ, 0 < D ∧ ∀ {n : ℕ}, 0 < n → ∀ {r : ι → A}, marked n t r →
      ∀ h : ι → ℕ, realizes H n r (fun i => D*h i) := by
  obtain ⟨D,p,f⟩ := stable_multiples a k H
  refine ⟨D,p,?_⟩
  intro n n0 r d h
  let : NeZero n := ⟨n0.ne'⟩
  obtain ⟨z,e,u⟩ := primitive_lift n0
  let y := rootsOfUnity.mkOfPowEq z u
  have m : scalar n y = z := rfl
  obtain ⟨g,hg,c,v⟩ := f d (fun i => y^(h i))
  refine ⟨g,hg,c,fun i => ?_⟩
  rw [v i,map_pow,map_pow,m,← pow_mul,mul_comm (h i)]
  simp only [IntermediateField.coe_mul,IntermediateField.coe_pow,e]

end Kummer
end FeedbackProof
end
