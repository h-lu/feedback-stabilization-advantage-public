module

public import FeedbackRates.Proofs.RadicalField

/-!
# Finite translation groups of marked radicals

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

def constant (z : A) := ∃ q : ℚ, z = q

def pure (n : ℕ) (z : A) := z ≠ 0 ∧ starAlg z = z ∧ constant (z^n)

theorem constant.mul (u : constant z) (v : constant w) : constant (z*w) := by
  obtain ⟨q,rfl⟩ := u
  obtain ⟨r,rfl⟩ := v
  exact ⟨q*r,by push_cast; rfl⟩

theorem constant.div (u : constant z) (v : constant w) : constant (z/w) := by
  obtain ⟨q,rfl⟩ := u
  obtain ⟨r,rfl⟩ := v
  exact ⟨q/r,by push_cast; rfl⟩

theorem pure.one (n : ℕ) : pure n 1 := by
  refine ⟨one_ne_zero,map_one _,1,by simp⟩

theorem pure.mul (u : pure n z) (v : pure n w) : pure n (z*w) := by
  refine ⟨mul_ne_zero u.1 v.1,by rw [map_mul,u.2.1,v.2.1],?_⟩
  rw [mul_pow]
  exact u.2.2.mul v.2.2

theorem pure.div (u : pure n z) (v : pure n w) : pure n (z/w) := by
  refine ⟨div_ne_zero u.1 v.1,by rw [map_div₀,u.2.1,v.2.1],?_⟩
  rw [div_pow]
  exact u.2.2.div v.2.2

theorem pure.pow (u : pure n z) (k : ℕ) : pure n (z^k) := by
  induction k with
  | zero => rw [pow_zero]; exact pure.one _
  | succ k ih => rw [pow_succ]; exact ih.mul u

def cycl (n : ℕ) (g : G) := ∀ z : A, z^n = 1 → g z = z

theorem rational_square (p : 0 < n) (a : pure n z) (e : ∀ g, cycl n g → g z = z) :
    constant (z^2) := by
  have r : z^2 ∈ range (algebraMap ℚ A) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro g
    have t := e (turn g) fun _ => turn_roots g p
    rw [turn_radical _ _ p a.1 a.2.1 a.2.2,div_eq_iff a.1] at t
    rw [map_pow,t,sq]
  obtain ⟨q,v⟩ := r
  exact ⟨q,by rw [← v]; simp⟩

abbrev Roots (n : ℕ) := ↥(rootsOfUnity n A)

def scalar (n : ℕ) : Roots n →* A := (Units.coeHom A).comp (rootsOfUnity n A).subtype

theorem scalar_pow (u : Roots n) : scalar n u ^ n = 1 := by
  have k := (mem_rootsOfUnity _ _).mp u.property
  exact (Units.val_pow_eq_pow_val u.val n).symm.trans (congrArg Units.val k)

theorem scalar_ne (u : Roots n) : scalar n u ≠ 0 := Units.ne_zero _

def image (n : ℕ) (r : ι → A) : Subgroup (ι → Roots n) where
  carrier := {u | ∃ g, cycl n g ∧ ∀ i, g (r i) = scalar n (u i) * r i}
  one_mem' := ⟨AlgEquiv.refl,fun _ _ => rfl,fun i => by simp⟩
  mul_mem' := by
    rintro u v ⟨g,c,e⟩ ⟨h,d,f⟩
    refine ⟨g.trans h,fun z l => by rw [AlgEquiv.trans_apply,c _ l,d _ l],fun i => ?_⟩
    rw [AlgEquiv.trans_apply,e,map_mul,d _ (scalar_pow _),f,Pi.mul_apply,map_mul,mul_assoc]
  inv_mem' := by
    rintro u ⟨g,c,e⟩
    refine ⟨g.symm,fun z l => ?_,fun i => ?_⟩
    · rw [AlgEquiv.symm_apply_eq]
      exact (c z l).symm
    rw [AlgEquiv.symm_apply_eq,map_mul,c _ (scalar_pow _),e,← mul_assoc,← map_mul,
      Pi.inv_apply,inv_mul_cancel,map_one,one_mul]

end Kummer
end FeedbackProof
end
