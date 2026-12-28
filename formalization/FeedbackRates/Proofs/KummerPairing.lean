module

public import FeedbackRates.Proofs.KummerImage

/-!
# Characters of the translation group and rational quotients of radical monomials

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

def phase (p : pure n z) (g : G) : Roots n :=
  ⟨Units.mk0 (g z/z) (div_ne_zero (by exact map_ne_zero_iff g g.injective |>.mpr p.1) p.1),
    (mem_rootsOfUnity _ _).mpr (by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_mk0,div_pow,← map_pow]
      obtain ⟨q,e⟩ := p.2.2
      rw [e,map_ratCast]
      exact div_self (by rw [← e]; exact pow_ne_zero _ p.1))⟩

theorem phase_eq (p : pure n z) (g : G) : g z = scalar n (phase p g)*z := by
  change g z = g z / z * z
  rw [div_mul_cancel₀ _ p.1]

variable [Fintype ι]

def mono (r : ι → A) (u : ι → Fin n) : A := ∏ i, (r i)^(u i).val

theorem mono_pure (p : ∀ i, pure n (r i)) (u : ι → Fin n) : pure n (mono r u) :=
  Finset.prod_induction _ (pure n) (fun _ _ => pure.mul) (pure.one n) fun i _ => (p i).pow _

def character (r : ι → A) (u : ι → Fin n) : image n r →* A where
  toFun t := ∏ i, scalar n (t.val i)^(u i).val
  map_one' := by simp
  map_mul' := by
    intro t s
    simp only [Subgroup.coe_mul,Pi.mul_apply,map_mul,mul_pow,Finset.prod_mul_distrib]

theorem action (p : ∀ i, pure n (r i)) (g : G) (d : cycl n g) :
    ∃ t : image n r, ∀ u : ι → Fin n, g (mono r u) = character r u t * mono r u := by
  let t : image n r := ⟨fun i => phase (p i) g,g,d,fun i => phase_eq (p i) g⟩
  refine ⟨t,fun u => ?_⟩
  change g (mono r u) = (∏ i, scalar n (phase (p i) g)^(u i).val) * mono r u
  rw [mono,map_prod,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow,phase_eq (p i) g,mul_pow]

theorem collision (h : 0 < n) (p : ∀ i, pure n (r i)) {u v : ι → Fin n}
    (c : character r u = character r v) :
    constant ((mono r u / mono r v)^2) := by
  apply rational_square h ((mono_pure p u).div (mono_pure p v))
  intro g e
  obtain ⟨t,w⟩ := action p g e
  have b : character r v t ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (scalar_ne _)
  rw [map_div₀,w,w,c,mul_div_mul_left _ _ b]

end Kummer
end FeedbackProof
end
