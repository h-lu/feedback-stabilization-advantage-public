module

public import FeedbackRates.Proofs.BandRadicals

/-!
# Factorization into a root of unity and a real exponential in every embedding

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

def value (n : ℕ) (t : ι → ℝ) (a : ι → ℤ) :=
  ∑ i, (a i:ℝ)*(t i/n)

def root (r : ι → A) (g : G) (a : ι → ℤ) :=
  ∏ i, (included g (r i)/(r i:ℂ)) ^ a i

theorem root_order (e : marked n t r) (a : ι → ℤ) (g : G) : (root r g a)^n = 1 := by
  rw [root,← Finset.prod_pow]
  refine Finset.prod_eq_one (fun i _ => ?_)
  have v : (included g (r i)/(r i:ℂ))^n = 1 := by
    rw [div_pow,← map_pow,← IntermediateField.coe_pow]
    have z : ((r i)^n:ℂ) ≠ 0 := pow_ne_zero _
      (show (r i:ℂ) ≠ 0 by rw [(e i).2]; simp)
    obtain ⟨q,b⟩ := (e i).1.2.2
    rw [← IntermediateField.coe_pow,b] at z
    rw [b]
    convert div_self z using 2
    simp
  rw [← zpow_natCast,← _root_.zpow_mul,mul_comm,_root_.zpow_mul,zpow_natCast,v,_root_.one_zpow]

theorem root_norm (p : 0 < n) (e : marked n t r) (a : ι → ℤ) (g : G) :
    ‖root r g a‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne').mp
  rw [← norm_pow,root_order e,norm_one,one_pow]

theorem image (e : marked n t r) (a : ι → ℤ) (g : G) :
    included g (powers r a) = root r g a * (exp (value n t a) : ℂ) := by
  rw [powers,map_prod,root,value,Real.exp_sum,Complex.ofReal_prod,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have z : (r i:ℂ) ≠ 0 := by rw [(e i).2]; simp
  have v : (exp ((a i:ℝ)*(t i/n)):ℂ) = (r i:ℂ)^a i := by
    rw [Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_intCast,
      Complex.exp_int_mul,← Complex.ofReal_exp,← (e i).2]
  rw [v,← mul_zpow,div_mul_cancel₀ _ z,map_zpow₀]

theorem height.bound (p : 0 < n) (h : height t C) (b : short n D a) :
    |value n t a| ≤ D*C := by
  obtain ⟨_,_,_,_,e⟩ := h
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg D))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have v : |(a i:ℝ)| ≤ D*(n:ℝ) := by
    have : |a i| ≤ (D:ℤ)*n := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast b i
    exact_mod_cast this
  rw [abs_mul,abs_div,Nat.abs_cast,mul_div_left_comm,mul_comm |t i|]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr v)
    (abs_nonneg _)

theorem pay [DecidableEq X] (p : 0 < n) (e : marked n t r) (h : height t C)
    (b : ∀ x ∉ s, short n D (w x)) :
    payable (fun x => powers r (w x)) s (D*C) := by
  refine ⟨funded p e h b,fun g x k => ?_⟩
  rw [image e,norm_mul,root_norm p e,one_mul,Complex.norm_real,Real.norm_eq_abs,Real.abs_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (height.bound p h (b x k)))

end Band

end Kummer
end FeedbackProof
end
