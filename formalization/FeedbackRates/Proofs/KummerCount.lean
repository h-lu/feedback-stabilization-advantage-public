module

public import FeedbackRates.Proofs.KummerHeights

/-!
# Counting distinct characters of a group of translations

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

variable [Fintype ι]

theorem finite_values (a : ∀ i, rationalExp (t i)) :
    ∃ S : Finset ℝ, ∀ {n : ℕ}, 0 < n → ∀ {r : ι → A}, marked n t r →
      ∀ u v : ι → Fin n, character r u = character r v → exp (change t u v) ∈ S := by
  classical
  obtain ⟨d,p,f⟩ := clearing a
  obtain ⟨b,l⟩ := exists_nat_gt (d*exp (4*mass t))
  refine ⟨(Finset.range b).image fun i : ℕ => (i:ℝ)/d,?_⟩
  intro n h r e u v c
  obtain ⟨k,w⟩ := f h u v (collision_real h e c)
  have g : 0 < (k:ℝ) := by rw [← w]; positivity
  have kn : 0 < k := by exact_mod_cast g
  have kb : k < (b:ℤ) := by
    have m := (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (change_bound h t u v)) p.le).trans_lt l
    rw [w] at m
    exact_mod_cast m
  refine Finset.mem_image.mpr ⟨k.toNat,Finset.mem_range.mpr (by omega),?_⟩
  have j : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg kn.le
  rw [j,← w,mul_div_cancel_left₀ _ p.ne']

theorem change_inj (p : 0 < n) (a : LinearIndependent ℚ t) (v : ι → Fin n) :
    Function.Injective fun u => exp (change t u v) := by
  intro u w e
  have d := Real.exp_injective e
  dsimp only [change] at d
  exact distinct a n (by
    have u' := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) d
    linarith [(div_left_inj₀ (by positivity : (n:ℝ) ≠ 0)).mp u'])

theorem fiber_bound [DecidableEq ι] (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t) :
    ∃ b : ℕ, ∀ {n : ℕ} [NeZero n] {r : ι → A}, marked n t r →
      Fintype.card (ι → Fin n) ≤ b*Nat.card (image n r) := by
  classical
  obtain ⟨s,f⟩ := finite_values a
  refine ⟨s.card,?_⟩
  intro n _ r d
  let H := image n r
  let : Fintype H := Fintype.ofFinite H
  let T := Finset.univ.image (fun u : ι → Fin n => character r u)
  have h : T.card ≤ Nat.card H := by
    have j := (linearIndependent_monoidHom H A).comp (fun c : T => c.val)
      Subtype.val_injective
    have l := j.fintype_card_le_finrank
    rwa [Fintype.card_coe,Module.finrank_pi,← Nat.card_eq_fintype_card] at l
  apply le_trans _ (Nat.mul_le_mul_left s.card h)
  rw [← Finset.card_univ]
  apply Finset.card_le_mul_card_image_of_maps_to (f := fun u : ι → Fin n => character r u)
    (fun u _ => Finset.mem_image_of_mem _ (Finset.mem_univ u))
  intro c e
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp e
  refine Finset.card_le_card_of_injOn _ ?_ (change_inj (NeZero.pos n) k v).injOn
  exact fun u hu => f (NeZero.pos n) d u v (Finset.mem_filter.mp hu).2

end Kummer
end FeedbackProof
end
