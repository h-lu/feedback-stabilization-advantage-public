module

public import FeedbackRates.Proofs.TorusFactors

/-!
# A relatively prime element in a linear system of translates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

theorem count_factors {f : ι → Ring2} (i : ∀ x, Irreducible (f x))
    (e : ∀ x y, Associated (f x) (f y) → x = y) (S : Finset ι)
    (n : p ≠ 0) (v : ∀ x ∈ S, f x ∣ p) : S.card ≤ size p := by
  classical
  induction S using Finset.induction_on generalizing p with
  | empty => simp
  | @insert x S h ih =>
    obtain ⟨q,rfl⟩ := v x (Finset.mem_insert_self _ _)
    have a := right_ne_zero_of_mul n
    have u : S.card ≤ size q := by
      apply ih a
      intro y hy
      have l := (i y).prime.dvd_or_dvd (v y (Finset.mem_insert_of_mem hy))
      refine l.resolve_left fun d => h ?_
      rwa [← e y x ((i y).associated_of_dvd (i x) d)]
    rw [Finset.card_insert_of_notMem h,size_mul (i x).ne_zero a]
    have w := size_pos (i x)
    omega

theorem shifted_factor {t : ι → ℝ} [Fintype ι] (d : Function.Injective t)
    (k : Irrational α) (n : p ≠ 0) (m : size p < Fintype.card ι)
    (j : Irreducible g) (z : aeval (node α x) g = (0:ℝ)) :
    ∃ i, ¬ g ∣ shift α (t i) p := by
  by_contra! e
  let f i := shift α (-(t i)) g
  have l (i) : Irreducible (f i) := j.map (motion α (-(t i)))
  have r (a b) (h : Associated (f a) (f b)) : a = b :=
    d (neg_injective (free k j.ne_zero z h))
  refine m.not_ge ?_
  rw [← Finset.card_univ]
  apply count_factors l r _ n
  intro i _
  have h := map_dvd (shift α (-(t i))) (e i)
  rw [← AlgHom.comp_apply,compose,neg_add_cancel,shift_zero,AlgHom.id_apply] at h
  exact h

theorem scale_dvd (a : ℝ) (u : g ∣ p) : g ∣ (a • p) := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact dvd_mul_of_dvd_right u _

theorem at_most_one (h : ¬g ∣ p ∨ ¬g ∣ q) :
    {x : ℝ | g ∣ p + x • q}.Subsingleton := by
  intro x v y w
  change g ∣ p + x • q at v
  change g ∣ p + y • q at w
  by_contra n
  have d := dvd_sub v w
  rw [add_sub_add_left_eq_sub,← sub_smul] at d
  have k := scale_dvd (x-y)⁻¹ d
  rw [inv_smul_smul₀ (sub_ne_zero.mpr n)] at k
  have j := dvd_sub v (scale_dvd x k)
  rw [add_sub_cancel_right] at j
  exact h.elim (· j) (· k)

theorem avoid (A : Ring2 → Prop) (zero : A 0)
    (sum : ∀ p q, A p → A q → ∀ x : ℝ, A (p+x • q))
    (S : Finset Ring2) (w : ∀ g ∈ S, ∃ p, A p ∧ ¬g ∣ p) :
    ∃ p, A p ∧ ∀ g ∈ S, ¬g ∣ p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,zero,by simp⟩
  | @insert g S h ih =>
    obtain ⟨a,l,u⟩ := ih fun t y => w t (Finset.mem_insert_of_mem y)
    obtain ⟨b,s,v⟩ := w g (Finset.mem_insert_self _ _)
    let B (t : Ring2) := {x : ℝ | t ∣ a + x • b}
    have f (t) (ht : t ∈ insert g S) : (B t).Finite := by
      apply Set.Subsingleton.finite
      apply at_most_one
      rcases Finset.mem_insert.mp ht with rfl|m
      · exact Or.inr v
      exact Or.inl (u t m)
    obtain ⟨x,r⟩ := ((insert g S).finite_toSet.biUnion (t := B) f).exists_notMem
    exact ⟨_,sum a b l s x,fun t ht j => r (mem_iUnion₂.mpr ⟨t,ht,j⟩)⟩

open UniqueFactorizationMonoid

theorem choose_poly (A : Ring2 → Prop) (zero : A 0)
    (sum : ∀ p q, A p → A q → ∀ x : ℝ, A (p+x • q)) (n : p ≠ 0)
    (u : ∀ g, Irreducible g → g ∣ p → ∃ q, A q ∧ ¬g ∣ q) :
    ∃ q, A q ∧ IsRelPrime p q := by
  classical
  let S := (factors p).toFinset
  obtain ⟨q,h,r⟩ := avoid A zero sum S fun g e =>
    u g (irreducible_of_factor _ (Multiset.mem_toFinset.mp e))
      (dvd_of_mem_factors (Multiset.mem_toFinset.mp e))
  refine ⟨q,h,WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun e => n e.1) ?_⟩
  intro z i l v
  obtain ⟨a,e,t⟩ := exists_mem_factors_of_dvd n i l
  exact r a (Multiset.mem_toFinset.mpr e) (t.dvd_iff_dvd_left.mp v)

end Torus
end FeedbackProof
end
