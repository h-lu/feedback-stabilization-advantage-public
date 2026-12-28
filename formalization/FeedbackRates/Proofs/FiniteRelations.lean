module

public import FeedbackRates.Proofs.LogAlternatives

/-!
# Deciding rational linear relations among any fixed finite family of real numbers

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

open Eff Computable LogTest
variable {T L : Type} [Primcodable T] {P : T → Prop}

theorem exists_code [Primcodable L] [Inhabited L] {f : T → L → Prop}
    (h : Semi (fun x : T × L => P x.1) (fun x => f x.1 x.2)) :
    Semi P (fun x => ∃ l, f x l) := by
  let g (n : ℕ) := (Encodable.decode (α := L) n).getD default
  have c : Computable g := Eff.getD Primrec.decode.to_comp (const _)
  have a := semi_exists (D := P) (r := fun x i => f x (g i))
    (h.comp (fst.pair (c.comp snd)) fun _ => id)
  refine a.iff fun x _ => ⟨fun ⟨i,w⟩ => ⟨_,w⟩,fun ⟨l,w⟩ => ⟨Encodable.encode l,?_⟩⟩
  simpa [g,Encodable.encodek]

theorem each [Fintype L] {f : L → T → Prop} (c : ∀ i, ComputablePred (f i)) :
    ComputablePred fun x => ∀ i, f i x := by
  classical
  suffices h : ∀ s : Finset L, ComputablePred (fun x => ∀ i ∈ s, f i x) from
    (h .univ).of_eq (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => simp; fun_prop
  | @insert a s h ih =>
    exact (Eff.and (c a) ih).of_eq (by simp)

theorem sum_fixed [Fintype L] {f : L → T → ℚ} (c : ∀ i, Computable (f i)) :
    Computable (fun x => ∑ i, f i x) := by
  classical
  suffices h : ∀ s : Finset L, Computable (fun x => ∑ i ∈ s, f i x) from h .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; fun_prop
  | @insert a s h ih => exact (qAdd (c a) ih).of_eq (by simp [h])

theorem prod_fixed [Fintype L] {f : L → T → ℚ} (c : ∀ i, Computable (f i)) :
    Computable (fun x => ∏ i, f i x) := by
  classical
  suffices h : ∀ s : Finset L, Computable (fun x => ∏ i ∈ s, f i x) from h .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp; fun_prop
  | @insert a s h ih => exact (qMul (c a) ih).of_eq (by simp [h])

theorem detect [Fintype L] (b : L → ℝ) {c : L → T → ℚ} (hc : ∀ i, Computable (c i)) :
    ComputablePred fun x => ∑ i, (c i x:ℝ) * b i = 0 := by
  let V := Submodule.span ℚ (range b)
  let u (i : L) : V := ⟨b i,Submodule.subset_span (mem_range_self i)⟩
  let : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (finite_range b)
  let E := (Module.finBasis ℚ V).equivFun
  let p (j : Fin (Module.finrank ℚ V)) (x : T) := ∑ i, c i x * E (u i) j = 0
  have e (j) : ComputablePred (p j) := by
    have v := sum_fixed (f := fun i x => c i x * E (u i) j)
      (fun i => qMul (hc i) (const _))
    unfold p
    fun_prop
  refine (each e).of_eq fun x => ?_
  have k : (∀ j, p j x) ↔ E (∑ i, c i x • u i) = 0 := by
    rw [map_sum,funext_iff]
    simp only [p,Finset.sum_apply,LinearEquiv.map_smul,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  rw [k,map_eq_zero_iff E E.injective,Subtype.ext_iff]
  simp [u,Rat.smul_def]

end LogMatrix
end FeedbackProof
end
