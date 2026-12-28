module

public import FeedbackRates.Proofs.RealOperations
public import FeedbackRates.Proofs.RealRecursion

/-!
# Uniform finite families of effective real quantities

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

@[fun_prop] theorem listTail {l : X → List Y} (cl : Computable l) :
    Computable fun x => (l x).tail := Primrec.list_tail.to_comp.comp cl

theorem semi_any [Inhabited Y] {r : X → Y → Prop}
    (h : Semi (fun x : X × Y => D x.1) (fun x => r x.1 x.2)) :
    Semi D fun x => ∃ y, r x y := by
  let f (n : ℕ) := (decode (α := Y) n).getD default
  have c : Computable f := getD Computable.decode (const _)
  have b := semi_exists (D := D) (r := fun x n => r x (f n))
    (h.comp (fst.pair (c.comp snd)) (fun _ => id))
  exact b.iff fun _ _ => ⟨fun ⟨_,e⟩ => ⟨_,e⟩,fun ⟨y,e⟩ => ⟨encode y,by simpa [f]⟩⟩

theorem semi_all_mem {l : X → List Y} {r : X → Y → Prop} (hl : Computable l)
    (h : Semi (fun x : X × Y => D x.1 ∧ x.2 ∈ l x.1) (fun x => r x.1 x.2)) :
    Semi D fun x => ∀ y ∈ l x, r x y := by
  classical
  obtain ⟨s,c,e⟩ := h
  obtain ⟨t,b,g,u⟩ := stages c
  have k : ComputablePred fun x : X × ℕ => ∀ y ∈ l x.1, t ((x.1,y),x.2) = true :=
    all_mem (r := fun (x : X × ℕ) y => t ((x.1,y),x.2) = true)
      (l := fun x => l x.1) (by fun_prop)
      (of_bool (show Computable (fun x : (X × ℕ) × Y => t ((x.1.1,x.2),x.1.2)) by fun_prop))
  refine ⟨_,re_ex k,fun x hx => ⟨fun ⟨n,a⟩ y hy =>
    (e (x,y) ⟨hx,hy⟩).mp ((u (x,y)).mpr ⟨n,a y hy⟩),fun a => ?_⟩⟩
  suffices ∀ᶠ n in atTop, ∀ y ∈ (l x).toFinset, t ((x,y),n) = true by
    simpa using this.exists
  apply (eventually_all_finset _).mpr
  intro y hy
  have h' := List.mem_toFinset.mp hy
  obtain ⟨n,hn⟩ := (u (x,y)).mp ((e (x,y) ⟨hx,h'⟩).mpr (a y h'))
  exact (eventually_ge_atTop n).mono (fun _ le => g _ _ _ le hn)

theorem semi_all_lt {n : X → ℕ} {r : X → ℕ → Prop} (hn : Computable n)
    (h : Semi (fun x : X × ℕ => D x.1 ∧ x.2 < n x.1) (fun x => r x.1 x.2)) :
    Semi D fun x => ∀ i < n x, r x i := by
  simpa only [List.mem_range] using
    semi_all_mem (D := D) (r := r) (listRange hn) (by simpa only [List.mem_range])

theorem semi_ex_mem {l : X → List Y} {r : X → Y → Prop} (hl : Computable l)
    (h : Semi (fun x : X × Y => D x.1 ∧ x.2 ∈ l x.1) (fun x => r x.1 x.2)) :
    Semi D fun x => ∃ y ∈ l x, r x y := by
  obtain ⟨s,c,e⟩ := h
  obtain ⟨t,b,_,u⟩ := stages c
  have k : ComputablePred fun x : X × ℕ => ∃ y ∈ l x.1, t ((x.1,y),x.2) = true :=
    ex_mem (r := fun (x : X × ℕ) y => t ((x.1,y),x.2) = true)
      (l := fun x => l x.1) (by fun_prop)
      (of_bool (show Computable (fun x : (X × ℕ) × Y => t ((x.1.1,x.2),x.1.2)) by fun_prop))
  refine ⟨_,re_ex k,fun x hx => ⟨fun ⟨n,y,hy,a⟩ =>
    ⟨y,hy,(e (x,y) ⟨hx,hy⟩).mp ((u (x,y)).mpr ⟨n,a⟩)⟩,fun ⟨y,hy,a⟩ => ?_⟩⟩
  obtain ⟨n,hn⟩ := (u (x,y)).mp ((e (x,y) ⟨hx,hy⟩).mpr a)
  exact ⟨n,y,hy,hn⟩

theorem Semi.split (c : ComputablePred q)
    (a : Semi (fun x => D x ∧ q x) p) (b : Semi (fun x => D x ∧ ¬ q x) p) :
    Semi D p := by
  apply (((semi_of_comp c).guarded a).or ((semi_of_comp c.not).guarded b)).iff
  intro x _
  by_cases h : q x <;> simp [h]

theorem Both.split (c : ComputablePred q)
    (a : Both (fun x => D x ∧ q x) v) (b : Both (fun x => D x ∧ ¬ q x) v) :
    Both D v := ⟨Semi.split (pull c fst) a.1 b.1,Semi.split (pull c fst) a.2 b.2⟩

theorem Both.nat {n : X → ℕ} (c : Computable n) : Both D fun x => (n x : ℝ) := by
  simpa using rational_both (D := D) (qNat c)

theorem Both.ifElse [DecidablePred p] (c : ComputablePred p)
    (a : Both (fun x => D x ∧ p x) v) (b : Both (fun x => D x ∧ ¬ p x) w) :
    Both D (fun x => if p x then v x else w x) :=
  Both.split c (a.congr (fun _ => id) (fun _ h => (ite_eq_left h.2).symm))
    (b.congr (fun _ => id) (fun _ h => (ite_eq_right h.2).symm))

end Eff
end FeedbackProof
end
