module

public import FeedbackRates.Proofs.CostCases
public import FeedbackRates.Proofs.PenaltySearch

/-!
# Uniform upper cuts for the ordered normalized pair

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable Plane
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

open LinearTest
variable {M : X → ℕ → Mat 2} {C : X → ℕ → ℝ} {q : X → ℝ} {n k' : X → ℕ}

def pairStream {α : Type} (v : Fin 2 → α) (i : ℕ) := if i = 0 then v 0 else v 1

@[simp] theorem letter_pair (A : Family 2 2) : letters 2 (pairStream A) = A := by
  ext1 i; fin_cases i <;> rfl

@[simp] theorem price_pair (c : Vec 2) : prices 2 (pairStream c) = c := by
  ext i; fin_cases i <;> rfl

theorem mat_pair {A : X → Family 2 2} (h : ∀ i, Matrices D fun x => A x i) :
    LettersOK D (fun x => pairStream (A x)) := by
  intro j k
  apply Both.split (Eff.eq snd (const 0))
  · exact ((h 0 j k).comp fst (fun _ => id)).congr (fun _ b => b.1)
      (fun _ b => by simp [pairStream,b.2])
  exact ((h 1 j k).comp fst (fun _ => id)).congr (fun _ b => b.1)
    (fun _ b => by simp [pairStream,b.2])

theorem real_pair {c : X → Vec 2} (h : ∀ i, Both D fun x => c x i) :
    CostsOK D (fun x => pairStream (c x)) := by
  apply Both.split (Eff.eq snd (const 0))
  · exact ((h 0).comp fst (fun _ => id)).congr (fun _ b => b.1)
      (fun _ b => by simp [pairStream,b.2])
  exact ((h 1).comp fst (fun _ => id)).congr (fun _ b => b.1)
    (fun _ b => by simp [pairStream,b.2])

variable {z : X → Input}

theorem costs_both (cz : Computable z) (p : ∀ x, D x → regular (plane (z x))) (i : Fin 2) :
    Both D fun x => costs (plane (z x)) i := by
  have a := ((read_pair cz i).det.abs.both (D := D)).logarithm
    (fun _ h => abs_pos.mpr (p _ h i))
  exact a.div Exact.two.both (fun _ _ => by norm_num)

theorem normal_letters (cz : Computable z) (p : ∀ x, D x → regular (plane (z x))) :
    LettersOK D (fun x => pairStream (normal (plane (z x)))) :=
  mat_pair (fun i j k => (costs_both cz p i).neg.exponential.mul (read_pair cz i j k).both)

theorem plane_contract (cz : Computable z) (p : ∀ x, D x → regular (plane (z x))) :
    Semi D fun x => F (normal (plane (z x))) < 1 := by
  simpa only [letter_pair] using
    semi_contract (const 2) (fun _ _ => by decide) (normal_letters cz p)

def priceDiff (A : Family 2 2) : Vec 2 := ![0,costs A 1 - costs A 0]

theorem diff_both (cz : Computable z) (p : ∀ x, D x → regular (plane (z x))) :
    CostsOK D (fun x => pairStream (priceDiff (plane (z x)))) := by
  apply real_pair
  intro i
  fin_cases i
  · exact Both.zero
  exact (costs_both cz p 1).sub (costs_both cz p 0)

theorem plane_K (cz : Computable z) (p : ∀ x, D x → regular (plane (z x))) (a : Both D q) :
    Semi D fun x => K (normal (plane (z x))) (priceDiff (plane (z x))) < (q x:EReal) := by
  simpa only [letter_pair,price_pair] using
    semi_K (const 2) (normal_letters cz p) (diff_both cz p) a
      (fun _ hx => by rw [letter_pair]; exact normal_unit (p _ hx))

theorem plane_H (cz : Computable z) (p : ∀ x, D x → regular (plane (z x))) (a : Both D q)
    (f : ∀ x, D x → F (normal (plane (z x))) < 1) :
    Semi D fun x => H (normal (plane (z x))) (priceDiff (plane (z x))) < (q x:EReal) := by
  simpa only [letter_pair,price_pair] using
    semi_H (const 2) (normal_letters cz p) (diff_both cz p) a (fun _ _ => by decide)
      (fun _ hx => by rw [letter_pair]; exact normal_unit (p _ hx))
      (fun _ hx => by rw [letter_pair]; exact f _ hx)

end Cut

open Cut Eff Computable

theorem prove_remainingTest :
  (∀ A : Family 2 2, regular A → costs A 0 < costs A 1 → F (normal A) < 1 →
    let B := normal A
    let c := ![0, costs A 1 - costs A 0]
    H B c = ↑((costs A 1 - costs A 0) * sInf (balanced B)) ∧
    (F A < L A ↔ K B c < H B c)) ∧
  ∀ useH : Bool, onDomain REPred
    (fun x : Input × ℕ => contracted x.1 ∧ costs (plane x.1) 0 < costs (plane x.1) 1 ∧
      0 < rat x.2)
    (fun x =>
      let A := plane x.1
      let c := ![0, costs A 1 - costs A 0]
      (if useH then H (normal A) c else K (normal A) c) < ↑(Real.log (rat x.2))) := by
  constructor
  · exact fun A p b f => ⟨shifted p f (sub_pos.mpr b),ordered p⟩
  intro u
  let D (x : Input × ℕ) := contracted x.1 ∧ costs (plane x.1) 0 < costs (plane x.1) 1 ∧
    0 < rat x.2
  have h : Both D fun x => Real.log (rat x.2) :=
    (rational_both (comp_rat.comp snd)).logarithm (fun _ p => Rat.cast_pos.mpr p.2.2)
  have p : ∀ x, D x → regular (plane x.1) := fun _ hx => hx.1.1.2
  cases u
  · exact plane_K fst p h
  exact plane_H fst p h (fun _ hx => hx.1.2)

end FeedbackProof
end
