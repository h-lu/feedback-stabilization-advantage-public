module

public import FeedbackRates.Proofs.RefinedWindow

/-!
# Arbitrary computable scales and a dichotomy for the two decision problems

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

namespace Refined
open Real (sqrt)
variable {C : ℕ}

open Eff Computable LogTest
variable {q : Query} {u : ℚ}
variable {budgetFn : Query → ℕ} {l : Query → ℚ}
variable {f : ℕ × Query → ℕ}

theorem running (w : ¬gapProcedure) (c : Computable f) :
    ∃ r : ℕ → Query, Computable r ∧ StrictMono (amount ∘ r) ∧
      ∀ i : ℕ, missed f (2^(amount (r i))) (r (i+1)) := by
  obtain ⟨u,d,x⟩ := select_witness w c
  let g (q : Query) := u (2^(amount q))
  have h : Computable g := d.comp (natPow (Computable.const _) c_amount)
  let r : ℕ → Query := Nat.rec (motive:=fun _ => Query) (u 1) (fun _ => g)
  have v : Computable r :=
    recur (a:=fun _ : ℕ => r) (step:=fun z => g z.2.2)
      Computable.id (Computable.const (u 1)) (h.comp (Computable.snd.comp Computable.snd))
      (fun _ _ => rfl)
  have m (i : ℕ) : missed f (2^(amount (r i))) (r (i+1)) := x (2^(amount (r i)))
  refine ⟨r,v,strictMono_nat_of_lt_succ (fun i => ?_),m⟩
  exact lt_of_not_ge (fun l => (m i).2.1 (height_support l))

theorem equivalence :
    ¬gapProcedure ↔ ∀ f : ℕ × Query → ℕ, Computable f →
      ∃ r : ℕ → Query, Computable r ∧ StrictMono (amount ∘ r) ∧
        ∀ i : ℕ, missed f (2^(amount (r i))) (r (i+1)) := by
  refine ⟨fun w _ c => running w c,?_⟩
  rintro y ⟨b,c,h⟩
  obtain ⟨r,_,_,u⟩ := y _ (c.comp Computable.snd)
  have e := u 0
  have j := ((h _ e.1).2).resolve_left e.2.2.1
  exact j.not_ge (e.close (h _ e.1).1 (le_max_right _ _)).le

theorem obstruction (w : ¬gapProcedure) (c : Computable f) :
    ∃ r : ℕ → Query, Computable r ∧ StrictMono (amount ∘ r) ∧
      ∀ i : ℕ, let q := r (i+1)
        let K := 2^(amount (r i))
        queryData q ∧ ¬coincident q ∧
        (∃ j p, p.Prime ∧ K < p ∧ (p ∣ (bases q j).num.natAbs ∨ p ∣ (bases q j).den)) ∧
        ∀ C, amount q ≤ C → C ≤ max (amount q) (f (K,q)) →
          |discrepancy q| < (threshold C:ℝ) ∧ ∀ n : ℕ, 0 < n →
            (∃ a : Grid (ratio C*n) → ℤ, shortArray (cells _) (ratio C*n) C n a) ∧
            (∀ a : Grid (ratio C*n) → ℤ, shortArray (cells _) (ratio C*n) C n a →
              agrees q a (C*n) ∧ ¬agrees q a (ratio C*n)) ∧
            (∀ {κ : Type} (z : κ → Query) (l : κ → Cell), (∀ j, queryData (z j)) →
              (∀ j, amount (z j) ≤ C) → (∀ j, coincident (z j) ∨ z j = q) →
              (∀ j, width (l j) ≤ 4*(C*n)) →
              4*(rowTable z l (ratio C*n)).rank ≤ 3*(ratio C*n)^4) := by
  obtain ⟨r,v,b,u⟩ := running w c
  refine ⟨r,v,b,fun i => ?_⟩
  have t := u i
  exact ⟨t.1,t.2.2.1,not_bounded t.2.1,
    fun _ h e => ⟨t.close h e,fun _ p => ⟨data ((small_number _).trans h) p,
      fun _ => t.agrees h e p,fun _ _ => t.ranks h e p⟩⟩⟩

end Refined
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
