module

public import FeedbackRates.Proofs.Stages

/-!
# Counting changes and stabilizing bounded increasing counters

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Guess
open Eff Computable Encodable
variable {X Y : Type} [Primcodable X] [Primcodable Y]
  {n : ℕ} {g : ℕ → Bool} {S : ℕ → Prop}

@[simp] theorem zero (g : ℕ → Bool) : changes g 0 = 0 := by simp [changes]

theorem succ (g : ℕ → Bool) (s : ℕ) :
    changes g (s+1) = if g s ≠ g (s+1) then changes g s + 1 else changes g s := by
  unfold changes
  rw [Finset.range_add_one,Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (by simp)]
  rfl

theorem mono (g : ℕ → Bool) : Monotone (changes g) :=
  monotone_nat_of_le_succ fun i => by rw [succ]; split <;> omega

theorem parity (z : g 0 = false) (s : ℕ) : g s = true ↔ changes g s % 2 = 1 := by
  induction s with
  | zero => simp [z]
  | succ s ih =>
    rw [succ]
    cases e : g s <;> cases b : g (s+1) <;> simp [e] at ih ⊢ <;> omega

theorem congr_changes {u v : ℕ → Bool} (h : ∀ i ≤ n, u i = v i) :
    changes u n = changes v n := by
  unfold changes
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_range] at hi
  rw [h i hi.le,h (i+1) hi]

theorem stable_count {a : ℕ → ℕ} (m : Monotone a) (b : ∀ i, a i ≤ n) :
    ∃ s, ∀ t ≥ s, a t = a s := by
  classical
  let v (j : ℕ) := ∃ i, a i = j
  obtain ⟨s,e⟩ : v (Nat.findGreatest v n) :=
    Nat.findGreatest_spec (b 0) ⟨0,rfl⟩
  refine ⟨s,fun t l => (m l).antisymm' ?_⟩
  rw [e]
  exact Nat.le_findGreatest (b t) ⟨t,rfl⟩

theorem cchanges {g : X → ℕ → Bool} {i : X → ℕ}
    (h : Computable fun x : X × ℕ => g x.1 x.2) (hi : Computable i) :
    Computable fun x => changes (g x) (i x) := by
  refine recur (a := fun x j => changes (g x) j)
    (step := fun t => if g t.1 t.2.1 ≠ g t.1 (t.2.1+1) then t.2.2+1 else t.2.2)
    hi (by simpa using (const (α := X) (0:ℕ))) ?_ (fun _ _ => succ _ _)
  exact Eff.choose (Eff.ne (h.comp (fst.pair (fst.comp snd)))
    (h.comp (fst.pair (natSucc (fst.comp snd))))) (natSucc (snd.comp snd)) (snd.comp snd)

theorem re_changes {g : X × ℕ → Bool} (h : Computable g) (i : ℕ) :
    REPred fun x => ∃ t, i ≤ changes (fun s => g (x,s)) t := by
  apply re_ex (R := fun x => i ≤ changes (fun s => g (x.1,s)) x.2)
  exact natLe (const i) (cchanges (h.comp ((fst.comp fst).pair snd)) snd)

theorem greatest {p : X → ℕ → Prop} [DecidableRel p] {u : X → ℕ}
    (hu : Computable u) (h : ComputablePred fun x : X × ℕ => p x.1 x.2) :
    Computable fun x => Nat.findGreatest (p x) (u x) := by
  refine recur (a := fun x n => Nat.findGreatest (p x) n)
    (step := fun t => if p t.1 (t.2.1+1) then t.2.1+1 else t.2.2)
    hu (by simpa using (const (α := X) (0:ℕ))) ?_ (fun _ _ => Nat.findGreatest_succ _)
  exact Eff.choose (pull h (fst.pair (natSucc (fst.comp snd)))) (natSucc (fst.comp snd))
    (snd.comp snd)

theorem budget {a : ℕ → ℕ} (m : Monotone a) (b : ℕ → Bool)
    (e : ∀ t, g (t+1) = b (a t)) (s : ℕ) : changes g (s+1) ≤ a s + 1 := by
  induction s with
  | zero => rw [succ,zero]; split <;> omega
  | succ s ih =>
    rw [succ,e,e]
    have h : a s ≤ a (s+1) := m (Nat.le_succ s)
    rcases h.eq_or_lt with eq|lt
    · rw [eq]; simp; omega
    split <;> omega

end Guess
end FeedbackProof
end
