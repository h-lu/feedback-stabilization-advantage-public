module

public import FeedbackRates.Proofs.Difference

/-!
# A universal enumeration of changes witnessed in complete finite computations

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

open Nat.Partrec.Code

def runAt (e t j : ℕ) := sim e (Nat.pair e j) t
def answer (e t j : ℕ) := decide (runAt e t j = some 1)

def observed (p : ℕ × ℕ) :=
  ∃ n : ℕ, (∀ j < n.unpair.1+1, (runAt p.1 n.unpair.2 j).isSome = true) ∧
    p.2 ≤ changes (answer p.1 n.unpair.2) n.unpair.1

@[fun_prop] theorem crunAt {e t j : X → ℕ}
    (ce : Computable e) (ct : Computable t) (cj : Computable j) :
    Computable fun x => runAt (e x) (t x) (j x) := sim_comp ce (natPair ce cj) ct

@[fun_prop] theorem canswer {e t j : X → ℕ}
    (ce : Computable e) (ct : Computable t) (cj : Computable j) :
    Computable fun x => answer (e x) (t x) (j x) :=
  (Eff.eq (crunAt ce ct cj) (const (some 1))).decide

theorem ex_nat {p : X → ℕ → Prop} (h : ComputablePred fun t : X × ℕ => p t.1 t.2) :
    REPred fun x => ∃ n, p x n := re_ex h

theorem re_observed : REPred observed := by
  unfold observed
  apply ex_nat
  apply Eff.and
  · apply all_lt (by fun_prop)
    apply of_bool
    apply Eff.isSome
    apply crunAt <;> fun_prop
  apply natLe (by fun_prop)
  apply cchanges _ (by fun_prop)
  apply canswer <;> fun_prop

def index (e : ℕ) (a : ℕ × ℕ → Bool) :=
  ∀ x i, run e (Nat.pair x i) = Part.some (if a (x,i) then 1 else 0)

theorem indexed {a : ℕ × ℕ → Bool} (ca : Computable a) : ∃ e, index e a := by
  have c : Computable fun i : ℕ => if a i.unpair then (1:ℕ) else 0 :=
    Eff.choose (of_bool (ca.comp unpair)) (const 1) (const 0)
  obtain ⟨k,h⟩ := exists_code.mp (Partrec.nat_iff.mp c.partrec)
  exact ⟨_,fun x i => by rw [run_code k,h]; simp⟩

theorem observes {a : ℕ × ℕ → Bool} {e : ℕ} (h : index e a) (m : ℕ) :
    observed (e,m) ↔ ∃ i, m ≤ changes (fun j => a (e,j)) i := by
  constructor
  · rintro ⟨n,b,z⟩
    refine ⟨n.unpair.1,?_⟩
    have eq (j : ℕ) (hj : j ≤ n.unpair.1) : answer e n.unpair.2 j = a (e,j) := by
      obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (b j (Nat.lt_succ_of_le hj))
      have r : v ∈ run e (Nat.pair e j) := evaln_sound hv
      rw [h,Part.mem_some_iff] at r
      unfold answer
      rw [hv,r]
      cases a (e,j) <;> decide
    exact z.trans_eq (congr_changes eq)
  rintro ⟨i,hi⟩
  have c : ∀ᶠ t in atTop, ∀ j ∈ Finset.range (i+1),
      runAt e t j = some (if a (e,j) then 1 else 0) := by
    apply (eventually_all_finset _).mpr
    intro j _
    have k : (if a (e,j) then 1 else 0) ∈ run e (Nat.pair e j) := by rw [h,Part.mem_some_iff]
    obtain ⟨t,ht⟩ := evaln_complete.mp k
    exact (eventually_ge_atTop t).mono fun _ le => evaln_mono le ht
  obtain ⟨t,b⟩ := c.exists
  refine ⟨Nat.pair i t,?_⟩
  simp only [Nat.unpair_pair]
  refine ⟨fun j hj => by rw [b j (Finset.mem_range.mpr hj)]; rfl,hi.trans_eq ?_⟩
  apply congr_changes
  intro j hj
  rw [answer,b j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))]
  cases a (e,j) <;> decide

end Guess
end FeedbackProof
end
