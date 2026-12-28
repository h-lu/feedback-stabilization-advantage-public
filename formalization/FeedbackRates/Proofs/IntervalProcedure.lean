module

public import FeedbackRates.Proofs.CriticalSearch
public import FeedbackRates.Proofs.SignedInterval
public import FeedbackRates.Proofs.TripleComparison

/-!
# Using the three-coordinate algorithm in an unbounded input dimension

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Locate
open Eff Computable
open Real (log)
variable {X : Type} [Primcodable X] {H : X → Prop} {z : Input} {a b j : ℕ}

def positive (z : Input) := criticalData z ∧
  ∃ a b, critical (suppliedPair z) a b ∧ b.val = a.val + 2 ∧
    ∀ i j, a ≤ j → j ≤ b → 0 < suppliedPair z i a a * suppliedPair z i j j

def block (t : Input × ℕ) : Family 2 3 := fun i => Matrix.of fun j k =>
  Strip.sign (entry t.1 i t.2 t.2) * entry t.1 i (t.2+j.val) (t.2+k.val)

theorem block_exact : Three.ExactTriple block := by
  intro i j k
  have w : Exact fun x : Input × ℕ => entry x.1 i x.2 x.2 :=
    Exact.rat (ccell fst (const i.val) snd snd)
  exact (Exact.choose (w.lt Exact.zero) Exact.one.neg Exact.one).mul
    (Exact.rat (ccell fst (const i.val) (natAdd snd (const j.val)) (natAdd snd (const k.val))))

theorem block_spec (hz : positive z) (ha : active z a (a+2)) :
    positiveTri (block (z,a)) ∧ critical (block (z,a)) 0 2 ∧
    (strict z ↔ Three.gain (block (z,a))) := by
  obtain ⟨p,i,k,c,g,w⟩ := hz
  obtain ⟨u,v,t,e,_⟩ := ha
  obtain ⟨rfl,rfl⟩ := identify c t
  subst a
  have s := Strip.triple g
  have h := s.positive c.2.1 w
  exact ⟨h,s.transfer c h,(strict_pair p.1).trans (s.gain c h)⟩

def found (t : Input × ℕ) := positive t.1 ∧ active t.1 t.2 (t.2+2)

theorem exists_index (hz : positive z) : ∃ a, active z a (a+2) := by
  obtain ⟨a,b,h,k,_⟩ := hz.2
  exact ⟨a,a,b,h,rfl,k⟩

theorem choose_index {p : Input → Prop} (h : Semi found (fun t => p t.1)) : Semi positive p := by
  have m : Semi (fun t : Input × ℕ => positive t.1) (fun t => active t.1 t.2 (t.2+2)) :=
    semiActive fst snd (natAdd snd (const 2)) (fun _ ht => ht.1)
  exact (semi_exists (D := positive) (r := fun z a => active z a (a+2) ∧ p z) (m.guarded h)).iff
    fun z hz => ⟨fun ⟨_,_,e⟩ => e,fun e => by
      obtain ⟨j,k⟩ := exists_index hz
      exact ⟨j,k,e⟩⟩

theorem positive_test (irr : Endpoint.Irrationality) : decides positive strict := by
  have h : decides found (fun t => strict t.1) :=
    (block_exact.outer_test (H := found) irr (fun _ k => (block_spec k.1 k.2).1)
      (fun _ k => (block_spec k.1 k.2).2.1)).iff fun _ k => (block_spec k.1 k.2).2.2.symm
  exact semi_both (strict_search.comp Computable.id (fun _ k => k.1))
    (choose_index h.sides.2)

end Locate
end FeedbackProof
end
