module

public import FeedbackRates.Proofs.IntegerSlice
public import FeedbackRates.Proofs.RadiusTest

/-!
# A fixed separated gap, with both the five-dimensional and the binary slice

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Eff Hist

theorem Eff.hard_by {X : Type} [Primcodable X] {D P : X → Prop}
    {C : (ℕ → Prop) → Prop} {S : ℕ → Prop} (s : hard C (fun _ => True) S)
    {f : ℕ → X} (c : Computable f) (h : ∀ n, D (f n) ∧ (S n ↔ P (f n))) :
    hard C D P := by
  intro T g
  obtain ⟨u,b,e⟩ := s T g
  exact ⟨_,c.comp b,fun n => ⟨(h _).1,(e n).2.trans (h _).2⟩⟩

theorem Slice.sep (J : Slice m d) {b : ℝ}
    (h : ∀ e, (halt e → L (J.B e) = 1) ∧ (¬ halt e → b ≤ L (J.B e))) :
    separatedSlot m d b := by
  obtain ⟨f,c,r⟩ := J.records
  have a (e) := same_rates (r e)
  have g (e) : F (read (f e)) = 1 := (a e).1.trans (J.feedback e)
  have u (e) (p : halt e) : L (read (f e)) = 1 := (a e).2.trans ((h e).1 p)
  have l (e) (p : ¬ halt e) : b ≤ L (read (f e)) := ((h e).2 p).trans (a e).2.ge
  refine ⟨J.A,J.u,f,J.code,J.entries,c,J.ccode,
    fun e => ⟨by rw [J.int_eq]; exact r _,g e,u e,l e⟩,?_⟩
  intro ε p q
  have y : (0:ℝ) < ε := by exact_mod_cast p
  constructor
  · obtain ⟨Q,d,t⟩ := prove_separatedEquality
    refine ⟨_,re_pull d (Computable.id.pair (Computable.const (pack ε))),?_⟩
    rintro z ⟨⟨n,hz⟩,hs⟩
    apply t (z,pack ε)
    simpa [pack_spec,separation] using And.intro hz.1 (And.intro p hs)
  apply hard_by halt_hard c
  intro e
  refine ⟨⟨J.on_slice (r _),g e,?_⟩,?_⟩
  · by_cases t : halt e
    · exact Or.inl (u _ t)
    exact Or.inr (q.trans (l _ t))
  unfold equal
  rw [g]
  exact ⟨fun t => (u _ t).symm,fun t => by
    by_contra v
    linarith [l e v]⟩

theorem root_sqrt (n : ℕ) (h : 0 < n) :
    root (2*n) 2 = root n (Real.sqrt 2) := by
  apply (pow_left_inj₀ (root_nn (by norm_num) _) (root_nn (Real.sqrt_nonneg 2) _)
    (show 2*n ≠ 0 by omega)).mp
  rw [pow_root (by norm_num) (by omega),pow_mul',pow_root (by positivity) h,
    Real.sq_sqrt (by norm_num)]

theorem prove_separatedSlots :
  ∃ k : ℕ, 3 ≤ k ∧ separatedSlot k 5 (Real.sqrt 2) ∧
    separatedSlot 2 (5 * (k-1)) (root (2 * (k-1)) 2) ∧
    ∃ (A : Family k 5) (u : Slot k 5) (f : ℕ → Input), integral A ∧ Computable f ∧
      ∀ e, intSlice A u (f e) ∧ F (read (f e)) = 1 ∧
        (halt e → L (read (f e)) = 1) ∧ (¬ halt e → L (read (f e)) = Real.sqrt 2) := by
  obtain ⟨k,K,h⟩ := event_kit
  refine ⟨k+1+3,by omega,?_,?_,?_⟩
  · apply K.slice.sep
    intro e
    rw [K.given]
    exact ⟨(K.halts h e).1,fun b => ((K.halts h e).2 b).ge⟩
  · rw [Nat.mul_comm 5,show k+1+3-1 = k+2+1 by omega]
    apply K.binary.sep
    intro e
    obtain ⟨lo,eq⟩ := K.lower e
    refine ⟨fun t => eq.mp ((K.halts h e).1 t),fun z => ?_⟩
    rw [root_sqrt _ (by omega),← (K.halts h e).2 z]
    exact lo
  obtain ⟨f,c,r⟩ := K.slice.records
  refine ⟨K.slice.A,K.slice.u,f,K.slice.entries,c,fun e => ⟨K.slice.on_slice (r _),
    (K.slice.integer_one (r e)).2.2,?_⟩⟩
  rw [(same_rates (r e)).2,K.given]
  exact K.halts h e

end FeedbackProof
end
