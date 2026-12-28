module

public import FeedbackRates.Proofs.FiveInputs

/-!
# Nonuniform decisions on integer points of intervals

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace OrderedCode
open Eff Computable
variable {X Y : Type} [Primcodable X] [Primcodable Y] {f : ℕ → ℚ} {i j : ℕ}

@[fun_prop] theorem int_le {a b : X → ℕ} (ha : Computable a) (hb : Computable b) :
    ComputablePred fun x => integer (a x) ≤ integer (b x) := by
  have h : ComputablePred fun x => (a x).unpair.1 + (b x).unpair.2 ≤
      (b x).unpair.1 + (a x).unpair.2 := by fun_prop
  apply h.of_eq
  intro x; unfold integer; omega

theorem int_lower (a : ℤ) : ComputablePred fun n => a ≤ integer n :=
  (int_le (const (intCode a)) Computable.id).of_eq fun _ => by simp [int_spec]

theorem int_upper (a : ℤ) : ComputablePred fun n => integer n ≤ a :=
  (int_le Computable.id (const (intCode a))).of_eq fun _ => by simp [int_spec]

theorem decidable_ints {S : Set ℤ} (h : S.OrdConnected) :
    ComputablePred fun n => integer n ∈ S := by
  by_cases e : S.Nonempty
  · have l : ComputablePred fun n => BddBelow S → sInf S ≤ integer n :=
      Eff.impl (pred_const _) (int_lower _)
    have u : ComputablePred fun n => BddAbove S → integer n ≤ sSup S :=
      Eff.impl (pred_const _) (int_upper _)
    apply (Eff.and l u).of_eq
    intro n
    constructor
    · rintro ⟨b,c⟩
      have left : ∃ x ∈ S, x ≤ integer n := by
        by_cases v : BddBelow S
        · exact ⟨_,Int.csInf_mem e v,b v⟩
        obtain ⟨x,m,t⟩ := not_bddBelow_iff.mp v (integer n)
        exact ⟨x,m,t.le⟩
      have right : ∃ x ∈ S, integer n ≤ x := by
        by_cases v : BddAbove S
        · exact ⟨_,Int.csSup_mem e v,c v⟩
        obtain ⟨x,m,t⟩ := not_bddAbove_iff.mp v (integer n)
        exact ⟨x,m,t.le⟩
      obtain ⟨x,m,t⟩ := left
      obtain ⟨y,k,v⟩ := right
      exact h.out m k ⟨t,v⟩
    intro b
    exact ⟨fun v => csInf_le v b,fun v => le_csSup v b⟩
  exact (pred_const False).of_eq fun _ => iff_of_false id (fun m => e ⟨_,m⟩)

theorem decidable_interval {I : Set ℝ} (h : I.OrdConnected) :
    ComputablePred fun n => (integer n:ℝ) ∈ I :=
  decidable_ints (h.preimage_mono (fun _ _ b => Int.cast_le.mpr b))

end OrderedCode
end FeedbackProof
end
