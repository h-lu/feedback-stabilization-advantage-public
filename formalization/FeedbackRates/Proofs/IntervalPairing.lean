module

public import FeedbackRates.Proofs.Contiguous
public import FeedbackRates.Proofs.BlockWitness

/-!
# Restriction of the one-sided pairing test to an interval of three indices

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Strip
open Couple
variable {A : Family 2 d} {a b : Fin d} {e : Fin 3 → Fin d} {v l : Vec d}

structure Triple (e : Fin 3 → Fin d) (a b : Fin d) : Prop extends Segment e where
  first : e 0 = a
  last : e 2 = b

namespace Triple
variable (s : Triple e a b)
include s

theorem inside (j : Fin 3) : a ≤ e j ∧ e j ≤ b := by
  rw [← s.first,← s.last]
  exact ⟨s.mono.monotone (by omega),s.mono.monotone (by omega)⟩

theorem range_iff (i : Fin d) : i ∈ Set.range e ↔ a ≤ i ∧ i ≤ b := by
  constructor
  · rintro ⟨j,rfl⟩
    exact s.inside j
  exact fun h => s.fill 0 2 i (s.first.trans_le h.1) (h.2.trans_eq s.last.symm)

theorem extend_supported (x : Vec 3) : supported a b (Function.extend e x 0) := by
  intro i g
  exact Function.extend_apply' x (0:Vec d) i (mt (s.range_iff i).mp g)

theorem extend_eq (h : supported a b v) : Function.extend e (v ∘ e) 0 = v := by
  funext i
  by_cases g : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := g
    rw [s.mono.injective.extend_apply]
    rfl
  rw [Function.extend_apply' _ _ _ g,h i (mt (s.range_iff i).mpr g)]
  rfl

theorem pair (t : upper A) (h : supported a b v) (l : Vec d) (w : Word 2) :
    dotProduct (l ∘ e) ((prod (pick (normalizedBlock A a b) e) w).mulVec (v ∘ e)) =
      dotProduct l ((prod (normalizedBlock A a b) w).mulVec v) := by
  have u : upper (normalizedBlock A a b) := by
    intro i j k g
    simp [normalizedBlock,t i j k g]
  rw [dotProduct,dotProduct]
  apply Fintype.sum_of_injective e s.mono.injective
  · intro i out
    have g := mt (s.range_iff i).mpr out
    rw [inside_col h t]
    unfold Couple.D
    rw [outside_row _ _ _ _ g,h i g,mul_zero,mul_zero]
  intro j
  rw [s.toSegment.apply u,s.extend_eq h]
  rfl

theorem safe (t : upper A) :
    Couple.bound A a b ↔ Mech.safe (pick (normalizedBlock A a b) e) := by
  constructor
  · rintro ⟨l,v,σ,i,j,u,h,k⟩
    refine ⟨l ∘ e,v ∘ e,σ,by simp [s.first,i],by simp [s.last,j],u,fun w => ?_⟩
    rw [s.pair t h]
    exact k w
  rintro ⟨l,v,σ,g⟩
  let x := Function.extend e l (0:Vec d)
  let y := Function.extend e v (0:Vec d)
  have j := s.extend_supported v
  refine ⟨x,y,σ,?_,?_,g.unit,j,fun w => ?_⟩
  · rw [← s.first]
    exact (s.mono.injective.extend_apply _ _ _).trans g.row
  · rw [← s.last]
    exact (s.mono.injective.extend_apply _ _ _).trans g.col
  rw [← s.pair t j]
  simp only [x,Function.extend_comp s.mono.injective]
  exact g.all w

end Triple

end Strip
end FeedbackProof
end
