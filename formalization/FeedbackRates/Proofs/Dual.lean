module

public import FeedbackRates.Proofs.Accumulate

/-!
# The simplex maximum and equality under reweighting

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Block
variable {A : Family m d} {r : Fin m → Vec k} {a b s t : ℝ} {w : Word m} {x : Vec d} {y : Vec k} {q : Bool}

open Real (log exp)
variable [NeZero m] [NeZero d]

theorem dual (A : Family m d) (pr : ∀ i j, 0 < r i j) (q : Bool) :
    IsGreatest (objective q A r '' simplex k) (logRate (radius q (extend A r))) := by
  have u : ∀ θ ∈ simplex k, objective q A r θ ≤ logRate (radius q (extend A r)) := by
    intro θ h
    by_contra! lt
    obtain ⟨t,l,b⟩ := EReal.exists_between_coe_real lt
    exact b.not_ge (wins_of_small pr h ((logRate_lt (radius_nn _ _)).mp l)).le
  refine ⟨?_,?_⟩
  · by_cases e : radius q (extend A r) = 0
    · have h : vertex k ∈ simplex k := by simp [vertex,simplex]
      exact ⟨_,h,le_antisymm (u _ h) (by simp [logRate,e])⟩
    have p := (radius_nn _ _).lt_of_ne (Ne.symm e)
    by_contra h
    have lt (θ) (hθ : θ ∈ simplex k) :
        objective q A r θ < (log (radius q (extend A r)) : EReal) := by
      rw [← show logRate (radius q (extend A r)) = _ from ite_eq_right e]
      exact (u θ hθ).lt_of_ne fun v => h ⟨θ,hθ,v⟩
    obtain ⟨s,l,C,b⟩ := finite lt
    have absurd := succeed pr b l
    rw [Real.exp_log p] at absurd
    exact (lt_irrefl _ absurd)
  rintro _ ⟨θ,h,rfl⟩
  exact u θ h

theorem scalar_equality (pr : ∀ i j, 0 < r i j)
    (e : ∀ c, F (scale A c) = L (scale A c)) :
    F (extend A r) = L (extend A r) := by
  have h : objective true A r = objective false A r := by
    ext1 θ
    simp only [objective,radius,ite_true,Bool.false_eq_true,ite_false,e]
  have b := dual A pr true
  rw [h] at b
  exact logRate_inj (F_nn _) (L_nn _) (b.unique (dual A pr false))

end Block

theorem prove_blockDual :
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
      ∀ feedback : Bool, IsGreatest (objective feedback A r '' simplex k)
        (logRate (radius feedback (extend A r))) := by
  intro m d k hm hd _ A r pr q
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact Block.dual A pr q

theorem prove_scalarEquality :
  ∀ (m d k : ℕ), 0 < m → 0 < d → 0 < k →
    ∀ (A : Family m d) (r : Fin m → Fin k → ℝ), (∀ i j, 0 < r i j) →
    (∀ c, F (scale A c) = L (scale A c)) → F (extend A r) = L (extend A r) := by
  intro m d k hm hd _ A r pr h
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact Block.scalar_equality pr h

end FeedbackProof
end
