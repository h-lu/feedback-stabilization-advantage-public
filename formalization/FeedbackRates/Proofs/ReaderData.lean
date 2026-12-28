module

public import FeedbackRates.Proofs.ReaderAction
public import FeedbackRates.Proofs.FixedRecords

/-!
# Exact entries and injectivity of the compiled modes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

open Eff
variable [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J]
  {X : Type} [Primcodable X]

theorem exact_play {A : X → I → Mat d} (a : ∀ i j k, Exact fun x => A x i j k)
    (v : List I) (j k : Fin d) : Exact fun x => play (A x) v j k := by
  induction v generalizing j k with
  | nil =>
    by_cases e : j = k <;> simp [play,Matrix.one_apply,e] <;> first | exact Exact.one | exact Exact.zero
  | cons i v ih =>
    simp only [play,Matrix.mul_apply]
    suffices ∀ s : Finset (Fin d), Exact (fun x => ∑ b ∈ s, play (A x) v j b * A x i b k) from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (Exact.zero (X := X))
    | @insert b s e g =>
      simp only [Finset.sum_insert e]
      exact ((ih j b).mul (a i b k)).add g

namespace Reader

variable (U : Reader m S I) (r : J → ℝ)

theorem lift_exact {A : X → J → I → Mat d}
    (a : ∀ j i u v, Exact fun x => A x j i u v)
    (b : ∀ j, ∃ q : ℚ, r j = q) :
    fixedEntries (fun x => U.lift r (A x)) := by
  intro i u v
  obtain ⟨⟨s,j,h⟩,rfl⟩ := (index S J d).surjective u
  obtain ⟨⟨t,k,l⟩,rfl⟩ := (index S J d).surjective v
  simp only [coeff]
  by_cases e : s = U.step t i ∧ j = k
  · simp only [ite_eq_left e]
    exact (Exact.constant (b _)).mul (exact_play (A := fun x => A x k) (a k) _ _ _)
  simp only [ite_eq_right e]
  exact Exact.zero

variable [NeZero m]

theorem lift_fixed (a : U.Good l) (A B : J → I → Mat d) {i : Fin m} (h : i ≠ 0) :
    U.lift r A i = U.lift r B i := by
  ext u v
  obtain ⟨⟨s,j,b⟩,rfl⟩ := (index S J d).surjective u
  obtain ⟨⟨t,k,c⟩,rfl⟩ := (index S J d).surjective v
  rw [coeff,coeff,a.last t i h,play,play]

theorem lift_inj [Nonempty J] [NeZero d] (a : U.Good l) (A : J → I → Mat d)
    (b : ∀ j, 0 < r j) : Function.Injective (U.lift r A) := by
  intro i k e
  apply a.injective
  by_contra n
  let j := Classical.arbitrary J
  have g := congrArg (fun M : Mat (size S J d) =>
    M (index S J d (U.step U.root i,j,0)) (index S J d (U.root,j,0))) e
  simp [coeff,a.quiet,play,n,(b j).ne'] at g

end Reader

end Stack
end FeedbackProof
end
