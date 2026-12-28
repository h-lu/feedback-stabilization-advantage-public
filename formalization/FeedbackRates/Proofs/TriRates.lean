module

public import FeedbackRates.Proofs.RoofMin

/-!
# The rate formula and cases forcing equality for triangular families

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Tri
open Real (exp log)
variable {A : Family m d} {B : Family 2 d} {p q x t s u : ℝ} {a b j : Fin d} {w v : Word m}

theorem equality [NeZero d] (r : regular B) (h : upper B)
    (b : optimum B 0 ∨ optimum B 1 ∨ (∃ p q, optimum B p ∧ optimum B q ∧ p ≠ q) ∨
      (∃ p j, optimum B p ∧ line B j p = roof B p ∧ line B j 0 = line B j 1)) :
    F B = L B := by
  apply (F_le_L B).eq_or_lt.resolve_right
  intro g
  rcases b with o|o|⟨p,q,x,y,z⟩|⟨p,j,o,x,y⟩
  · exact (strict r h g o).1.1.false
  · exact (strict r h g o).1.2.false
  · exact z ((strict r h g y).2.1 p x)
  exact (strict r h g o).2.2 j x y

end Tri

theorem prove_triangularRates :
  (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d, regular A → upper A →
    IsLeast ((fun p => sSup (Set.range (diagCost A p))) '' frequencies m) (Real.log (L A))) ∧
  (∀ d : ℕ, 0 < d → ∀ A : Family 2 d, regular A → upper A →
    IsLeast (roof A '' Icc (0 : ℝ) 1) (Real.log (L A)) ∧
    (∀ j, min (line A j 0) (line A j 1) ≤ Real.log (F A)) ∧
    (optimum A 0 ∨ optimum A 1 ∨ (∃ p q, optimum A p ∧ optimum A q ∧ p ≠ q) ∨
      (∃ p j, optimum A p ∧ line A j p = roof A p ∧ line A j 0 = line A j 1) → F A = L A)) := by
  constructor
  · intro m d hm hd A r h
    let : NeZero m := ⟨hm.ne'⟩
    let : NeZero d := ⟨hd.ne'⟩
    exact Tri.formula r h
  intro d hd A r h
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨Tri.pair r h,Tri.logF r h,Tri.equality r h⟩

end FeedbackProof
end
