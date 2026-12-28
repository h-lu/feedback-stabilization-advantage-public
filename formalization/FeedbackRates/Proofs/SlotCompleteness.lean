module

public import FeedbackRates.Proofs.SeparatedSlots
public import FeedbackRates.Proofs.RadiusTest
public import FeedbackRates.Proofs.FixedRecords

/-!
# Transferring a halting reduction to both two-parameter promises

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable
variable {A : Family m d} {u v : Slot m d} {x y : ℕ → ℝ}

theorem parameter (b : Bool) {x : ℝ} (h : Zval x) : parameters b x := by
  cases b
  · obtain ⟨z,rfl⟩ := h
    exact ⟨z,by simp⟩
  exact h

theorem slot_param {b : Bool} (hm : 0 < m) (hd : 0 < d) (a : rational A)
    (i : ∀ e, Function.Injective (fill A u v (x e) (y e)))
    (c : ℚ) (rate : ∀ x y, L (fill A u v x y) = c)
    (r : Exact x) (s : Exact y) (z : ∀ e, parameters b (x e)) (t : ∀ e, parameters b (y e))
    (e : ∀ n, halt n ↔ F (fill A u v (x n) (y n)) < L (fill A u v (x n) (y n))) : slotComplete A u v b := by
  obtain ⟨f,cf,p⟩ := record_fixed hm hd (((Exact.fixed a).put u r).put v s)
  have h (n : ℕ) : twoSlots A u v b (f n) ∧ (halt n ↔ strict (f n)) := by
    have w : presents (fill A u v (x n) (y n)) (f n) := p n (i n)
    exact ⟨⟨_,_,z n,t n,w⟩,by
      rw [strict,(same_rates w).1,(same_rates w).2,e]⟩
  refine ⟨⟨⟨_,LinearTest.re_cut true (Computable.id (α := Input)) (const c),?_⟩,
    hard_by halt_hard cf h⟩,f,cf,h⟩
  rintro w ⟨x,y,_,_,p⟩
  change valid w ∧ F (read w) < (c:ℝ) ↔ strict w
  rw [strict,(same_rates p).2,rate,and_iff_right p.1]

theorem slot_all (hm : 0 < m) (hd : 0 < d) (a : rational A)
    (i : ∀ e, Function.Injective (fill A u v (x e) (y e)))
    (c : ℚ) (rate : ∀ x y, L (fill A u v x y) = c)
    (r : Exact x) (s : Exact y) (z : ∀ e, Zval (x e)) (t : ∀ e, Zval (y e))
    (e : ∀ n, halt n ↔ F (fill A u v (x n) (y n)) < L (fill A u v (x n) (y n)))
    (b : Bool) : slotComplete A u v b :=
  slot_param hm hd a i c rate r s (fun n => parameter _ (z n)) (fun n => parameter _ (t n)) e

theorem Exact.parameter {x : ℕ → ℝ} (h : Exact x) (n : ℕ) : parameters false (x n) := by
  obtain ⟨q,_,e⟩ := h
  exact ⟨q n,(e n).symm⟩

end Eff
end FeedbackProof
end
