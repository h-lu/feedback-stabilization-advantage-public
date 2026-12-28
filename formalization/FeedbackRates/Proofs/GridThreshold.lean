module

public import FeedbackRates.Proofs.Endpoints

/-!
# Finite grids for a promised separation

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace CutGrid

theorem threshold {a b γ f l : ℝ} (pa : 0 < a) (g : 1 < γ)
    (u : b < a * γ^(k+1)) (low : a ≤ f) (high : l ≤ b) (gap : γ*f ≤ l) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ f < a*γ^j ∧ a*γ^j ≤ l := by
  obtain ⟨n,lo,hi⟩ := exists_nat_pow_near ((one_le_div pa).mpr low) g
  rw [le_div_iff₀ pa] at lo
  rw [div_lt_iff₀ pa] at hi
  have last : a*γ^(n+1) ≤ l := by
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left lo (zero_lt_one.trans g).le,gap]
  refine ⟨n+1,Nat.succ_pos _,?_,by rwa [mul_comm],last⟩
  by_contra! lt
  exact (last.trans high).not_gt (u.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ g.le lt) pa.le))

end CutGrid

theorem prove_thresholds :
  ∀ m : ℕ, 2 ≤ m → ∀ a b γ : ℚ, 0 < a → a ≤ b → 1 < γ →
    ∀ k : ℕ, levelCount a b γ k → ∀ z, separated m a b γ z →
      ((k = 0 ∨ (m : ℚ) ≤ γ) → equal z) ∧
      (strict z ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧
        F (read z) < ↑(a * γ ^ j) ∧ ↑(a * γ ^ j) ≤ L (read z)) := by
  intro m hm a b γ pa _ g k h z hz
  obtain ⟨v,em,lo,le,hi,d⟩ := hz
  have pf : 0 < F (read z) := lt_of_lt_of_le (by exact_mod_cast pa) lo
  have gap (f : strict z) : (γ:ℝ) * F (read z) ≤ L (read z) :=
    d.resolve_left (show ¬ equal z from (show F (read z) < L (read z) from f).ne)
  have steps (f : strict z) := CutGrid.threshold (k := k) (γ := (γ:ℝ))
    (by exact_mod_cast pa) (by exact_mod_cast g) (by exact_mod_cast h.2) lo hi (gap f)
  constructor
  · intro small
    refine le.eq_or_lt.elim id (fun f => False.elim ?_)
    rcases small with e|e
    · obtain ⟨j,p,q,_⟩ := steps f
      omega
    have lt := ((prove_strictEndpoint _ _ v.1 v.2.1 (read z)).2.1 (pf.trans_le le)).2.2
      (by rwa [em])
    rw [show (z.1:ℝ) = m by exact_mod_cast em,div_lt_iff₀ pf] at lt
    exact (gap f).not_gt (lt.trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast e) pf.le))
  constructor
  · intro f
    obtain ⟨j,p,q,x,y⟩ := steps f
    exact ⟨j,p,q,by push_cast; exact x,by push_cast; exact y⟩
  rintro ⟨j,_,_,x,y⟩
  exact x.trans_le y

end FeedbackProof
end
