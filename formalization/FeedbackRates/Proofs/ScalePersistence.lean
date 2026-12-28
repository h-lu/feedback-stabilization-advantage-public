module

public import FeedbackRates.Proofs.ScaleGood

/-!
# Uniform polynomial separation on an unbounded sequence of levels

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Level
variable {s t : Level} {C : ℝ}

theorem Critical.bound (h : Critical C s x p) (b : 1 ≤ C) :
    |aeval x p| < exp (-s.height) := by
  refine h.small.trans_le (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have n := s.nonneg.trans s.larger
  have a : 1 ≤ (p.natDegree:ℝ) := by exact_mod_cast h.positive
  unfold limit
  apply le_trans _ (le_mul_of_one_le_left _ b)
  · have j := le_mul_of_one_le_right n a
    linarith only [j,n,mul_nonneg s.nonneg (height_nonneg h.irreducible.ne_zero)]
  · exact add_nonneg (mul_nonneg s.nonneg (height_nonneg h.irreducible.ne_zero)) (by positivity)

variable {r : ℕ → Level}

def adjacent (C : ℝ) (r : ℕ → Level) (n : ℕ) :=
  dominated C (r n) (r (n+1)) ∧ dominated C (r (n+1)) (r n)

theorem persistent (b : ∀ j ≥ n, adjacent C r j ∧ ¬ good C (r j) x)
    (h : Critical C (r n) x p) (m : ℕ) (nm : n ≤ m) :
    ∃ q, Critical C (r m) x q ∧ Associated p q := by
  induction m, nm using Nat.le_induction with
  | base => exact ⟨p,h,Associated.refl _⟩
  | succ j nj ih =>
    obtain ⟨a,u,e⟩ := ih
    obtain ⟨v,w⟩ := (b j nj).1
    obtain ⟨q,g⟩ := not_forall_not.mp (b (j+1) (by omega)).2
    exact ⟨q,g,e.trans (u.next g v w)⟩

theorem unbounded (k : Transcendental ℚ x) (b : 1 ≤ C)
    (h : Tendsto (fun n => (r n).height) atTop atTop)
    (a : ∀ᶠ n in atTop, adjacent C r n) : ∃ᶠ n in atTop, good C (r n) x := by
  by_contra g
  obtain ⟨n,y⟩ := eventually_atTop.mp (a.and (not_frequently.mp g))
  obtain ⟨p,e⟩ := not_forall_not.mp (y n le_rfl).2
  have i : Transcendental ℤ x := k.restrictScalars (algebraMap ℤ ℚ).injective_int
  have w : aeval x p ≠ 0 :=
    fun z => e.irreducible.ne_zero (transcendental_iff_injective.mp i (z.trans (map_zero _).symm))
  obtain ⟨m,v,l⟩ := ((eventually_ge_atTop n).and (h.eventually_gt_atTop
    (-log |aeval x p|))).exists
  obtain ⟨q,u,f⟩ := persistent y e m v
  have j := u.bound b
  rw [← associated_value x f,← Real.log_lt_iff_lt_exp (abs_pos.mpr w)] at j
  change -log |aeval x p| < (r m).height at l
  linarith

end Level

end Spectrum
end LogMatrix
end FeedbackProof
end
