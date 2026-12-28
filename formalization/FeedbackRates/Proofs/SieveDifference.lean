module

public import FeedbackRates.Proofs.ClockFamily

/-!
# Difference quotients at the lifted clock coordinates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}


/-- The quotient is used at a whole finite family of centers at once. -/
def divided (f : ℂ[X]) (y : ℂ) := (f - C (f.eval y)) /ₘ (X - C y)

theorem factor (f : ℂ[X]) (x y : ℂ) :
    f.eval x - f.eval y = (x-y)*(divided f y).eval x := by
  have e : f - C (f.eval y) = (X-C y) * divided f y := by
    conv_lhs => rw [← modByMonic_add_div (f-C (f.eval y)) (X-C y),
      (modByMonic_eq_zero_iff_dvd (monic_X_sub_C y)).mpr X_sub_C_dvd_sub_C_eval,zero_add]
    rfl
  simpa only [eval_sub,eval_C,eval_mul,eval_X] using congrArg (eval x) e

theorem degree (f : ℂ[X]) (y : ℂ) : (divided f y).natDegree ≤ f.natDegree := by
  rw [divided,natDegree_divByMonic _ (monic_X_sub_C _)]
  apply (Nat.sub_le _ _).trans
  simp

theorem line_degree (x y : ℂ) : (C x + C y*X).natDegree ≤ 1 :=
  (natDegree_add_le ..).trans (max_le (by simp) ((natDegree_C_mul_le ..).trans (by simp)))

theorem substitute (f : ℂ[X]) (a b : ℂ) :
    (f.comp (C a + C b*X)).natDegree ≤ f.natDegree :=
  natDegree_comp_le.trans (by simpa using Nat.mul_le_mul_left f.natDegree (line_degree a b))

theorem fixed_bound (f : ℂ[X]) (B : ℝ) : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, ‖z‖ ≤ B →
    ‖f.eval z‖ ≤ R := by
  let R := ∑ i ∈ Finset.range (f.natDegree+1), ‖f.coeff i‖ * |B|^i
  refine ⟨R,Finset.sum_nonneg (by intros; positivity),fun z b => ?_⟩
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul,norm_pow]
  gcongr
  exact b.trans (le_abs_self _)

def series (k : ℕ) (a b : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range k, C (coefficient j) * (C a + C b*X)^j

theorem series_degree (k : ℕ) (a b : ℂ) : (series k a b).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_le ..).trans
    (natDegree_pow_le.trans ?_)
  exact (Nat.mul_le_mul_left _ (line_degree a b)).trans (by simpa using (Finset.mem_range.mp hj).le)

theorem series_eval (k : ℕ) (a b z : ℂ) :
    (series k a b).eval z = partialSum k (a+b*z) := by
  simp only [series,partialSum,eval_finsetSum,eval_pow,eval_add,eval_mul,eval_C,eval_X]

end Sieve
end Clock

end Kummer
end FeedbackProof
end
