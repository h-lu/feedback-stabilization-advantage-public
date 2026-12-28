module

public import FeedbackRates.Proofs.HilbertTransport

/-!
# A common translated embedding gives the opposite rank bound for every marking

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

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


variable {H : Subgroup G}

def high (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (B : ℝ) :=
  ∀ k, small M k (exp (-(B*n))) → n ≤ k + allowance n m

theorem high.rank {M : Matrix (Fin n) (Fin n) ℂ} (l : high M m B) :
    n ≤ M.rank + allowance n m := l _ ⟨_,le_rfl,fun _ _ => by rw [sub_self,norm_zero]; positivity⟩

theorem all_high (q : Shape ι) [Fintype ι] (v : Clock.covers q)
    (p : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t) (e : q.quad t = 0)
    (m : ℕ) (b : 0 < B) [H.FiniteIndex] :
    ∀ᶠ n : ℕ in atTop, ∀ {r : ι → A}, marked n t r →
      ∃ τ ∈ H, ∀ g : G, high (conjugate (discrepancy q n r g g) τ) m B := by
  obtain ⟨D,d,w⟩ := stable p u H
  obtain ⟨δ,l,y⟩ := high_near q v p u e m b
  have j : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [y,eventually_gt_atTop 0,(j.const_mul_atTop l).eventually
    (eventually_ge_atTop (2*(D:ℝ)))] with n z a x
  intro r h
  let s (_ : ι) := D*1
  have v : band n δ (twiceShift s) := by
    intro i
    simpa [twiceShift,s] using x
  have f : twiceShift s ≠ 0 := by
    intro g
    have j := congrFun g q.a
    simp [twiceShift,s,d.ne'] at j
  obtain ⟨τ,k,j⟩ := translated_all q a h s (w a h (fun _ => 1))
  refine ⟨τ,k,fun g => ?_⟩
  obtain ⟨g',f',c,b⟩ := j g
  rw [b]
  exact z h v c f

theorem all_low (q : Shape ι) [Fintype ι] (e : q.quad t = 0) (m : ℕ) (b : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ {r : ι → A}, marked n t r → ∀ g : G,
      small (measured q n r g g) (allowance n m) (exp (-(B*n))) := by
  filter_upwards [self q t m b] with n y
  intro r a g
  simpa only [e,Complex.ofReal_zero,mul_zero,scalarMatrix,Matrix.diagonal_zero,sub_zero]
    using y a g

theorem all_large (q : Shape ι) [Fintype ι] (e : q.quad t ≠ 0) (m : ℕ) (b : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ {r : ι → A}, marked n t r → ∀ g : G,
      high (measured q n r g g) m B := by
  have d : 0 < ‖(4:ℂ) * q.quad t‖ :=
    norm_pos_iff.mpr (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr e))
  filter_upwards [self q t m b,(decay b 2 1).eventually_lt_const d] with n y l
  intro r a g k p
  exact split_lower (Real.exp_pos _).le (Real.exp_pos _).le (y a g) p
    (fun _ => by rw [pow_one] at l; linarith)

end Hilbert
end Kummer
end FeedbackProof
end
