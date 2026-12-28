module

public import FeedbackRates.Proofs.FiberTransport

/-!
# A scalar observation forces high rank on most labels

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

namespace Transfer
open Matrix Estimate Clock
variable {Ω : Type} {B Y K δ ε : ℝ}

open Hilbert
variable {t : ι → ℝ} {R : ℕ → ι → A} {z u : ℂ}

variable {W : ℕ → ℝ} {s : ι → ℤ}

def largeRank (K ε : ℝ) (M : Sq ℂ n) :=
  ∀ s : ℝ, atCost K s M → 1 ≤ s+ε

theorem largeRank.lower {M : Sq ℂ n} (p : 0 < n) (h : largeRank K ε M)
    (a : small M k (exp (-(K*n)))) : (1-ε)*n ≤ (k:ℝ) := by
  have b : (0:ℝ) < n := by positivity
  have j := h ((k:ℝ)/n) ⟨k,(div_mul_cancel₀ _ b.ne').ge,a⟩
  linarith only [ (le_div_iff₀ b).mp (show 1-ε ≤ (k:ℝ)/n by linarith only [j]) ]

theorem largeRank.of_scalar {M : Sq ℂ n} (p : 0 < n) (v : n*exp (-(1*n)) < ‖u‖)
    (h : dominates K 1 ε M (scalarMatrix n u)) :
    largeRank K ε M := by
  intro s e
  obtain ⟨k,b,c⟩ := h s e
  have j := Clock.small.detect (by positivity) c (fun _ => v)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < n by positivity)
  rw [one_mul]
  exact (Nat.cast_le.mpr j).trans b

theorem visible (v : u ≠ 0) :
    ∀ᶠ n : ℕ in atTop, n*exp (-(1*n)) < ‖u‖ := by
  have w := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (gt_mem_nhds (norm_pos_iff.mpr v))
  simpa using w

variable [Fintype ι] [DecidableEq ι] {P : Expr ι}

theorem generic_lower (a : ∀ i, rationalExp (t i)) (k : LinearIndependent ℚ t)
    (d : P.ready admissible) (y : 0 < δ) (e : 0 < ε) (z : u ≠ 0)
    (w : ∀ n [NeZero n] (g : G), evaluate n g t 0 s P = scalarMatrix n u) :
    ∃ D : ℕ, 0 < D ∧ ∃ K : ℝ, 0 < K ∧
      ∀ᶠ n : ℕ in atTop, D.Coprime n →
        ∃ g : G, Most δ (fun h : ι → Fin n => largeRank K ε (evaluate n g t h 0 P)) := by
  let L := ∑ i, |(s i:ℝ)|
  obtain ⟨D,b,K,h,q⟩ := transport (H:=⊤) (1 : G) a k
    (P:=fun _ : Unit => P) (fun _ => d) y e (narrow.fixed L)
  refine ⟨D,b,K,h,?_⟩
  filter_upwards [eventually_gt_atTop 0,visible z,q 1 (by norm_num)] with n p v j
  intro c
  obtain ⟨g,_,f⟩ := j c
  let : NeZero n := ⟨p.ne'⟩
  refine ⟨g,f.mono fun l r => ?_⟩
  have m : fits (fun _ => L) n s := fun i =>
    Finset.single_le_sum (f:=fun j => |(s j:ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have b := r () 0 s m
  rw [w] at b
  exact largeRank.of_scalar p v b

end Transfer
end Kummer
end FeedbackProof
end
