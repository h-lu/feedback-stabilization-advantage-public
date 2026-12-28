module

public import FeedbackRates.Proofs.SixGapSlope

/-!
# All four directions of a logarithm matrix

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

open LogMatrix.Patch.Contact.Divided
open Eff LogTest
variable {Q : Query} {f : Query → ℕ} {i j : Fin 4}
variable {i₀ i₁ i₂ i₃ : Fin 4} {w : ℝ}

def directed (N : ℕ) (x u y v : ℝ) :=
  solo N x u ∧ plane N x u y v

def restricted (N : ℕ) (Q : Query) :=
  let t := Patch.table Q
  directed N (t 0) (t 1) (t 2) (t 3) ∧ directed N (t 2) (t 3) (t 0) (t 1) ∧
  directed N (t 0) (t 2) (t 1) (t 3) ∧ directed N (t 1) (t 3) (t 0) (t 2)

theorem direction (h : queryData Q) (b : Refined.amount Q ≤ N)
    (d : Patch.table Q i₀ * Patch.table Q i₃ ≠ Patch.table Q i₂ * Patch.table Q i₁)
    (e : |Patch.table Q i₀ * Patch.table Q i₃ - Patch.table Q i₂ * Patch.table Q i₁| ≤
      exp (-(2*N))*margin N N N) :
    directed N (Patch.table Q i₀) (Patch.table Q i₁) (Patch.table Q i₂) (Patch.table Q i₃) := by
  have t : 1 ≤ N := le_trans (by decide) ((Refined.small_number Q).trans b)
  have n : Patch.table Q i₀ ≠ 0 := (Real.log_pos (base_lower h _)).ne'
  have s := miss h b d e
  rw [mul_comm (Patch.table Q i₂)] at d e
  have k := miss h b d e
  rw [mul_comm (Patch.table Q i₁)] at e
  exact ⟨s,plane_of_miss t n (entry h b _) (entry h b _) (entry h b _) (entry h b _)
    s.1 k.1 (tilt n (entry h b _) e)⟩

theorem all_four (h : queryData Q) (b : Refined.amount Q ≤ N)
    (d : ¬coincident Q) (e : |Refined.discrepancy Q| ≤ cut N) : restricted N Q := by
  let t := Patch.table Q
  have k (i) : t i ≠ 0 := (Real.log_pos (base_lower h i)).ne'
  have n : t 0 * t 3 ≠ t 2 * t 1 := by
    intro r
    apply d
    change t 1 / t 0 = t 3 / t 2
    exact (div_eq_div_iff (k 0) (k 2)).mpr (by rw [mul_comm,mul_comm (t 3),r])
  have j : 1 ≤ N := le_trans (by decide) ((Refined.small_number Q).trans b)
  have a := crossing (k 0) (k 2) (entry h b 0) (entry h b 2) j
    (show |t 1/t 0-t 3/t 2| ≤ cut N from e)
  refine ⟨direction h b n a,direction h b n.symm (by rw [abs_sub_comm]; exact a),?_,?_⟩
  · apply direction h b
    · rwa [mul_comm (Patch.table Q 1)]
    rwa [mul_comm (Patch.table Q 1)]
  apply direction h b
  · rw [mul_comm (Patch.table Q 1)]
    exact n.symm
  rw [mul_comm (Patch.table Q 1),abs_sub_comm]
  exact a

end Torus.SixGap
end FeedbackProof
end
