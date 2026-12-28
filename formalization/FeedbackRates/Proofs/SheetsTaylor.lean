module

public import FeedbackRates.Proofs.SheetsPrice

/-!
# Vanishing on radicals from moments on the real cone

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

namespace Sheets
open LogMatrix.Patch
variable {ρ : Type} [Fintype ι] {b T U C L K : ℕ} {H B Y : ℝ}
variable {c : ι → ℤ} {w : ι → Cell} {t : Fin 4 → ℝ}

open Estimate (included)
variable {r : Fin 4 → A} {g : G}

theorem scale_cone (a : cone t) (b : ℕ) : cone (shrink t b) := by
  unfold cone shrink
  rw [div_mul_div_comm,div_mul_div_comm,show t 0 * t 3 = t 1 * t 2 from a]

theorem scale_bound (v : 0 < b) (e : Estimate.cost t B) {a : Cell}
    (s : box T a) (f : T ≤ d*b) :
    |coordinate (shrink t b) a| ≤ d*B := by
  rw [coordinate_sum]
  exact Estimate.pair_bound v e (fun i => (s i).trans f)

theorem total_charge {σ : ℝ} (u : 1 ≤ Y) (h : 0 ≤ H) (e : 0 ≤ B)
    (z : Y * (4*H+(2+exp σ)*B) < σ*K) :
    Y * (2*H+2*B) < -(2*H+exp σ*B-σ*K) := by
  have m : 0 ≤ 2*H+exp σ*B := by positivity
  linarith only [z,le_mul_of_one_le_left m u]

theorem exact_moments {σ : ℝ} (v : 0 < b) (a : marked b t r)
    (e : Estimate.cost t B) (y : ∀ i, box T (w i)) (f : T ≤ d*b)
    (num : (Fintype.card ι:ℝ) ≤ exp H) (j : ∀ i, |(c i:ℝ)| ≤ exp H)
    (h : 0 ≤ H) (s : 0 ≤ σ)
    (m : moments w (fun i => (c i:ℝ)) K)
    (p : cone t) (x : t 0 ≠ 0)
    (q : (b:ℝ)^4 * (4*H+(2+exp σ)*(d*B)) < σ*K) :
    sample w c r = 0 := by
  have z : shrink t b 0 ≠ 0 := div_ne_zero x (by positivity)
  have u := m.small (scale_cone p b) z num j (fun i => scale_bound v e (y i) f) s
  have b' : (1:ℝ) ≤ b := by exact_mod_cast v
  have k := total_charge (one_le_pow₀ b' (n:=4)) h
    (mul_nonneg (Nat.cast_nonneg d) e.1) q
  rw [← mul_assoc 2 (d:ℝ)] at k
  refine price v a e y f num j h ?_ k
  simpa only [neg_neg] using u

end Sheets
end Kummer
end FeedbackProof
end
