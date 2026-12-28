module

public import FeedbackRates.Proofs.ConeIndex

/-!
# The jump of consecutive supporting lines and its finite telescoping sum

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

/-- The normalizing factor is nonzero also at the repeated diagonal r = 1. -/
def jump (a r s : ℝ) := Mech.slope a r s 0 * (r-a) / r

def wt0 (r s : ℝ) (i : Point) := s^i.1 * r^i.2
def multiplier (a b : ℝ) (i : Point) := (b^i.1)⁻¹ / a^i.2
def atom (a b r s : ℝ) (i : Point) := wt0 r s i * (multiplier a b i - 1)

def anchored (a b r s σ : ℝ) (A : Beam) (n : ℕ) :=
  s^n * Mech.piece a r s (A.index σ n) ((b^n)⁻¹)

def strip (a b r s σ : ℝ) (A : Beam) (i : Point) : ℝ := by
  classical
  exact if wedge (nu a b) σ A i then σ * atom a b r s i else 0

theorem strip_none (l : ¬ wedge (nu a b) σ A i) : strip a b r s σ A i = 0 := by
  simp [strip,l]

variable (h : seriesData a b r s)
include h

theorem jump_ne : jump a r s ≠ 0 := by
  have w : Mech.slope a r s 0 ≠ 0 := by
    rcases le_or_gt 1 r with v|v
    · exact (Mech.slope_pos h v _).ne'
    exact (Mech.slope_neg h v _).ne
  exact div_ne_zero (mul_ne_zero w (sub_ne_zero.mpr h.ra)) h.pr.ne'

theorem slope_change (k : ℕ) :
    Mech.slope a r s k = Mech.slope a r s 0 * r^k / a^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Mech.next h,ih,pow_succ,pow_succ]
    ring

theorem jump_one (n k : ℕ) :
    jump a r s * atom a b r s (n,k+1) =
      s^n * Mech.piece a r s (k+1) ((b^n)⁻¹) - s^n * Mech.piece a r s k ((b^n)⁻¹) := by
  rw [← mul_sub,Mech.bridge h,Mech.next h,slope_change h]
  have := h.pa
  have := h.pr
  simp only [jump,atom,wt0,multiplier,pow_succ]
  field_simp

theorem telescope (n : ℕ) (l : p ≤ q) :
    ∑ k ∈ Finset.Ioc p q, jump a r s * atom a b r s (n,k) =
      s^n * Mech.piece a r s q ((b^n)⁻¹) - s^n * Mech.piece a r s p ((b^n)⁻¹) := by
  rw [← Finset.Ico_add_one_add_one_eq_Ioc,← Finset.sum_Ico_add']
  simp only [jump_one h]
  exact Finset.sum_Ico_sub (fun k => s^n * Mech.piece a r s k ((b^n)⁻¹)) l

theorem row (u : Irrational (nu a b)) (f : Frame (nu a b) σ A B) (g : 0 < n) :
    ∑' k, jump a r s * strip a b r s σ A (n,k) =
      s^n * atKnot a b r s n - anchored a b r s σ A n := by
  classical
  rw [Mech.at_piece h,anchored]
  rcases f.sign with e|e
  · obtain ⟨l,t⟩ := f.lower h.freq u g e
    rw [← telescope h n l,tsum_eq_sum (s := Finset.Ioc (A.index σ n) ⌊(n:ℝ)*nu a b⌋₊)]
    · apply Finset.sum_congr rfl
      intro k m
      rw [strip,ite_eq_left ((t k).mpr m),e,one_mul]
    intro k m
    rw [strip_none (mt (t k).mp m),mul_zero]
  obtain ⟨l,t⟩ := f.upper h.freq g e
  rw [← neg_sub,← telescope h n l,← Finset.sum_neg_distrib,
    tsum_eq_sum (s := Finset.Ioc ⌊(n:ℝ)*nu a b⌋₊ (A.index σ n))]
  · apply Finset.sum_congr rfl
    intro k m
    rw [strip,ite_eq_left ((t k).mpr m),e,neg_one_mul,mul_neg]
  intro k m
  rw [strip_none (mt (t k).mp m),mul_zero]

end Cone
end FeedbackProof
end
