module

public import FeedbackRates.Proofs.ClockBoundary

/-!
# Uniform low rank with exponentially small error for the cyclic clock defect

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

variable [Fintype ι] [Fintype κ]

def small (M : Matrix ι κ ℂ) (n : ℕ) (Y : ℝ) :=
  ∃ X : Matrix ι κ ℂ, X.rank ≤ n ∧ ∀ i j, ‖M i j - X i j‖ ≤ Y

omit [Fintype ι] in
theorem small.map {τ υ : Type} [Fintype υ] {M : Matrix ι κ ℂ} (h : small M n Y)
    (f : τ → ι) (g : υ → κ) : small (M.submatrix f g) n Y := by
  obtain ⟨X,a,b⟩ := h
  exact ⟨X.submatrix f g,(X.rank_submatrix_le f g).trans a,fun _ _ => b _ _⟩

theorem local_small {M X : Matrix ι κ ℂ} {s : Finset ι}
    (hY : 0 ≤ Y) (q : X.rank ≤ k) (h : ∀ i ∉ s, ∀ j, ‖M i j-X i j‖ ≤ Y) :
    small M (k+s.card) Y := by
  classical
  let E := Matrix.of fun i j => if i ∈ s then M i j - X i j else 0
  have e : E.rank ≤ s.card := rows_rank (fun i a j => by simp [E,a])
  refine ⟨X+E,(rank_sum _ _).trans (Nat.add_le_add q e),fun i j => ?_⟩
  by_cases a : i ∈ s
  · simpa [E,a] using hY
  simpa [E,a] using h _ a j

omit [Fintype ι] in
theorem small.mono {M : Matrix ι κ ℂ} (h : small M n Y) (v : n ≤ m) (b : Y ≤ B) :
    small M m B := by
  obtain ⟨X,a,e⟩ := h
  exact ⟨X,a.trans v,fun i j => (e _ _).trans b⟩

def difference (M : Matrix ι κ ℂ) (f : ι → ℂ) (g : κ → ℂ) :=
  Matrix.of fun i j => M i j * (g j - f i)

theorem difference_eq [DecidableEq ι] [DecidableEq κ] (M : Matrix ι κ ℂ) (f : ι → ℂ) (g : κ → ℂ) :
    difference M f g = M * diagonal g - diagonal f * M := by
  ext i j
  rw [difference,of_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  ring

def clock (n : ℕ) (x : ℝ) :=
  difference (carrier n x) (fun i => (i.val:ℂ)) (fun j => j.val + (x:ℂ)/theta)

def expense (n k : ℕ) (δ : ℝ) := k+2*⌈δ*n⌉₊

theorem clock_bound (a : 0 < δ) (b : δ ≤ 1) :
    ∃ σ B : ℝ, 0 < σ ∧ 0 ≤ B ∧ ∀ x : ℝ, x ≠ 0 → ∀ n : ℕ, 0 < n →
      |x| ≤ δ/2*‖theta‖*n → ∀ k : ℕ, small (clock n x) (expense n k δ)
        (‖((exp x:ℂ)-1)/theta‖ * B * exp (-(σ*k))) := by
  obtain ⟨p,q⟩ := radius_bounds a b
  obtain ⟨σ,B,h,v,f⟩ := taylor_uniform p q
  refine ⟨σ,B,h,v,fun x y n t w k => ?_⟩
  let A := ((exp x:ℂ)-1)/theta
  let X : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => partialSum k (angle x i j)
  have r : X.rank ≤ k := by
    have e : X = Matrix.of fun i j =>
        partialSum k (((x:ℂ)-theta*i.val)/n + theta*j.val/n) := by
      ext i j
      simp only [X,of_apply,angle]
      congr 1
      ring
    rw [e]
    exact polynomial_rank (fun i : Fin n => ((x:ℂ)-theta*i.val)/n) (fun j : Fin n => theta*j.val/n) k
  refine small.mono (local_small (M:=clock n x) (s:=boundary n δ) (X:=A • X)
    (Y:=‖A‖ * B * exp (-(σ*k))) (by positivity) ((scale_le _ _).trans r) ?_)
    (Nat.add_le_add_left (count n δ) k) le_rfl
  intro i hi j
  rw [clock,difference,of_apply,carrier_entry t y,Matrix.smul_apply,smul_eq_mul,
    show ((exp x:ℂ)-1)/theta = A from rfl,← mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (f k _ (inside t w j hi)) (norm_nonneg _)

end Clock

end Kummer
end FeedbackProof
end
