module

public import FeedbackRates.Proofs.FiberRadicals

/-!
# The displaced Hilbert kernel as a lift of a logarithm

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


def reading (n : ℕ) (z u : ℂ) : Sq ℂ n := kernel n z + scalarMatrix n u

theorem reading_bound (p : 0 < n) (a : ‖z‖ = 1) (b : ‖u‖ ≤ n) :
    limitOn (reading n z u) (exp (2*n)) := by
  intro i j
  rw [reading,Matrix.add_apply]
  apply le_trans (norm_add_le _ _)
  have w : ‖scalarMatrix n u i j‖ ≤ n := by
    by_cases e : i = j
    · simpa [scalarMatrix,e]
    simp [scalarMatrix,e]
  have h : ‖kernel n z i j‖ ≤ n := by
    rw [kernel,of_apply,norm_mul,norm_div (z^_),norm_pow,norm_pow,a,one_pow,one_pow,
      div_one,mul_one]
    exact ratio_bound _ _ _
  refine le_trans (add_le_add h w) ?_
  rw [two_mul,Real.exp_add,← two_mul]
  exact mul_le_mul (one_extra p) (exp_covers _) (by positivity) (by positivity)

theorem reading_near (b : 0 < B) (e : 0 < ε) :
    ∃ σ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ z u : ℂ, ‖z‖ = 1 → exp σ * (2 * ‖u‖) ≤ n →
      atCost B ε (kernel n (z*Complex.exp (u/n)) - reading n z u) := by
  let σ := (B+2)/(ε/2)
  have s : 0 < σ := by unfold σ; positivity
  refine ⟨σ,?_⟩
  filter_upwards [eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(ε/2)))] with n p h
  intro z u y f
  let k := ⌈ε/2*n⌉₊
  have t : (k:ℝ) ≤ ε*n := by
    have a := Nat.ceil_lt_add_one (show 0 ≤ ε/2*n by positivity)
    have w := (div_le_iff₀ (by positivity)).mp h
    unfold k
    linarith only [a,w]
  have d : (B+2)*n ≤ σ*k := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.le_ceil (ε/2*n)) s.le)
    unfold σ
    exact le_of_eq (by field_simp)
  exact ⟨k,t,by rw [reading,← sub_sub]; exact accuracy p s.le u f d y⟩

def slowly (x : ∀ _ : ℕ, Ω → ℂ) :=
  ∀ σ : ℝ, ∀ᶠ n : ℕ in atTop, ∀ ω, exp σ * (2 * ‖x n ω‖) ≤ n

theorem slowly.fixed (u : ℂ) : slowly (fun _ (_ : Ω) => u) := by
  intro σ
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp σ * (2*‖u‖)))] with n h
  exact fun _ => h

theorem read_lift {Z : Data} {a : ∀ _ : ℕ, Ω → G} {x z : ∀ _ : ℕ, Ω → ℂ}
    (c : priced Z) (l : slowly x)
    (h : ∀ᶠ n : ℕ in atTop, ∀ ω, ‖z n ω‖ = 1 ∧
      conjugate (Z n) (a n ω) = kernel n (z n ω * Complex.exp (x n ω / n))) :
    Lift a Z (fun n ω => reading n (z n ω) (x n ω)) := by
  refine ⟨c,⟨2,by norm_num,?_⟩,?_⟩
  · filter_upwards [eventually_gt_atTop 0,l 0,h] with n p d v
    intro ω
    have e := d ω
    rw [Real.exp_zero,one_mul] at e
    exact reading_bound p (v ω).1 (by linarith only [e,norm_nonneg (x n ω)])
  intro B b ε e
  obtain ⟨σ,s⟩ := reading_near b e
  filter_upwards [s,l σ,h] with n p d v
  intro ω
  simp only [Pi.sub_apply,observed,(v ω).2]
  exact p _ _ (v ω).1 (d ω)

def usual (R : ℕ → ι → A) (t : ι → ℝ) (i : ι) : Family G :=
  fun n g => reading n (angle R i n g) (t i)

theorem main_lift [Fintype ι] (a : ∀ i, rationalExp (t i)) (v : markedAll t R) (i : ι) :
    Lift ordinary (datum R i) (usual R t i) := by
  apply read_lift (datum_priced a v i) (slowly.fixed _)
  filter_upwards [eventually_gt_atTop 0] with n p
  intro g
  exact ⟨angle_unit v p g i,by rw [ordinary,datum,algebraic,angle_read v p]⟩

end Transfer
end Kummer
end FeedbackProof
end
