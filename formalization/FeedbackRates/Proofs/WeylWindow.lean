module

public import FeedbackRates.Proofs.WeylCommutator

/-!
# A uniform rank estimate on a linearly growing interval of branch indices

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

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

def observedAt (n : ℕ) (z w s : A) (g : G) := conjugate (commute n z w s) g

def rangeEstimate (n m : ℕ) (δ σ : ℝ) :=
  ∀ {g : G} {z w s : A} {u v : ℂ}, included g z = primitive n →
    included g w = mark n u → included g s = mark n v →
    ‖u‖ ≤ δ*n → ‖v‖ ≤ δ*n →
    small (observedAt n z w s g - scalarMatrix n (center n u v))
      (allowance n m) (exp (-(σ*n)))

theorem stretch (m : ℕ) :
    ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧ ∀ᶠ n : ℕ in atTop, rangeEstimate n m δ σ := by
  have s := (step_bounds m).1
  obtain ⟨σ,B,l,e,f⟩ := estimate s (step_bounds m).2
  let ε := step m/2*‖theta‖
  have p : 0 < ε := by
    have h := norm_pos_iff.mpr theta_ne
    unfold ε
    positivity
  let δ := min ε (σ*step m/10)
  have d : 0 < δ := lt_min p (by positivity)
  have k₀ : 0 < σ*step m/2 := by positivity
  refine ⟨δ,σ*step m/2/2,d,half_pos k₀,?_⟩
  filter_upwards [eventually_gt_atTop 0,absorb k₀ B 2,fits m] with n np u a
  intro g z w s' x y v b c i j
  have h : ‖x‖ ≤ ε*n :=
    i.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))
  let k := ⌈step m*n⌉₊
  have q : step m*n ≤ (k:ℝ) := Nat.le_ceil _
  refine (read np v b c (f n np x h y k)).mono
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans a) (le_trans ?_ u)
  have t : δ*n ≤ σ*step m/10*n :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)
  have r : ‖y‖ + (‖x‖ + (‖x‖+2*‖y‖-σ*k)) ≤ -(σ*step m/2*n) := by
    linarith only [i,j,t,mul_le_mul_of_nonneg_left q l.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr r)
    (by positivity : 0 ≤ B*(n:ℝ)^2))
  rw [Real.exp_add,Real.exp_add]
  exact le_of_eq (by ring)

theorem two_shifts (m : ℕ) :
    ∃ δ σ : ℝ, 0 < δ ∧ 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {g : G} {z : A} {r : ι → A} {u : ι → ℂ}, included g z = primitive n →
      (∀ i, included g (r i) = mark n (u i)) → (∀ i, ‖u i‖ ≤ δ*n) →
      ∀ q : Shape ι, small
        (observedAt n z (r q.a) (r q.b) g - observedAt n z (r q.c) (r q.d) g -
          scalarMatrix n (center n (u q.a) (u q.b)-center n (u q.c) (u q.d)))
        (allowance n m) (exp (-(σ*n))) := by
  obtain ⟨δ,σ,p,l,f⟩ := stretch (2*m+1)
  refine ⟨δ,σ/2,p,half_pos l,?_⟩
  filter_upwards [f,absorb l 2 0] with n h e
  intro g z r u b d a q
  have j := (h b (d q.a) (d q.b) (a _) (a _)).sub (h b (d q.c) (d q.d) (a _) (a _))
  rw [sub_sub_sub_comm,scalarMatrix,scalarMatrix,Matrix.diagonal_sub] at j
  refine j.mono ?_ ?_
  · have v := allowance_le n (2*m+1)
    rw [show allowance n m = n/(m+1) from rfl,Nat.le_div_iff_mul_le (by omega : 0 < m+1)]
    apply le_trans _ v
    exact le_of_eq (by ring)
  simpa only [pow_zero,mul_one,two_mul] using e

end Weyl

end Clock

end Kummer
end FeedbackProof
end
