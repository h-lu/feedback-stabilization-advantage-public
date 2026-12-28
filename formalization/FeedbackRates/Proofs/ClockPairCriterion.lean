module

public import FeedbackRates.Proofs.ClockReading

/-!
# A criterion involving only the action on the roots of unity as an external label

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

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

variable {f τ : G} {Z W : Matrix (Fin n) (Fin n) A}

def collision (q : Shape ι) (t : ι → ℝ) :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ᶠ n : ℕ in atTop, ∃ (z : A) (r : ι → A) (g : G) (c : Fin n),
    (z:ℂ) = primitive n ∧ marked n t r ∧ faces n z g c ∧
      small (observed q n z r c g g) (allowance n 3) (exp (-(σ*n)))

theorem collision_zero (q : Shape ι) [Fintype ι] (u : ∀ i, t i ≠ 0)
    (v : collision q t) : q.quad t = 0 := by
  obtain ⟨σ,p,w⟩ := paired_estimate q u 3
  obtain ⟨ρ,a,b⟩ := v
  by_contra h
  have d : 0 < ‖q.quad (normalized (twice t))‖ := by
    rw [q.normalized_quad,double_quad]
    exact norm_pos_iff.mpr (div_ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) h)) (pow_ne_zero _ theta_ne))
  obtain ⟨n,⟨z,r,g,c,f,k,x,l⟩,m,o,s,j⟩ := (b.and_eventually (w.and
    ((eventually_gt_atTop 0).and (((decay p 1 1).eventually_lt_const (half_pos d)).and
      ((decay a 1 1).eventually_lt_const (half_pos d)))))).exists
  obtain ⟨y,v⟩ := x.labels o f k
  have e := m f k v v
  have y' (i : ι) (j : Fin n) : offset c y y (twice t) i j = normalized (twice t) i := by
    rw [offset,translated,add_sub_cancel_left]
    rfl
  simp only [y'] at e
  have r' := split_lower (Real.exp_pos _).le (Real.exp_pos _).le e l
    (fun _ => by rw [pow_one] at s j; linarith)
  have := tight o
  omega

theorem collision_iff (q : Shape ι) [Fintype ι] (v : covers q)
    (p : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t) :
    collision q t ↔ q.quad t = 0 := by
  refine ⟨collision_zero q u.ne_zero,fun e => ?_⟩
  obtain ⟨σ,a,f⟩ := resolves_of_zero q v p u e 3
  refine ⟨σ,a,Eventually.frequently ?_⟩
  filter_upwards [f,eventually_gt_atTop 0] with n h b
  obtain ⟨z,s,_⟩ := primitive_lift b
  obtain ⟨r,k⟩ := marking b p
  obtain ⟨c,l,_⟩ := label_exists b s 1
  exact ⟨z,r,1,c,s,k,l,(h s k 1 1 c l l).1 (fun _ => rfl)⟩

def separate (q : Shape ι) :=
  ∀ t : ι → ℝ, (∀ i, rationalExp (t i)) → (∀ i, 0 < t i) →
    LinearIndependent ℚ t → ¬collision q t

theorem separate_iff (q : Shape ι) [DecidableEq ι] [Fintype ι] (v : covers q) :
    separate q ↔ q.FixedValue := by
  unfold separate Shape.FixedValue
  refine forall_congr' fun t => imp_congr_right fun p => imp_congr_right fun _ =>
    imp_congr_right fun u => ?_
  exact not_congr ((collision_iff q v p u).trans (q.line_zero _).symm)

theorem chain_covers : covers chain := by intro i; fin_cases i <;> decide
theorem grid_covers : covers grid := by intro i; fin_cases i <;> decide

theorem pair_criterion : LogTest.Rigidity ↔ separate chain ∧ separate grid := by
  rw [separate_iff _ chain_covers,separate_iff _ grid_covers,rigidity_shapes]

end Clock

end Kummer
end FeedbackProof
end
