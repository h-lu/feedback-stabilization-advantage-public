module

public import FeedbackRates.Proofs.ClockChoice

/-!
# An exact, finite-matrix reformulation of the remaining logarithmic obstruction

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

def exceptional (q : Shape ι) (t : ι → ℝ) :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ᶠ n : ℕ in atTop, ∃ (z : A) (r : ι → A) (g : G) (c : Fin n)
    (h : ι → Fin n), (z:ℂ) = primitive n ∧ marked n t r ∧ Labels n z r g c h ∧
      small (conjugate (probe q n z r c h) g) (allowance n 3) (exp (-(σ*n)))

theorem tight (p : 0 < n) : 3*allowance n 3 < n := by
  have := allowance_le n 3
  omega

theorem criterion (q : Shape ι) [Fintype ι]
    (v : ∀ i, rationalExp (t i)) (u : ∀ i, t i ≠ 0) :
    exceptional q t ↔ q.quad t = 0 := by
  obtain ⟨σ,p,w⟩ := estimate q u 3
  constructor
  · rintro ⟨ρ,a,b⟩
    by_contra h
    have d : 0 < ‖q.quad (normalized t)‖ := by
      rw [q.normalized_quad]
      exact norm_pos_iff.mpr (div_ne_zero (Complex.ofReal_ne_zero.mpr h) (pow_ne_zero _ theta_ne))
    obtain ⟨n,⟨z,r,g,c,y,f,k,x,l⟩,m,o,s,j⟩ := (b.and_eventually (w.and
      ((eventually_gt_atTop 0).and (((decay p 1 1).eventually_lt_const (half_pos d)).and
        ((decay a 1 1).eventually_lt_const (half_pos d)))))).exists
    have e := m f k x y
    have y' (i : ι) (j : Fin n) : offset c y y t i j = normalized t i := by
      rw [offset,translated,add_sub_cancel_left]
      rfl
    simp only [y'] at e
    have r' := split_lower (Real.exp_pos _).le (Real.exp_pos _).le e l
      (fun _ => by rw [pow_one] at s j; linarith)
    have := tight o
    omega
  intro h
  refine ⟨σ,p,Eventually.frequently ?_⟩
  filter_upwards [w,eventually_gt_atTop 0] with n e d
  obtain ⟨z,s,_⟩ := primitive_lift d
  obtain ⟨r,k⟩ := marking d v
  obtain ⟨c,y,l⟩ := labels d s k 1
  refine ⟨z,r,1,c,y,s,k,l,?_⟩
  simpa only [read_self q h,sub_zero] using e s k l y

def safe (q : Shape ι) := ∀ t : ι → ℝ, (∀ i, rationalExp (t i)) →
  (∀ i, 0 < t i) → LinearIndependent ℚ t → ¬ exceptional q t

theorem safe_iff (q : Shape ι) [DecidableEq ι] [Fintype ι] :
    safe q ↔ q.FixedValue := by
  unfold safe Shape.FixedValue
  refine forall_congr' fun t => imp_congr_right fun v => imp_congr_right fun a =>
    imp_congr_right fun _ => ?_
  exact not_congr ((criterion q v (fun i => (a i).ne')).trans (q.line_zero _).symm)

theorem rigidity_criterion : LogTest.Rigidity ↔ safe chain ∧ safe grid := by
  rw [safe_iff,safe_iff,rigidity_shapes]

end Clock

end Kummer
end FeedbackProof
end
