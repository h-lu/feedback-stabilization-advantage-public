module

public import FeedbackRates.Proofs.RotorUniform

/-!
# Simultaneous rotation estimates on an extended cycle

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

theorem eventually_tested (pb : 0 < b) {x : Four ℝ} (y : 0 < Y)
    (c : controlsData x Y) (w : Y ≤ margin/2*‖theta‖*b)
    (h : 0 < σ) (f : series_bound σ B) (a : 24*Y ≤ σ*margin/2*b)
    (u : ∀ s, x s ≠ 0) (q : grid.quad x = 0) (l : test b p (normalized x) ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∀ z : A, (z:ℂ) = primitive (n*b) →
      ∀ w : Four A, marked b x w →
        separation (n*b) b p z (w 0 ^ (b/p)) (12*Y*n) (σ*margin/2*(n*b:ℕ)) := by
  obtain ⟨κ,f₁,P,r⟩ := Rotor.pieces b p
  obtain ⟨L,k⟩ := ready_all y b x P
  have d : 0 < σ*margin/2*b := by unfold margin; positivity
  have o := (decay d 1 0).eventually_lt_const (norm_pos_iff.mpr l)
  filter_upwards [more y 4,more y (2/‖theta‖),more y B,more y (Fintype.card κ),
    beats_power y 1 L,beats_power y b 1,eventually_gt_atTop 0,k,o,eventually_ge_atTop (512*(L+2))]
    with n e v z' g j t pn k' l' b'
  have s : (n*b:ℕ) ≤ allowanceE Y n := by
    rw [Nat.cast_mul,mul_comm]
    simpa only [pow_one] using t
  have h' : series_bound σ (allowanceE Y n) :=
    fun k u h => (f k u h).trans (mul_le_mul_of_nonneg_right z' (Real.exp_pos _).le)
  rw [one_mul] at j
  simp only [pow_zero,one_mul] at l'
  intro z a' r' e'
  have P' : Prepared n (n*b) b p L x z r' P (allowanceE Y n) margin :=
    ⟨pn,pb,rfl,a',e',u,r,k',good_all c pn w (by linarith) v,by linarith,g⟩
  refine uniform P' q h h' b' e s a ?_ j c
  rwa [Nat.cast_mul,mul_comm (n:ℝ),← mul_assoc]

/-- One matrix for all d with p*d dividing b and enough remaining precision.
The primitive root to which the condition applies has order n*b. -/
theorem shared [Fintype ι] (q : Shape ι) (a : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (e : q.quad t = 0) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ∀ᶠ b : ℕ in atTop, ∀ p : ℕ, ∀ᶠ n : ℕ in atTop,
      ∀ z : A, (z:ℂ) = primitive (n*b) → ∀ r : ι → A, marked b t r →
        separation (n*b) b p z (r q.a ^ (b/p)) (C*n) (ρ*(n*b:ℕ)) := by
  obtain ⟨Y,y,c⟩ := sizes a
  have m : 0 < margin := by unfold margin; positivity
  obtain ⟨r,s⟩ := radius_bounds m (by norm_num [margin])
  obtain ⟨σ,B,h,_,w⟩ := taylor_uniform r s
  refine ⟨12*Y,σ*margin/2,by positivity,by positivity,?_⟩
  have z := norm_pos_iff.mpr theta_ne
  have k : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    (k.const_mul_atTop (by positivity : 0 < margin/2*‖theta‖)).eventually
      (eventually_ge_atTop Y),
    (k.const_mul_atTop (by positivity : 0 < σ*margin/2)).eventually (eventually_ge_atTop (24*Y))]
    with b pb j l
  intro p
  have f := eventually_tested pb (x:=t ∘ slot q) y (fun s => c (slot q s)) j
    h (B:=B) w l (fun s => u.ne_zero _) e (test_ne q u e b p)
  filter_upwards [f] with n d
  exact fun z h r v => d z h (r ∘ slot q) (fun s => v _)

end Kummer.Clock.Rotor
end FeedbackProof
end
