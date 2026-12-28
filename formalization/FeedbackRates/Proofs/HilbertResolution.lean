module

public import FeedbackRates.Proofs.HilbertEstimate

/-!
# The rank test at one place and the gap on close but distinct lifts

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

namespace Hilbert
open Matrix Estimate Clock
variable {B Y σ δ L K : ℝ} {a b z w u v : ℂ} {i j l m : ℕ}
  {t : ι → ℝ} {g f : G} {r : ι → A}


theorem band.abs_le {s : ι → ℤ} (p : band n δ s) (l : δ ≤ 1) (i : ι) :
    (s i).natAbs ≤ n := by
  have y := (p i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) l)
  rw [← Int.ofNat_le,Int.natCast_natAbs]
  exact_mod_cast y

theorem nonzero {q : Shape ι} (v : Clock.covers q) {s : ι → ℤ} (p : s ≠ 0) : touches q s := by
  by_contra a
  unfold touches at a
  push Not at a
  apply p
  ext i
  change s i = 0
  rcases v i with rfl|rfl|rfl|rfl <;> tauto

theorem separation (q : Shape ι) (v : Clock.covers q)
    (a : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t) (e : q.quad t = 0)
    (p : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ι → ℤ, s ≠ 0 → (∀ i, (s i).natAbs ≤ n) →
      n*(exp (-(B*n)) + exp (-(B*n))) < ‖target q t s‖ := by
  obtain ⟨k,C,y,h⟩ := translate_gap q (twice_values a) (twice_independent u)
    (by rw [double_quad,e,mul_zero])
  have c : 0 < ‖theta^2‖ := norm_pos_iff.mpr (pow_ne_zero _ theta_ne)
  filter_upwards [eventually_gt_atTop 0,(decay p 2 (k+1)).eventually_lt_const (mul_pos c y)]
    with n l w
  intro s d g
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ n^k)
  rw [factor,norm_mul,mul_left_comm ((n:ℝ)^k) ‖theta^2‖]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (h l s g (nonzero v d)) c.le)
  rw [pow_succ] at w
  linarith only [w]

theorem self (q : Shape ι) [Fintype ι] (t : ι → ℝ) (m : ℕ) (b : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ {r : ι → A}, marked n t r → ∀ g : G,
      small (measured q n r g g - scalarMatrix n ((4:ℂ) * q.quad t))
        (allowance n m) (exp (-(B*n))) := by
  obtain ⟨δ,d,_,e⟩ := local_readout q t m b
  filter_upwards [e] with n l
  intro r h g
  rw [← central]
  exact l h (fun i => by simp; positivity) (reflexive n r g)

theorem high_near (q : Shape ι) [Fintype ι] (v : Clock.covers q)
    (a : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t) (e : q.quad t = 0)
    (m : ℕ) (b : 0 < B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop, ∀ {r : ι → A}, marked n t r →
    ∀ {g f s}, band n δ s → relative n r g f s → s ≠ 0 →
      ∀ k : ℕ, small (measured q n r g f) k (exp (-(B*n))) → n ≤ k + allowance n m := by
  obtain ⟨δ,d,l,c⟩ := local_readout q t m b
  refine ⟨δ,d,?_⟩
  filter_upwards [c,separation q v a u e b] with n h p
  intro r w g f s y z i k j
  exact split_lower (Real.exp_pos _).le (Real.exp_pos _).le (h w y z)
    j (fun _ => p s i (y.abs_le l))

end Hilbert
end Kummer
end FeedbackProof
end
