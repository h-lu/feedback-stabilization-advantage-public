module

public import FeedbackRates.Proofs.ClockDenominator

/-!
# The height bounds for all probes hold at every place, irrespective of the chosen clock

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

theorem increment_size (a : (z:ℂ) = primitive n) (p : 0 < n) (u : marked n t r)
    (i : ι) (g : G) (c s : Fin n) :
    limitOn (conjugate (increment n z (r i) c s) g) (ceiling n (t i)) := by
  obtain ⟨_,_,l⟩ := labels p a u g
  rw [increment_at,action_at]
  have w : limitOn (conjugate (cyclic n z (r i)⁻¹) g) (exp |t i|) := inverse_bound p a u g i
  exact ((w.mul (digit_limit c) (Real.exp_pos _).le).mul (l.bound p u i)
    (by positivity)).sub (translate_limit c s)

theorem probe_size (q : Shape ι) (a : (z:ℂ) = primitive n) (p : 2 ≤ n)
    (u : marked n t r) (f : ∀ i, ceiling n (t i) ≤ (n:ℝ)^5)
    (g : G) (c : Fin n) (h : ι → Fin n) :
    limitOn (conjugate (probe q n z r c h) g) ((n:ℝ)^16) := by
  have v (i : ι) := (increment_size a (by omega) u i g c (h i)).mono (f i)
  have b := ((v q.a).mul (v q.b) (by positivity)).sub ((v q.c).mul (v q.d) (by positivity))
  unfold conjugate at b
  simp only [conjugate,probe,test,Matrix.map_sub _ (map_sub (included g)),Matrix.map_mul]
  have d : (2:ℝ) ≤ n := by exact_mod_cast p
  refine b.mono ?_
  calc
    _ = 2*(n:ℝ)^11 := by ring
    _ ≤ (n:ℝ)*(n:ℝ)^11 := mul_le_mul_of_nonneg_right d (by positivity)
    _ = (n:ℝ)^12 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)

theorem probe_cost (q : Shape ι) [Fintype ι] (v : ∀ i, rationalExp (t i)) :
    ∀ᶠ n : ℕ in atTop, ∀ {z : A}, (z:ℂ) = primitive n →
      ∀ {r : ι → A}, marked n t r → ∀ c h,
        controlled (probe q n z r c h) (16*log n) := by
  choose s f using v
  have d := eventually_all.mpr (fun i => eventually_ge_atTop (s i).den)
  have b := eventually_all.mpr (fun i => eventually_ge_atTop ((s i)⁻¹).den)
  have y := eventually_all.mpr (fun i => controls (t i))
  filter_upwards [eventually_ge_atTop 2,d,b,y] with n a d b y
  intro z e r u c h
  have p : 0 < n := by omega
  have t : z^n = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,e,(is_primitive p).pow_eq_one,IntermediateField.coe_one]
  have w : exp (16*log n) = (n:ℝ)^16 := by
    rw [show (16:ℝ) = ↑(16:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by positivity)]
  obtain ⟨k,i,j,l⟩ := clears.probe_matrix q p t
    (fun i => constant_power p (f i) (u i).2) d b c h
  refine ⟨⟨k,i,?_,l⟩,fun g j k => ?_⟩
  · rw [w]; exact_mod_cast j
  rw [w]
  exact probe_size q e a u (fun i => (y i).2.1) g c h j k

end Clock

end Kummer
end FeedbackProof
end
