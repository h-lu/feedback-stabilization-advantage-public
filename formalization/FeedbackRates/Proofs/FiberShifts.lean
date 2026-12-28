module

public import FeedbackRates.Proofs.FiberRead

/-!
# Uniform sublinear integer shifts in the target family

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

variable {W : ℕ → ℝ} {s : ι → ℤ}

def narrow (W : ℕ → ℝ) := ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, W n ≤ δ*n
def fits (W : ℕ → ℝ) (n : ℕ) (s : ι → ℤ) := ∀ i, |(s i:ℝ)| ≤ W n

theorem narrow.fixed (K : ℝ) : narrow (fun _ => K) := by
  intro δ d
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (K/δ))] with n h
  rw [mul_comm]; exact (div_le_iff₀ d).mp h

open Classical in
def clamp (W : ℕ → ℝ) (n : ℕ) (s : ι → ℤ) := if fits W n s then s else 0

theorem clamp_eq (e : fits W n s) : clamp W n s = s := by simp [clamp,e]

theorem clamp_slow (w : narrow W) (i : ι) (x : ℝ) :
    slowly (fun n (ω : G × (ι → ℤ)) => Hilbert.line x (clamp W n ω.2 i)) := by
  intro σ
  filter_upwards [w (Hilbert.scale σ) (scale_bounds σ).1,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (exp σ * (4 * |x|)))] with n h b
  intro ω
  apply step_line σ b
  unfold clamp
  split
  next y => exact (y i).trans h
  simp only [Pi.zero_apply,Int.cast_zero,abs_zero]
  exact mul_nonneg (scale_bounds σ).1.le (Nat.cast_nonneg _)

theorem period (p : 0 < n) (s : ℤ) : jump n s ^ n = 1 := by
  rw [jump,← Complex.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.ne'),mul_comm,
    Complex.exp_int_mul,theta,Complex.exp_two_pi_mul_I,_root_.one_zpow]

theorem jump_norm (p : 0 < n) (s : ℤ) : ‖jump n s‖ = 1 :=
  Complex.norm_eq_one_of_pow_eq_one (period p s) p.ne'

theorem offset (p : 0 < n) (h : Fin n) (s : ℤ) :
    ∃ j : Fin n, primitive n ^ j.val / jump n s = primitive n ^ h.val := by
  let : NeZero n := ⟨p.ne'⟩
  have y : (primitive n ^ h.val * jump n s)^n = 1 := by
    rw [mul_pow,period p,← pow_mul,mul_comm _ n,pow_mul,(is_primitive p).pow_eq_one,
      one_pow,one_mul]
  obtain ⟨i,d,c⟩ := (is_primitive p).eq_pow_of_pow_eq_one y
  exact ⟨⟨i,d⟩,(div_eq_iff (Complex.exp_ne_zero _)).mpr c⟩

def rotated (W : ℕ → ℝ) (R : ℕ → ι → A) (t : ι → ℝ) (i : ι) : Family (G × (ι → ℤ)) :=
  fun n ω => reading n (angle R i n ω.1 / jump n (clamp W n ω.2 i))
    (Hilbert.line (t i) (clamp W n ω.2 i))

def first : ∀ _ : ℕ, G × (ι → ℤ) → G := fun _ ω => ω.1

theorem rotated_lift [Fintype ι] (a : ∀ i, rationalExp (t i)) (v : markedAll t R)
    (w : narrow W) (i : ι) : Lift first (datum R i) (rotated W R t i) := by
  apply read_lift (datum_priced a v i) (clamp_slow w i (t i))
  filter_upwards [eventually_gt_atTop 0] with n p
  intro ω
  refine ⟨by rw [norm_div,angle_unit v p,jump_norm p,div_one],?_⟩
  rw [first,datum,algebraic,angle_read v p,← jump_mul,← mul_assoc,mul_div_cancel₀ _
    (show jump n (clamp W n ω.2 i) ≠ 0 from Complex.exp_ne_zero _)]

end Transfer
end Kummer
end FeedbackProof
end
