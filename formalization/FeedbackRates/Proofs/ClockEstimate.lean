module

public import FeedbackRates.Proofs.ClockScales

/-!
# Exponential resolution of any fixed fraction of the cyclic labels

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

def allowance (n m : ℕ) := n/(m+1)

def step (m : ℕ) : ℝ := 1/(24*((m:ℝ)+1))

theorem step_bounds (m : ℕ) : 0 < step m ∧ step m ≤ 1 :=
  ⟨by unfold step; positivity,by unfold step; rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α:=ℝ) m]⟩

theorem fits (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, 4*expense n ⌈step m*n⌉₊ (step m) ≤ allowance n m := by
  have s := (step_bounds m).1
  have t : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(t.const_mul_atTop s).eventually (eventually_ge_atTop 1)] with n l
  rw [allowance,Nat.le_div_iff_mul_le (Nat.succ_pos m),expense]
  have b : (⌈step m*n⌉₊:ℝ) ≤ 2*(step m*n) :=
    (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
  apply Nat.cast_le (α:=ℝ) |>.mp
  push_cast
  apply le_trans (mul_le_mul_of_nonneg_right (show
    4*((⌈step m*n⌉₊:ℝ)+2*⌈step m*n⌉₊) ≤ 24*(step m*n) by linarith)
      (by positivity : 0 ≤ (m:ℝ)+1))
  exact le_of_eq (by unfold step; field_simp)

theorem allowance_le (n m : ℕ) : allowance n m * (m+1) ≤ n := Nat.div_mul_le_self _ _

theorem estimate (q : Shape ι) [Fintype ι] (v : ∀ i, t i ≠ 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {z : A}, (z:ℂ) = primitive n → ∀ {r : ι → A}, marked n t r →
        ∀ {g c h'}, Labels n z r g c h' → ∀ h : ι → Fin n,
          small (conjugate (probe q n z r c h) g -
            diagonal (fun j => q.quad (fun i => offset c h h' t i j)))
            (allowance n m) (exp (-(σ*n))) := by
  obtain ⟨s,e⟩ := step_bounds m
  obtain ⟨σ,B,l,_,f⟩ := clock_bound s e
  let δ := step m
  have d : 0 < σ*δ := mul_pos l s
  have b : ∀ᶠ n : ℕ in atTop, ∀ i, small (clock n (t i)) (expense n ⌈δ*n⌉₊ δ)
      (n*exp (-(σ*δ*n))) := eventually_all.mpr fun i => scales _ s l (f (t i) (v i))
  have a := eventually_all.mpr (fun i => controls (t i))
  refine ⟨σ*δ/2,half_pos d,?_⟩
  filter_upwards [eventually_gt_atTop 0,b,a,fits m,absorb d 4 13]
    with n p x y u w
  intro z vz r vr g c h' h h₀
  have r := offset_evaluation q vz h p vr x (by positivity) (by positivity : 0 ≤ (n:ℝ)^5)
    (fun i => (y i).1) (fun i => (y i).2.1) (fun i => (y i).2.2) h₀
  exact r.mono u (le_trans (le_of_eq (by ring)) w)

end Clock

end Kummer
end FeedbackProof
end
