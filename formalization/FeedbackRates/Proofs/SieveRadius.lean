module

public import FeedbackRates.Proofs.SieveGrowth

/-!
# A fixed fractional rank bound independent of the root order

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

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}

def width (ι : Type) [Fintype ι] (m : ℕ) :=
  1/(((4*pieces ι + 4*Fintype.card ι + 1:ℕ):ℝ) * (m+1))

theorem width_valid (ι : Type) [Fintype ι] (m : ℕ) : 0 < width ι m ∧ width ι m ≤ 1 := by
  rw [width]
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ (by positivity),one_mul]
  exact one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (by omega : 1 ≤ 4*pieces ι + 4*Fintype.card ι + 1))
    (by linarith [Nat.cast_nonneg (α:=ℝ) m])

theorem budget (ι : Type) [Fintype ι] (L m : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      pieces ι * (⌈width ι m * N⌉₊ + L + 1) + Fintype.card ι * (2*⌈width ι m * N⌉₊)
        ≤ allowance N m := by
  let δ := width ι m
  have p := (width_valid ι m).1
  have f := tendsto_natCast_atTop_atTop.const_mul_atTop p
  filter_upwards [f.eventually (eventually_ge_atTop ((L:ℝ)+2))] with N h
  have y : (⌈δ*N⌉₊:ℝ) < δ*N+1 := Nat.ceil_lt_add_one (by positivity)
  have a : (↑(⌈δ*N⌉₊ + L + 1:ℕ):ℝ) ≤ 4*(δ*N) := by
    push_cast
    change (L:ℝ)+2 ≤ δ*N at h
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  have v : (↑(2*⌈δ*N⌉₊:ℕ):ℝ) ≤ 4*(δ*N) := by
    push_cast
    change (L:ℝ)+2 ≤ δ*N at h
    linarith [Nat.cast_nonneg (α:=ℝ) L]
  rw [allowance,Nat.le_div_iff_mul_le (Nat.succ_pos _)]
  apply Nat.cast_le (α:=ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  have k := add_le_add (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) (pieces ι)))
    (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)))
  apply (mul_le_mul_of_nonneg_right k (Nat.cast_nonneg _)).trans
  let C := 4*pieces ι + 4*Fintype.card ι + 1
  have e : ((C:ℝ)*(m+1))*δ = 1 := by
    unfold δ width C
    rw [mul_one_div_cancel (by positivity)]
  have l := mul_nonneg (by positivity : 0 ≤ δ*N) (by positivity : 0 ≤ (m:ℝ)+1)
  have h' := congrArg (fun t => t * (N:ℝ)) e
  dsimp [C] at h'
  push_cast at h' ⊢
  linarith only [l,h']

theorem growing (p : 0 < b) : Tendsto (fun n : ℕ => n*b) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_right _ p) tendsto_id

theorem tail (a : 0 ≤ B) (v : B ≤ E) (s : 0 < σ)
    (f : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ radius δ →
      ‖regular z - partialSum k z‖ ≤ B * exp (-(σ*k))) (N : ℕ) (z : ℂ) (x : ‖z‖ ≤ radius δ) :
    ‖regular z - partialSum ⌈δ*N⌉₊ z‖ ≤ E * exp (-(σ*δ*N)) := by
  refine (f _ z x).trans (mul_le_mul v ?_ (Real.exp_pos _).le (a.trans v))
  rw [Real.exp_le_exp,neg_le_neg_iff,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) s.le

end Sieve
end Clock

end Kummer
end FeedbackProof
end
