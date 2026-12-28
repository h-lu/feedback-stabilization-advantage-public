module

public import FeedbackRates.Proofs.BandSeries

/-!
# A common degree bound for every replication number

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

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

variable {Δ : Type} [Fintype X] [Fintype Δ] [DecidableEq Δ] {N P : ℕ} {b : X → ι → ℤ}

variable [DecidableEq X]
variable [Fintype τ] {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]

theorem width_fits (d : ℕ) : 0 < Window.width d ∧ d ≤ (Window.width d)^2 := by
  have w := Window.width_one d
  have e := Window.width_bound d
  exact ⟨by exact_mod_cast w,by exact_mod_cast
    (show (d:ℝ) ≤ (Window.width d:ℝ)^2 by linarith [Nat.cast_nonneg (α:=ℝ) d])⟩

theorem products (a : G ⧸ H) [H.FiniteIndex]
    {Z : (i : τ) → Probe (Δ → X) (I i) (J i)}
    {W : τ → X → ι → ℤ}
    (p : 0 < n) (u : 0 < P) (pm : 0 < m)
    (e : marked n t r) (h : height t C) (b : ∀ i, balanced n P (W i))
    (y : ∀ i, (Z i).bounded B) (c : 0 ≤ B)
    (l : degree H (Fintype.card τ) P m B C * Window.width (Fintype.card Δ) ≤ k) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i,
      (1-1/(m:ℝ))*(((Z i).apply (fun x => ∏ j, powers r (W i (x j)))).rank:ℝ) ≤
        ((Z i).view g (observed n t r (W i) k g)).rank +
        2*(Fintype.card ι * (Fintype.card (Δ → X):ℝ) / (m:ℝ)^2) := by
  obtain ⟨v,s⟩ := width_fits (Fintype.card Δ)
  obtain ⟨K,q,j,w⟩ := threshold (Fintype.card τ) P m _ pm v c h.1 H
  exact series a p u pm v s e h b y q c (show (0:ℝ) ≤ 1 by norm_num)
    (by simpa only [one_mul] using j.trans_le l) w

omit [Fintype X] [DecidableEq X] [Fintype Δ] [DecidableEq Δ] [Fintype ι] in
theorem degree_sublinear (H : Subgroup G) (M P m : ℕ) (B C : ℝ) (p : 0 < δ) :
    ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, degree H M P m B C * Window.width d ≤ k ∧
      (k:ℝ) ≤ δ*d := by
  let R := degree H M P m B C
  have a : 0 < δ^2 := by positivity
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop a
  filter_upwards [eventually_ge_atTop 1,h.eventually
    (eventually_ge_atTop (32*R^2+2))] with d v l
  refine ⟨⌈R*Window.width d⌉₊,Nat.le_ceil _,?_⟩
  have y : 1 ≤ (d:ℝ) := by exact_mod_cast v
  have w : (Window.width d:ℝ)^2 ≤ 16*d := by linarith only [Window.width_upper d,y]
  have s := Nat.ceil_lt_add_one (show 0 ≤ |R| * (Window.width d:ℝ) by positivity)
  apply (Nat.cast_le.mpr (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (le_abs_self R) (Nat.cast_nonneg _)))).trans
  refine s.le.trans (le_of_sq_le_sq ?_ (by positivity))
  have u := mul_le_mul_of_nonneg_left w (sq_nonneg R)
  rw [add_sq,mul_pow,sq_abs,mul_pow]
  nlinarith only [u,mul_le_mul_of_nonneg_right l (Nat.cast_nonneg d),
    sq_nonneg (|R| * Window.width d - 1),sq_abs R,y]

end Band

end Kummer
end FeedbackProof
end
