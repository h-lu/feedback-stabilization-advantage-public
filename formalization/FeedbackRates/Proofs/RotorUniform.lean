module

public import FeedbackRates.Proofs.RotorScale

/-!
# The same algebraic matrix for every admissible rotation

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

variable [Fintype κ] {w : Four A} {x : Four ℝ} {P : κ → Four ℤ[X]}
variable {F : Four (Layout N n b d)}

def separation (N b p : ℕ) (z y : A) (B W : ℝ) :=
  ∃ Z : Transfer.Sq A (N^4), log (N^4 : ℕ) ≤ B ∧ controlled Z B ∧ 3*N^4 ≤ 4*Z.rank ∧
    ∀ d m : ℕ, b = m*d → p ∣ m → 2*B*d ≤ W → Facing.dropsWhenMoved Z z y W d

def series_bound (σ E : ℝ) :=
  ∀ k (u : ℂ), ‖u‖ ≤ radius margin → ‖regular u - partialSum k u‖ ≤ E*exp (-(σ*k))

theorem threshold (v : N = n*b) (pn : 0 < n) (pd : 0 < d) (r : b = m*d)
    (a : 2*(12*Y*n)*d ≤ ρ*N) : 24*Y ≤ ρ*m := by
  rw [v,r,Nat.cast_mul,Nat.cast_mul] at a
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < n*d by positivity)).mp
  linarith

theorem charged (H : Prepared n N b p L x z w P (allowanceE Y n) margin)
    (q : grid.quad x = 0) (h : 0 < σ) (f : series_bound σ (allowanceE Y n))
    (y : 512*(L+2) ≤ n) (w₁ : 4 ≤ allowanceE Y n)
    (d m : ℕ) (r : b = m*d) (ep : p ∣ m)
    (a : 2*(12*Y*n)*d ≤ σ*margin/2*N) :
    Facing.dropsWhenMoved (flatten (probe4 N n z w P)) z (w 0 ^ (b/p)) (σ*margin/2*N) d := by
  have pm : 0 < m := Nat.pos_of_ne_zero (fun e => H.pb.ne' (by rw [r,e,zero_mul]))
  have pd : 0 < d := Nat.pos_of_ne_zero (fun e => H.pb.ne' (by rw [r,e,mul_zero]))
  have v : N = n*m*d := by rw [H.size,r,Nat.mul_assoc]
  intro w' t g b' e
  have z' : g z ^ d = z^d := by rw [b',mul_pow,t.pow_eq_one,mul_one]
  have l := H.upper (show 0 ≤ precision σ (n*m) from (Real.exp_pos _).le)
    (f (depth (n*m))) q pd r ep z' e
  refine ⟨_,quarter y pd pm v,l.mono le_rfl ?_⟩
  rw [v,Nat.cast_mul,← mul_assoc (σ*margin/2),mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr pd.ne')]
  exact paid h (threshold H.size H.pn pd r a) w₁

theorem unrotated (H : Prepared n N b p L x z w P (allowanceE Y n) margin)
    (h : 0 < σ) (f : series_bound σ (allowanceE Y n))
    (y : 512*(L+2) ≤ n) (w₁ : 4 ≤ allowanceE Y n)
    (j : (N:ℝ) ≤ allowanceE Y n) (a : 24*Y ≤ σ*margin/2*b)
    (v : exp (-(σ*margin/2*N)) < ‖test b p (normalized x)‖) :
    3*N^4 ≤ 4*(flatten (probe4 N n z w P)).rank := by
  have q := quarter y zero_lt_one H.pb (N:=N) (by rw [H.size,mul_one])
  have r := H.lower (show 0 ≤ precision σ (n*b) from (Real.exp_pos _).le) (f (depth (n*b)))
    ((paid_base h a w₁ j H.size).trans_lt v)
  omega

theorem uniform (H : Prepared n N b p L x z w P (allowanceE Y n) margin)
    (q : grid.quad x = 0) (h : 0 < σ) (f : series_bound σ (allowanceE Y n))
    (y : 512*(L+2) ≤ n) (w₁ : 4 ≤ allowanceE Y n)
    (j : (N:ℝ) ≤ allowanceE Y n) (a : 24*Y ≤ σ*margin/2*b)
    (v : exp (-(σ*margin/2*N)) < ‖test b p (normalized x)‖)
    (l : (n:ℝ)^L ≤ allowanceE Y n) (g : controlsData x Y) :
    separation N b p z (w 0 ^ (b/p)) (12*Y*n) (σ*margin/2*N) := by
  have e : (allowanceE Y n)^12 ≤ exp (12*Y*n) := by
    rw [allowanceE,← Real.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  refine ⟨flatten (probe4 N n z w P),?_,flatten_controlled ?_,
    unrotated H h f y w₁ j a v,charged H q h f y w₁⟩
  · rw [Real.log_le_iff_le_exp (by have := H.positive; positivity),Nat.cast_pow]
    exact (pow_le_pow_left₀ (by positivity) j 4).trans
      ((pow_le_pow_right₀ H.pos (by norm_num : 4 ≤ 12)).trans e)
  refine ⟨denominator4 H.pn H.pb H.positive H.size H.root H.logs H.ready j l ?_ e,
    height4 H.pn H.positive H.size H.root H.logs H.ready H.bounds H.pos H.number e⟩
  intro i
  obtain ⟨a,s,t,_⟩ := fractions g n i
  exact ⟨a,s,t⟩

end Kummer.Clock.Rotor
end FeedbackProof
end
