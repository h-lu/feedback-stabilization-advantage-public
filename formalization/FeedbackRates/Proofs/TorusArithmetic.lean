module

public import FeedbackRates.Proofs.TorusPerturb

/-!
# Clearing mixed jets on a two-by-two array of rational exponential values

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

open LogMatrix
variable {H B : ℝ}

variable {δ : ℝ} {A : ℤ} {b : ℕ}

def denominator (δ α x y : ℝ) := ∀ {D N : ℕ} (i : Index D) (j : Index N),
  Zval (δ^(D*N)*exp (frequency α i * form ![x,y] j))

theorem common (a : rationalExp x) (b : rationalExp y)
    (c : rationalExp (α*x)) (d : rationalExp (α*y)) :
    ∃ δ, 0 < δ ∧ denominator δ α x y := by
  apply funded (t:=![1,α]) (u:=![x,y])
  intro i j
  fin_cases i <;> fin_cases j <;> simp [a,b,c,d]

theorem direction (p : 0 < b) (A : ℤ) (i : Index D) :
    Zval ((b:ℝ) * frequency (A/b) i) := by
  rw [freq_index,mul_add,← mul_assoc,mul_div_cancel₀ _ (by positivity)]
  simp

theorem whole_mixed (v : denominator δ α x y) (p : 0 < b) (A : ℤ)
    {c : Index D → ℝ} (z : ∀ i, Zval (c i)) (i j : Index N) (k : ℕ) :
    Zval ((b:ℝ)^k*(δ^(D*N))^2 * mixed c α (A/b) k (form ![x,y] i+form ![x,y] j)) := by
  rw [mixed,Finset.mul_sum]
  apply Zval.sum
  intro a
  have l := ((z a).mul ((direction p A a).pow k)).mul ((v a i).mul (v a j))
  rw [mul_add,Real.exp_add]
  rw [mul_pow] at l
  convert l using 1
  ring

theorem obstruction (p : y ≠ 0) (s : Irrational (x/y)) (u : Irrational α)
    (d0 : 0 < δ) (v : denominator δ α x y) (b1 : 0 < b)
    (d : 2*D < N^2) (l : 2*D*D < N^2*L)
    (h : 1 ≤ H) (B1 : 1 ≤ B) (num : (D:ℝ)^2 ≤ exp H)
    (dc : (D:ℝ) ≤ exp H) (lc : (L:ℝ) ≤ exp H) (bc : B^L ≤ exp H)
    (gap : 24*(19*H+L+1) < (D:ℝ)^2)
    (cost : δ^(D*N) ≤ exp H) (powb : (b:ℝ)^L ≤ exp H)
    (a : ∀ i : Index D, |frequency α i| ≤ B)
    (a' : ∀ i : Index D, |frequency (A/b) i| ≤ B)
    (len : ∀ i j : Index N, exp 1 * B * |form ![x,y] i + form ![x,y] j| ≤ H) :
    exp (-(20*H)) < |α - A/b| := by
  by_contra! e
  obtain ⟨c,n,z,f⟩ := mixed_short h (by simpa [card_index] using num) dc B1 lc bc a a'
    e (by simpa [card_index] using gap)
  obtain ⟨i,j,k,hk,g⟩ := rank p s u (A/b) d l n
  have w : (b:ℝ)^k ≤ exp H :=
    (pow_le_pow_right₀ (by exact_mod_cast b1 : (1:ℝ) ≤ b) hk.le).trans powb
  have low := integral_lower g (by positivity) (whole_mixed v b1 A z i j k)
  have high := mul_le_mul w (pow_le_pow_left₀ (by positivity) cost 2)
    (by positivity) (Real.exp_pos _).le
  have r := low.trans (mul_le_mul high (f _ (len i j) k hk) (abs_nonneg _) (by positivity))
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff] at r
  linarith

end Torus
end FeedbackProof
end
