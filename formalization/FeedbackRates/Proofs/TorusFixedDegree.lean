module

public import FeedbackRates.Proofs.TorusHeight

/-!
# A uniform lower bound for approximation at each fixed algebraic degree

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

variable {δ R U ξ Z : ℝ} {J : ℕ}
variable {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
variable {φ : K →ₐ[ℚ] ℝ} {b : ℕ} {z : K}

def separated (α : ℝ) := ∀ J : ℕ, ∃ M : ℝ, 0 < M ∧
  ∀ {K : Type} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] (φ : K →ₐ[ℚ] ℝ),
    Fintype.card (K →ₐ[ℚ] ℂ) ≤ J → ∀ {z : K} {b : ℕ} {Z : ℝ}, small_fraction z b Z →
      exp (-(M*(1+log Z))) < |α-φ z/b|

theorem interval {q : ℝ} (j : |α-β| ≤ 1) (e : mass ![1,α]+1 ≤ q) (i : Index D) :
    |frequency β i| ≤ q*D := by
  have h := (freq_close i α β).trans
    (mul_le_mul_of_nonneg_right j (Nat.cast_nonneg D))
  rw [abs_sub_comm] at h
  have k := (abs_add_le _ _).trans (add_le_add h (LogMatrix.radius i ![1,α]))
  rw [show form ![1,α] i = frequency α i from rfl,sub_add_cancel,← add_mul,add_comm] at k
  exact k.trans (mul_le_mul_of_nonneg_right e (by positivity))

theorem of_window (p : y ≠ 0) (s : Irrational (x/y)) (u : Irrational α)
    (dp : 0 < δ) (v : denominator δ α x y)
    (r : 2 ≤ R) (q : mass ![1,α]+1 ≤ R) (w : Window δ R (2*mass ![x,y]) (1+log Z) D N L H)
    (gap : 24*(19*(J*H)+L+1)*J < (D:ℝ)^2)
    (degree : Fintype.card (K →ₐ[ℚ] ℂ) < J) (φ : K →ₐ[ℚ] ℝ) (f : small_fraction z b Z) :
    exp (-(20*(J*H))) < |α-φ z/b| := by
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J by omega)
  have h := w.pos
  have bh := f.2.1
  have z1 := (show (1:ℝ) ≤ b by exact_mod_cast bh).trans f.2.2.1
  have cost : Z^L ≤ exp H := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (Nat.cast_nonneg L)).trans w.upper
  have num : (Fintype.card (Index D):ℝ) ≤ exp H := by simpa [card_index] using w.count
  have d1 := w.dk
  have d : (D:ℝ) ≤ exp H := le_trans (le_self_pow₀ d1 (by decide : 2 ≠ 0)) w.count
  have l := one_le_mul_of_one_le_of_one_le (show 1 ≤ R by linarith) d1
  by_contra! j
  have close := j.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have a (i : Index D) : |frequency α i| ≤ R*D := interval (by simp) q i
  obtain ⟨c,n,A,B,F⟩ := strengthened h num d l w.order w.power a (interval close q) j1 j
    (by simpa [card_index] using gap)
  obtain ⟨i,t,k,hk,g⟩ := rank p s u (φ z/b) w.size w.jets n
  have len : exp 1 * (R*D) * |form ![x,y] i+form ![x,y] t| ≤ H := by
    refine le_trans ?_ w.lengths
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_add_le _ _).trans ((add_le_add (LogMatrix.radius i ![x,y])
      (LogMatrix.radius t ![x,y])).trans ?_)
    exact le_of_eq (by ring)
  exact no_small f (by rw [mul_div_cancel₀ _ (by positivity : (b:ℝ) ≠ 0)] :
    φ z = b*(φ z/b)) degree dp v w r cost c A B i t k hk (fun t => growth
      (zero_lt_one.trans_le l) (a t) len) g (F _ len k hk)

theorem fixed_degree (p : y ≠ 0) (s : Irrational (x/y)) (u : Irrational α)
    (a : rationalExp x) (b : rationalExp y)
    (c : rationalExp (α*x)) (d : rationalExp (α*y)) : separated α := by
  obtain ⟨δ,dp,v⟩ := common a b c d
  intro J
  let R := mass ![1,α]+2
  have m := mass_pos ![1,α]
  have r : 2 ≤ R := le_add_of_nonneg_left m.le
  have q : mass ![1,α]+1 ≤ R := add_le_add le_rfl (by norm_num)
  obtain ⟨M,mp,Y⟩ := wide_window dp r (2*mass ![x,y]) (J+1) (by simp)
  refine ⟨M,mp,?_⟩
  intro K _ _ _ φ degree z b Z f
  have z1 := (show (1:ℝ) ≤ b by exact_mod_cast f.2.1).trans f.2.2.1
  obtain ⟨D,N,L,H,w,E,g⟩ := Y _ (le_add_of_nonneg_right (Real.log_nonneg z1))
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr (neg_le_neg E))
    (of_window p s u dp v r q w g (Nat.lt_succ_of_le degree) φ f)

end Torus
end FeedbackProof
end
