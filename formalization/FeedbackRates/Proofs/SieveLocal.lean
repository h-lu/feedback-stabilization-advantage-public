module

public import FeedbackRates.Proofs.SieveCombine

/-!
# Polynomial interpolation on a block without cyclic wrap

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

def arg (n : ℕ) (s y : ℂ) : ℂ := (s-y)/n

def reg (x : ℝ) : ℂ := ((exp x:ℂ)-1)/theta

def response (n : ℕ) (c : Fin N) (M : Matrix (Fin N) (Fin N) ℂ)
    (f : ℂ[X]) := Matrix.of fun i j => (f.eval (arg n (digit c i) (digit c j))) * M i j

theorem reverse_angle (i j : Fin N) (b : j ∉ boundary N δ) (p : 0 < N)
    (a : |x| ≤ δ/2*‖theta‖*N) :
    ‖angle x i j‖ ≤ radius δ := by
  have e : angle x i j = -angle (-x) j i := by unfold angle; push_cast; ring
  rw [e,norm_neg]
  exact inside p (by rwa [abs_neg]) _ b

theorem point (p : 0 < N) (d : 0 < n) (u : x ≠ 0) (i j : Fin N) {v y : ℂ}
    (e : (j.val:ℂ) + x/theta = v + n*y) (f : ℂ[X]) :
    f.eval (arg n i.val v) * carrier N x i j -
        f.eval y * carrier N x i j =
      -(reg x / n) * (divided f y).eval (arg n i.val v) * regular (angle x i j) := by
  rw [← sub_mul,factor,reg]
  have r := carrier_entry p u i j
  have a : (j.val:ℂ) + x/theta - i.val = -(n:ℂ)*(arg n i.val v-y) := by
    rw [e,arg]
    rw [neg_mul,mul_sub,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr d.ne')]
    ring
  rw [a] at r
  rw [neg_mul,neg_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,← neg_div,
    eq_div_iff (Nat.cast_ne_zero.mpr d.ne')]
  linear_combination -(divided f y).eval (arg n i.val v) * r

theorem interpolate (f : ℂ[X]) (y : ℂ) (t : ℝ) (d : 0 < n)
    (p : 0 < N) (a : |t| ≤ δ/2*‖theta‖*N) (u : t ≠ 0)
    (e : ∀ z : ℂ, ‖z‖ ≤ radius δ → ‖regular z - partialSum k z‖ ≤ B)
    (v : ∀ i j, ‖(divided f y).eval (arg n (digit c i) (digit c j))‖ ≤ R)
    {l : Fin N → Fin N}
    (s : ∀ j ∈ S, l j ∉ boundary N δ)
    (w : ∀ j ∈ S, ((l j).val:ℂ) + t/theta = digit c j + n*y)
    (m : ∀ i j, M i j = carrier N t (c*i) (l j)) :
    compress (digit c) (k+f.natDegree) S (response n c M f - (f.eval y) • M)
      (‖reg t / n‖ * R * B) := by
  intro i
  let a₀ := (digit c i)/(n:ℂ)
  let a₁ := (-1:ℂ)/n
  let b₀ := (t + theta*((n:ℂ)*y-t/theta-digit c i))/N
  let b₁ := theta/(N:ℂ)
  let P := (divided f y).comp (C a₀ + C a₁ * X)
  refine ⟨C (-(reg t / n)) * (P * series k b₀ b₁),
    (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_),fun j hj => ?_⟩
  · rw [add_comm k]
    exact Nat.add_le_add ((substitute _ _ _).trans (degree ..)) (series_degree ..)
  have E : a₀+a₁*digit c j = arg n (digit c i) (digit c j) := by
    dsimp [a₀,a₁,arg]
    ring
  have F : b₀+b₁*digit c j = angle t (c*i) (l j) := by
    dsimp [b₀,b₁,angle]
    rw [show ((l j).val:ℂ) = digit c j + n*y-t/theta from
      eq_sub_of_add_eq (w j hj)]
    unfold digit
    ring
  rw [Matrix.sub_apply,response,of_apply,Matrix.smul_apply,smul_eq_mul,m i j]
  rw [show digit c i = ((c*i).val:ℂ) from rfl]
  rw [point p d u _ _ (w _ hj),eval_mul,eval_C,eval_mul,series_eval,F]
  simp only [P,eval_comp,eval_add,eval_mul,eval_C,eval_X,E]
  unfold digit
  rw [← mul_assoc,← mul_sub,norm_mul,norm_mul,norm_neg]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (v i j) (norm_nonneg _))
    (e _ (reverse_angle _ _ (s _ hj) p a)) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (v i j)))

end Sieve
end Clock

end Kummer
end FeedbackProof
end
