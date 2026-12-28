module

public import FeedbackRates.Proofs.SixGapPoints
public import FeedbackRates.Proofs.SixGapDistances

/-!
# Distinct characters on logarithm samples close to a real line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}


def read (a : Power) (x y : ℝ) := (a 0:ℝ)*x + a 1*y

theorem read_sum (a : Power) (x y u v : ℝ) : read a (x+u) (y+v) = read a x y + read a u v := by
  unfold read
  ring

theorem read_axis (a : Power) (x α : ℝ) : read a x (α*x) = slope α a * x := by
  unfold read slope
  ring

structure Samples (s t : ι → ℝ) (D : ℕ) (δ : ι → ℝ) (α H : ℝ) : Prop where
  good : 1 ≤ H
  positive : 1 ≤ (D:ℝ)
  count : (D:ℝ)^2 ≤ exp H
  enough : 24*(19*H+1) < (D:ℝ)^2
  injective : Function.Injective s
  origin : ∃ j, s j = 0 ∧ t j = 0
  base : ∃ j, s j ≠ 0 ∧ t j = α*s j
  irrational : Irrational α
  pos : ∀ j, 0 < δ j
  integer : ∀ j, Zval (δ j)
  height : ∀ j, δ j ≤ exp (H/2)
  size : ∀ j, |s j| ≤ H
  range : ∀ j k, exp 1 * ((D:ℝ)*(1+|α|)) * |s j+s k| ≤ H
  upper : ∀ j a, (∀ i, a i ≤ D) → read a (s j) (t j) ≤ H
  clear : ∀ j a, (∀ i, a i ≤ D) → Zval (δ j * exp (read a (s j) (t j)))
  near : ∀ j, |t j - α*s j| ≤ exp (-(30*H))

variable {δ : ι → ℝ} {c : Index D → ℝ}
variable (S : Samples s t D δ α H)

include S

theorem width : (D:ℝ) ≤ exp H :=
  le_trans (by nlinarith [S.positive] : (D:ℝ) ≤ (D:ℝ)^2) S.count

theorem pair_cost (i j : ι) : δ i * δ j ≤ exp H := by
  refine (mul_le_mul (S.height i) (S.height j) (S.pos j).le (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,add_halves]

theorem steps {i j : ι} (ne : i ≠ j) : exp (-(2*H)) ≤ |s i-s j| := by
  let e : Power := Finsupp.single 0 1
  have d (l) : e l ≤ D := by
    have h : 1 ≤ D := by exact_mod_cast S.positive
    fin_cases l <;> simp [e,h]
  have u (k) : Zval (δ k * exp (s k)) := by
    have a := S.clear k e d
    simpa [read,e] using a
  refine separated (mul_pos (S.pos i) (S.pos j)) (pair_cost S i j) ((le_abs_self _).trans (S.size i))
    ((le_abs_self _).trans (S.size j)) ?_ ?_ (S.injective.ne ne)
  · rw [mul_comm (δ i),mul_assoc]
    exact (S.integer j).mul (u i)
  rw [mul_assoc]
  exact (S.integer i).mul (u j)

theorem slopes (ha : ∀ i, a i ≤ D) (hb : ∀ i, b i ≤ D) (k : a ≠ b) :
    exp (-(3*H)) ≤ |slope α a - slope α b| := by
  obtain ⟨j,n,e⟩ := S.base
  have h : |s j| ≤ exp H := (S.size j).trans (by linarith [Real.add_one_le_exp H])
  refine spread (S.pos j) ((S.height j).trans (Real.exp_le_exp.mpr (by linarith [S.good] : H/2 ≤ H))) n S.irrational h (fun c l => ?_) (fun c l => ?_) ha hb k
  · rw [← read_axis, ← e]
    exact S.upper j c l
  rw [← read_axis, ← e]
  exact S.clear j c l

theorem residual (j : ι) (h : a 1 ≤ D) :
    |read a (s j) (t j) - slope α a * s j| ≤ exp (-(29*H)) := by
  rw [← read_axis, read, read, add_sub_add_left_eq_sub,← mul_sub,abs_mul,Nat.abs_cast]
  refine (mul_le_mul ((Nat.cast_le.mpr h).trans (width S)) (S.near j)
    (abs_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

theorem apart_all : separates s t D := by
  intro a b ha hb k i j u
  by_contra ne
  have w : exp (-(5*H)) ≤ |(slope α a-slope α b) * (s i-s j)| := by
    rw [abs_mul,show -(5*H) = -(3*H) + -(2*H) by ring,Real.exp_add]
    exact mul_le_mul (slopes S ha hb k) (steps S ne) (by positivity) (by positivity)
  have f : 4 * exp (-(29*H)) < exp (-(5*H)) := by
    rw [show -(5*H) = 24*H + -(29*H) by ring, Real.exp_add]
    apply mul_lt_mul_of_pos_right _ (Real.exp_pos _)
    linarith [S.good,Real.add_one_le_exp (24*H)]
  have a₀ := abs_le.mp (residual S i (ha 1))
  have a₁ := abs_le.mp (residual S j (ha 1))
  have b₀ := abs_le.mp (residual S i (hb 1))
  have b₁ := abs_le.mp (residual S j (hb 1))
  dsimp [read] at a₀ a₁ b₀ b₁
  have l := abs_le.mpr (show - (4*exp (-(29*H))) ≤ (slope α a-slope α b) * (s i-s j) ∧
     (slope α a-slope α b) * (s i-s j) ≤ 4*exp (-(29*H)) by constructor <;> linarith)
  exact f.not_ge (w.trans l)

end Torus.SixGap
end FeedbackProof
end
