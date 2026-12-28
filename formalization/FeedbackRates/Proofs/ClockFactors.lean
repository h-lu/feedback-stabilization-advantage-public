module

public import FeedbackRates.Proofs.ClockRatios

/-!
# Factoring the polar term against an integral matrix of rank one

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

variable {a b i j : ℤ} {s : ι → ℤ}

def polar (α β : ℝ) (a b i j : ℤ) : ℝ :=
  (a:ℝ)*α*β + b - i*β - j*α

theorem polar_gap (u : Torus.measure α) (v : Torus.measure β) :
    ∃ k : ℕ, ∀ {n : ℕ}, 0 < n → ∀ a b i j : ℤ, a.natAbs ≤ n →
    i.natAbs ≤ n → j.natAbs ≤ n → a*b = i*j → (a ≠ 0 ∨ b ≠ 0 ∨ i ≠ 0 ∨ j ≠ 0) →
    1 ≤ (exp 1*n)^k * |polar α β a b i j| := by
  obtain ⟨k,u⟩ := ratio_bounds u
  obtain ⟨l,v⟩ := ratio_bounds v
  refine ⟨k+l+1, fun {n} p a b i j m s t e w => ?_⟩
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast p
  let r := exp 1 * n
  have r1 : (n:ℝ) ≤ r :=
    le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr zero_le_one)
  have r0 := n1.trans r1
  by_cases h : a = 0
  · subst a
    rw [zero_mul,eq_comm,mul_eq_zero] at e
    rcases e with e|e
    · subst i
      have g := u p j b t (by tauto)
      have d : |polar α β 0 b 0 j| = |(j:ℝ)*α - b| := by
        rw [polar,Int.cast_zero,zero_mul,zero_mul,zero_add,sub_zero,abs_sub_comm]
      rw [d]
      exact g.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r0 (by omega)) (abs_nonneg _))
    subst j
    have g := v p i b s (by tauto)
    have d : |polar α β 0 b i 0| = |(i:ℝ)*β - b| := by
      rw [polar,Int.cast_zero,zero_mul,zero_mul,zero_add,sub_zero,abs_sub_comm]
    rw [d]
    exact g.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r0 (by omega)) (abs_nonneg _))
  have m' : |(a:ℝ)| ≤ r := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact le_trans (by exact_mod_cast m) r1
  have fact : ((a:ℝ)*α-i) * (a*β-j) = a * polar α β a b i j := by
    have eq : (a:ℝ)*b = i*j := by exact_mod_cast e
    unfold polar
    linear_combination -eq
  have gu := u p a i m (Or.inl h)
  have gv := v p a j m (Or.inl h)
  have g := one_le_mul_of_one_le_of_one_le gu gv
  rw [mul_mul_mul_comm,← abs_mul,fact,abs_mul,← pow_add,← mul_assoc] at g
  rw [pow_succ]
  exact g.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left m' (by positivity)) (abs_nonneg _))

def touches (q : Shape ι) (s : ι → ℤ) :=
  s q.a ≠ 0 ∨ s q.b ≠ 0 ∨ s q.c ≠ 0 ∨ s q.d ≠ 0

theorem cross_gap (q : Shape ι) (p : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (e : q.quad t = 0) :
    ∃ k : ℕ, ∀ {n : ℕ}, 0 < n → ∀ s : ι → ℤ, (∀ i, (s i).natAbs ≤ n) →
    q.quad s = 0 → touches q s →
    |t q.a| ≤ (exp 1*n)^k * |q.cross (fun i => (s i:ℝ)) t| := by
  obtain ⟨v,w⟩ := factors q p u e
  obtain ⟨k,r⟩ := polar_gap v w
  refine ⟨k,fun {n} np s b l h => ?_⟩
  have a := r np _ _ _ _ (b _) (b _) (b _) (sub_eq_zero.mp l) h
  have d : q.cross (fun i => (s i:ℝ)) t = t q.a *
      polar (t q.c / t q.a) (t q.d / t q.a) (s q.a) (s q.b) (s q.c) (s q.d) := by
    have y := (u.ne_zero q.a)
    unfold Shape.cross polar
    field_simp
    unfold Shape.quad at e
    linear_combination s q.a * e
  rw [d,abs_mul,mul_left_comm]
  exact le_mul_of_one_le_right (abs_nonneg _) a

end Clock

end Kummer
end FeedbackProof
end
