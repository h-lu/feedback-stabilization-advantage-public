module

public import FeedbackRates.Proofs.ClockTranslations

/-!
# Recovering all radical labels from one determinant test at the cyclotomic orientation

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

def delta (c : Fin n) (h h' : ι → Fin n) (j : Fin n) (i : ι) : ℤ :=
    ((c*j+h' i).val:ℤ) - (c*j+h i).val

theorem delta_bound (c : Fin n) (h h' : ι → Fin n) (j : Fin n) (i : ι) :
    (delta c h h' j i).natAbs ≤ n := by
  unfold delta
  generalize (c*j+h' i) = a
  generalize (c*j+h i) = b
  omega

theorem offset_eq (c : Fin n) (h h' : ι → Fin n) (j : Fin n) :
    (fun i => offset c h h' t i j) = lifted t (delta c h h' j) := by
  ext1 i
  simp only [offset,translated,lifted,Pi.add_apply,normalized,delta,Int.cast_sub,Int.cast_natCast]
  ring

def covers (q : Shape ι) : Prop := ∀ i, i = q.a ∨ i = q.b ∨ i = q.c ∨ i = q.d

theorem delta_touches {q : Shape ι} (v : covers q) (e : h ≠ h') (c j : Fin n) :
    touches q (delta c h h' j) := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
  by_contra k
  unfold touches at k
  push Not at k
  apply e
  funext i
  have w : delta c h h' j i = 0 := by rcases v i with rfl|rfl|rfl|rfl <;> tauto
  unfold delta at w
  exact (add_left_cancel (a:=c*j) (Fin.ext (Int.ofNat_inj.mp (sub_eq_zero.mp w)))).symm

theorem translate_resolution (q : Shape ι) (v : covers q) (p : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (e : q.quad t = 0) (b : 0 < σ) :
    ∀ᶠ n : ℕ in atTop, ∀ (c : Fin n) (h h' : ι → Fin n), h ≠ h' → ∀ j,
      n*(exp (-(σ*n)) + exp (-(σ*n))) < ‖q.quad (fun i => offset c h h' t i j)‖ := by
  obtain ⟨k,C,w,d⟩ := translate_gap q p u e
  filter_upwards [eventually_gt_atTop 0,(decay b 2 (k+1)).eventually_lt_const w]
    with n a z
  intro c h h' f j
  rw [offset_eq]
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ n^k)
  refine lt_of_lt_of_le ?_ (d a _ (delta_bound _ _ _ _) (delta_touches v f _ _))
  rw [pow_succ] at z
  linarith

theorem recovery (q : Shape ι) [Fintype ι] (v : covers q)
    (p : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t)
    (e : q.quad t = 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop, ∀ {z : A}, (z:ℂ) = primitive n →
      ∀ {r : ι → A}, marked n t r → ∀ {g c h}, Labels n z r g c h →
      small (conjugate (probe q n z r c h) g) (allowance n m) (exp (-(σ*n))) ∧
      ∀ h', h' ≠ h → ∀ k : ℕ,
        small (conjugate (probe q n z r c h') g) k (exp (-(σ*n))) → n ≤ k + allowance n m := by
  obtain ⟨σ,l,b⟩ := estimate q u.ne_zero m
  refine ⟨σ,l,?_⟩
  filter_upwards [b,translate_resolution q v p u e l] with n a d
  intro z y r f g c h j
  refine ⟨?_,fun h' t k w => split_lower (Real.exp_pos _).le (Real.exp_pos _).le
    (a y f j h') w (d _ _ _ t)⟩
  simpa only [read_self q e,sub_zero] using a y f j h

end Clock

end Kummer
end FeedbackProof
end
