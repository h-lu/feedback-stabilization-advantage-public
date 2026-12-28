module

public import FeedbackRates.Proofs.ClockPairEstimate

/-!
# Resolving two embeddings over a given embedding of the cyclotomic field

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

variable {f τ : G} {Z W : Matrix (Fin n) (Fin n) A}

def faces (n : ℕ) (z : A) (g : G) (c : Fin n) :=
  included g z = primitive n ^ c.val

def same (r : ι → A) (g f : G) := ∀ i, g (r i) = f (r i)

theorem faces.labels (e : faces n z g c) (p : 0 < n)
    (a : (z:ℂ) = primitive n) (u : marked n t r) :
    ∃ h, Labels n z r g c h := by
  obtain ⟨c',v,d⟩ := Clock.labels p a u g
  have : c = c' := Fin.ext ((is_primitive p).pow_inj c.isLt c'.isLt
    (Eq.trans (Eq.symm e) d.1))
  exact this.symm ▸ (show ∃ h, Labels n z r g c' h from ⟨v,d⟩)

theorem compare_labels (p : 0 < n) (u : marked n t r)
    (a : Labels n z r g c h) (b : Labels n z r f c h') :
    same r g f ↔ h = h' := by
  constructor
  · intro e
    ext1 i
    have l := a.2.2 i
    rw [inc_apply,e i,← inc_apply,b.2.2] at l
    have y : (r i:ℂ) ≠ 0 := by rw [(u i).2]; simp
    exact Fin.ext ((is_primitive p).pow_inj (h i).isLt (h' i).isLt (mul_right_cancel₀ y l.symm))
  rintro rfl i
  exact Subtype.ext ((a.2.2 i).trans (b.2.2 i).symm)

theorem twice_values (p : ∀ i, rationalExp (t i)) : ∀ i, rationalExp (twice t i) := by
  intro i
  obtain ⟨q,d⟩ := p i
  exact ⟨q*q,by rw [twice,two_mul,Real.exp_add,d,Rat.cast_mul]⟩

theorem twice_independent (p : LinearIndependent ℚ t) : LinearIndependent ℚ (twice t) := by
  let a : ℚˣ := Units.mk0 2 (by norm_num)
  have e : twice t = (fun _ : ι => a) • t := by
    funext i
    change 2*t i = (2:ℚ) • t i
    rw [Rat.smul_def,Rat.cast_ofNat]
  rw [e]
  exact p.units_smul _

theorem double_quad (q : Shape ι) : q.quad (twice t) = 2^2 * q.quad t :=
  q.quad_scale _ _

def resolves (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (m : ℕ) (σ : ℝ) :=
  ∀ (g f : G) (c : Fin n), faces n z g c → faces n z f c →
    (same r g f → small (observed q n z r c g f) (allowance n m) (exp (-(σ*n)))) ∧
    (¬same r g f → ∀ k, small (observed q n z r c g f) k (exp (-(σ*n))) →
      n ≤ k + allowance n m)

theorem resolves_of_zero (q : Shape ι) [Fintype ι] (v : covers q)
    (p : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t)
    (e : q.quad t = 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ n : ℕ in atTop, ∀ {z : A}, (z:ℂ) = primitive n →
      ∀ {r : ι → A}, marked n t r → resolves q n z r m σ := by
  obtain ⟨σ,l,b⟩ := paired_estimate q u.ne_zero m
  have w : q.quad (twice t) = 0 := by rw [double_quad,e,mul_zero]
  refine ⟨σ,l,?_⟩
  filter_upwards [b,eventually_gt_atTop 0,
    translate_resolution q v (twice_values p) (twice_independent u) w l]
    with n y i x
  intro z d r j g f c a a'
  obtain ⟨h,s⟩ := a.labels i d j
  obtain ⟨h',s'⟩ := a'.labels i d j
  have b := y d j s s'
  rw [compare_labels i j s s']
  constructor
  · rintro rfl
    simpa only [read_self q w,sub_zero] using b
  intro e k v
  exact split_lower (Real.exp_pos _).le (Real.exp_pos _).le b v (x _ _ _ (Ne.symm e))

end Clock

end Kummer
end FeedbackProof
end
