module

public import FeedbackRates.Proofs.ClockPairCriterion

/-!
# Transport of the paired test and the stabilizer of the squares of the radicals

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

def mirror (τ : G) := starAlg * τ * starAlg

theorem mirror_apply (τ : G) (x : A) :
    mirror τ x = starAlg (τ (starAlg x)) := rfl

theorem cycl_mirror (a : cycl n τ) : cycl n (mirror τ) := by
  intro x e
  rw [mirror_apply,a _ (by rw [← map_pow,e,map_one]),star_star]

theorem faces.mult (p : 0 < n) (a : (z:ℂ) = primitive n) (l : faces n z g c)
    (d : cycl n τ) : faces n z (τ*g) c := by
  have e : z^n = 1 := by
    apply Subtype.ext
    rw [IntermediateField.coe_pow,a,(is_primitive p).pow_eq_one,IntermediateField.coe_one]
  rw [faces,inc_apply,AlgEquiv.mul_apply,d _ (by rw [← map_pow,e,map_one])]
  exact l

theorem mult_radical (x : pure n w) (a : cycl n τ) (g : G) :
    (τ*g) w = scalar n (phase x g) * τ w := by
  rw [AlgEquiv.mul_apply,phase_eq x g,map_mul,a _ (scalar_pow _)]

theorem same_mirror (p : 0 < n) (a : cycl n τ) (u : marked n t r) (g : G) :
    same r (τ*g) (mirror τ * g) ↔ ∀ i, τ (r i ^ 2) = r i ^ 2 := by
  apply forall_congr'
  intro i
  have d := (u i).1
  rw [mult_radical d a,mult_radical d (cycl_mirror a),mul_right_inj' (scalar_ne _),
    mirror_apply,d.2.1,star_ratio τ _ p d.1 d.2.1 d.2.2,eq_div_iff (by exact (map_ne_zero_iff τ τ.injective).mpr d.1),
    map_pow,sq (τ (r i))]

theorem twist_map (Z : Matrix (Fin n) (Fin n) A) (g f τ : G) :
    (twisted Z g f).map τ = twisted Z (τ*g) (mirror τ*f) := by
  ext i j
  simp only [twisted,Matrix.map_apply,Matrix.sub_apply,map_sub,AlgEquiv.mul_apply,mirror_apply,
    star_star]

theorem pair_map (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (c : Fin n) (g f τ : G) :
    (pair q n z r c g f).map τ = pair q n z r c (τ*g) (mirror τ*f) := by
  simp only [pair,test,Matrix.map_sub _ (map_sub τ),Matrix.map_mul,twist_map]

theorem pair_at (q : Shape ι) (n : ℕ) (z : A) (r : ι → A) (c : Fin n) (g f τ : G) :
    conjugate (pair q n z r c g f) τ = observed q n z r c (τ*g) (mirror τ*f) := by
  rw [observed,← pair_map]
  rfl

theorem resolves.exact (p : 0 < n) {q : Shape ι} (a : (z:ℂ) = primitive n)
    (u : marked n t r) (b : resolves q n z r 3 σ) (l : faces n z g c) (e : cycl n τ) :
    small (conjugate (pair q n z r c g g) τ) (allowance n 3) (exp (-(σ*n))) ↔
      ∀ i, τ (r i ^ 2) = r i ^ 2 := by
  have d := b _ _ _ (l.mult p a e) (l.mult p a (cycl_mirror e))
  rw [pair_at,← same_mirror p e u g]
  refine ⟨fun h => by_contra fun k => ?_,d.1⟩
  have := d.2 k _ h
  have := tight p
  omega

end Clock

end Kummer
end FeedbackProof
end
