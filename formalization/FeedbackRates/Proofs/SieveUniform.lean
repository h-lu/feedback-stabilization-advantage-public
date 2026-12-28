module

public import FeedbackRates.Proofs.SieveRadius

/-!
# A single matrix for a prescribed set of translations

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
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}
variable {E : ℝ} {e : ι → Bool} {Z : Matrix (Fin N) (Fin N) A}

/-- The matrix may depend on the image of the primitive root, but is fixed
before the simultaneous image of the rational radicals is specified. -/
def realizes (t : ι → ℝ) (J : Set (ι → Fin b)) (m N : ℕ) (η σ : ℝ) :=
  ∀ z : A, (z:ℂ) = primitive N → ∀ r : ι → A, marked b t r →
    ∀ c : Fin N, ∃ Z : Matrix (Fin N) (Fin N) A, controlled Z (η*N) ∧
      ∀ (g : G), faces N z g c → ∀ l, tag r g l →
        pattern (conjugate Z g) (allowance N m) (exp (-(σ*N))) (l ∈ J)

theorem for_order (p : 0 < b) (δm : δ = width ι m)
    (ty : 0 < Y) (σp : 0 < σ) (hb : 0 ≤ B)
    (f : ∀ k : ℕ, ∀ z : ℂ, ‖z‖ ≤ radius δ →
      ‖regular z - partialSum k z‖ ≤ B * exp (-(σ*k)))
    (v : Y ≤ δ/2*‖theta‖*b)
    (pay : 40*Y ≤ (σ*δ/2)*b)
    (hh : 39*Y ≤ η*b)
    (a : controlsData t Y)
    (nz : ∀ i, t i ≠ 0) (o : outcome q P t J) :
    ∀ᶠ n : ℕ in atTop, realizes t J m (n*b) η (σ*δ/2) := by
  obtain ⟨L,y⟩ := finite_pack ty b t P
  have dp : 0 < δ := δm.symm ▸ (width_valid ι m).1
  have q₀ := (growing p).eventually (eventually_clear o (by positivity : 0 < σ*δ/2))
  have u := (growing p).eventually (budget ι L m)
  rw [← δm] at u
  filter_upwards [eventually_gt_atTop 0,y,q₀,u,more ty 2,more ty (2/‖theta‖),
    more ty B,more ty (pieces ι),more ty (Fintype.card τ),beats_power ty b 1,
    beats_power ty 1 L] with n d j r₀ cnt h t₀ v₀ p₀ c₀ w f₀
  have e : 0 < n*b := Nat.mul_pos d p
  have e' : ((n*b:ℕ):ℝ) ≤ allowanceE Y n := by simpa only [Nat.cast_mul,pow_one,mul_comm] using w
  rw [one_mul] at f₀
  have w₀ := good_all a d v h t₀
  intro z k r m' c
  refine ⟨panel q n z r c P,
    controlled_panel d e k m' rfl q c h e' f₀ j (fractions a n) w₀ c₀ ?_,?_⟩
  · rw [allowanceE,← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_mul]
    push_cast
    linarith [mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) n)]
  intro g s l t'
  exact panel_pattern d rfl e k m' (labeling d rfl e k s t') nz w₀ j h e' (Real.exp_pos _).le
    c₀ (tail hb v₀ σp f _) o r₀ (accuracy rfl pay p₀) cnt

end Sieve
end Clock

end Kummer
end FeedbackProof
end
