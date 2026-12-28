module

public import FeedbackRates.Proofs.SieveUniform

/-!
# Interpolation of every subset with a fixed exponent and arbitrarily small height slope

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

theorem arbitrary (q : Shape ι) (h : covers q) (a : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (d : q.quad t = 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ J : Set (ι → Fin b), realizes t J m (n*b) η σ := by
  classical
  obtain ⟨Y,y,j⟩ := sizes a
  let δ := width ι m
  have v : 0 < δ := (width_valid ι m).1
  obtain ⟨w,p⟩ := radius_bounds v (width_valid ι m).2
  obtain ⟨s,B,t₀,hb,f⟩ := taylor_uniform w p
  refine ⟨s*δ/2,by positivity,fun η he => ?_⟩
  have z := norm_pos_iff.mpr theta_ne
  have k : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    (k.const_mul_atTop (by positivity : 0 < δ/2*‖theta‖)).eventually (eventually_ge_atTop Y),
    (k.const_mul_atTop (by positivity : 0 < s*δ/2)).eventually (eventually_ge_atTop (40*Y)),
    (k.const_mul_atTop he).eventually (eventually_ge_atTop (39*Y))]
    with b pb r l g
  refine eventually_all.mpr fun J => ?_
  obtain ⟨τ,u',P,e⟩ := choose h a u d J
  exact for_order (m:=m) (q:=q) (P:=P) pb rfl y t₀ hb f r l g j u.ne_zero e

omit [Fintype ι] in
theorem pattern.exact {p : Prop} (f : pattern M m ε p) (v : 0 ≤ ε) (i : ¬ p) :
    N ≤ M.rank + m := f.2 i _ ⟨M,le_rfl,fun _ _ => by simpa using v⟩

theorem every (q : Shape ι) (h : covers q) (a : ∀ i, rationalExp (t i))
    (u : LinearIndependent ℚ t) (d : q.quad t = 0) (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ η : ℝ, 0 < η → ∀ᶠ b : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ z : A, (z:ℂ) = primitive (n*b) → ∀ r : ι → A, marked b t r →
      ∀ (c : Fin (n*b)) (D : (ι → Fin b) → Prop),
        ∃ Z : Matrix (Fin (n*b)) (Fin (n*b)) A, controlled Z (η*(n*b:ℕ)) ∧
          ∀ g : G, faces (n*b) z g c → ∀ l, tag r g l →
            (D l → small (conjugate Z g) (allowance (n*b) m) (exp (-(σ*(n*b:ℕ))))) ∧
            (¬D l → ∀ k, small (conjugate Z g) k (exp (-(σ*(n*b:ℕ)))) →
              n*b ≤ k + allowance (n*b) m) := by
  obtain ⟨s,e,f⟩ := arbitrary q h a u d m
  refine ⟨s,e,fun η p => ?_⟩
  filter_upwards [f η p] with b y
  filter_upwards [y] with n y
  exact fun z k r w c D => y {l | D l} z k r w c

end Sieve
end Clock

end Kummer
end FeedbackProof
end
