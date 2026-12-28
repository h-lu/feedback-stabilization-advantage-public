module

public import FeedbackRates.Proofs.WeylResolve

/-!
# Simultaneous rank dichotomy for the complete branch table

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

namespace Weyl
variable {a b s : A} {g : G} {c : Fin n} {h : ι → Fin n}

variable {H J : ι → ℕ} {L : ℕ} {q : Shape ι}

def signature (M : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) (σ : ℝ) (P : Prop) :=
  (P → small M (allowance n m) (exp (-(σ*n)))) ∧
  (¬P → ∀ k : ℕ, small M k (exp (-(σ*n))) → n ≤ k + allowance n m)

def separates (q : Shape ι) (t : ι → ℝ) (n m : ℕ) (δ σ : ℝ) :=
  ∀ {z : A}, (z:ℂ) = primitive n → ∀ {r : ι → A}, marked n t r →
    ∀ {g : G} {H : ι → ℕ}, sends n r H g → short δ n H →
    ∀ J : ι → ℕ, short δ n J →
      signature (conjugate (target q n z r J) g) m σ (q.quad t = 0 ∧ H = J)

theorem separates_of_independent [Fintype ι] (v : covers q) (u : LinearIndependent ℚ t)
    (p : ∀ i, rationalExp (t i)) (m : ℕ) :
    ∃ δ σ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < σ ∧
      ∀ᶠ n : ℕ in atTop, separates q t n m δ σ := by
  obtain ⟨δ,σ,b,e,f,l⟩ := readout q t m
  obtain ⟨y,o,j⟩ := scalar_gap v u p f
  refine ⟨min δ y,σ,lt_min b o,(min_le_left _ _).trans e,f,?_⟩
  filter_upwards [l,j] with n w i
  intro z a r h g H k g₀ J j₀
  have x := w a h k (g₀.mono (min_le_left _ _)) J ((j₀.mono (min_le_left _ _)).le e)
  constructor
  · rintro ⟨s,rfl⟩
    rwa [exact_value s,sub_zero] at x
  intro s d f
  exact split_lower (Real.exp_pos _).le (Real.exp_pos _).le x f
    (fun _ => i H J (g₀.mono (min_le_right _ _)) (j₀.mono (min_le_right _ _)) s)

theorem signature.iff {M : Matrix (Fin n) (Fin n) ℂ} {P : Prop}
    (p : 0 < n) (h : signature M 3 σ P) :
    small M (allowance n 3) (exp (-(σ*n))) ↔ P := by
  refine ⟨fun a => by_contra (fun b => ?_),h.1⟩
  have := h.2 b _ a
  have := tight p
  omega

theorem signature.hard {M : Matrix (Fin n) (Fin n) A} {P : Prop}
    (h : signature (conjugate M g) m σ P) (b : ¬P) : n ≤ M.rank + allowance n m := by
  have w : small (conjugate M g) M.rank (exp (-(σ*n))) := by
    refine ⟨conjugate M g,?_,fun i j => ?_⟩
    case refine_1 =>
      exact (show (conjugate M g).rank ≤ M.rank by
        obtain ⟨a,c,e⟩ := Estimate.factors M
        refine le_trans (sum_rank (fun i l => included g (a i l))
          (fun l j => included g (c l j)) ?_) (Fintype.card_fin _).le
        intro i j
        simp only [conjugate,Matrix.map_apply,e,map_sum,map_mul])
    simp only [sub_self,norm_zero]
    exact (Real.exp_pos _).le
  exact h.2 b _ w

end Weyl

end Clock

end Kummer
end FeedbackProof
end
