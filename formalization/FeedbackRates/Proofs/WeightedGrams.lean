module

public import FeedbackRates.Proofs.GramBounds

/-!
# Log volumes of column-weighted matrices at simultaneous embeddings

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

namespace Estimate

variable {H L : Subgroup G} {B K Y δ : ℝ}

open Matrix
variable [Fintype ι] [Fintype κ]
  {M X E : Matrix ι κ ℂ} {Z : Matrix ι κ A}

variable [DecidableEq ι]

def adjust (M : Matrix ι κ ℂ) (w : κ → ℝ) :=
  Matrix.of (fun i j => M i j * (exp (w j):ℂ))

omit [Fintype κ] in
theorem weight_value (Z : Matrix ι κ A) (w : κ → ℝ) (c : ι ↪ κ) (g : G) :
    ‖((adjust (conjugate Z g) w).submatrix id c).det‖ =
      exp (weight w c) * ‖included g (value Z c)‖ := by
  have e : (adjust (conjugate Z g) w).submatrix id c =
      atPlace (Z.submatrix id c) g * diagonal (fun i => (exp (w (c i)):ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    rfl
  rw [e,det_mul,norm_mul,det_diagonal,norm_prod,← at_det,mul_comm,weight,Real.exp_sum]
  simp only [Complex.norm_real,Real.norm_eq_abs,Real.abs_exp,value]

omit [Fintype κ] in
theorem weight_valid (Z : Matrix ι κ A) (w : κ → ℝ) (c : Choice Z) (g : G) :
    ‖((adjust (conjugate Z g) w).submatrix id c.val).det‖ =
      exp (selected Z w c g) := by
  rw [weight_value,selected,Real.exp_add,Real.exp_log (log_pos_val g c.property)]

def observation (Z : Matrix ι κ A) (w : κ → ℝ) (g : G) :=
  logVolume (adjust (conjugate Z g) w)

theorem observe [Nonempty (Choice Z)] (w : κ → ℝ) (g : G) :
    measured Z w g ≤ observation Z w g ∧
    observation Z w g ≤ measured Z w g + Fintype.card κ / 2 := by
  apply volume_pair
  · intro c
    by_cases f : value Z c = 0
    · rw [weight_value,f,map_zero,norm_zero,mul_zero]; positivity
    rw [weight_valid Z w ⟨c,f⟩]
    exact Real.exp_le_exp.mpr ((readout (Z:=Z) w g).choose_spec _)
  exact ⟨(readout (Z:=Z) w g).choose.val,(weight_valid _ _ _ _).symm.le⟩

theorem observed_gap [Nonempty (Choice Z)] (w : κ → ℝ) (f g : G)
    (e : |measured Z w f - measured Z w g| < Y) :
    |observation Z w f - observation Z w g| < Y + Fintype.card κ / 2 := by
  rw [abs_lt] at e ⊢
  obtain ⟨l,p⟩ := observe (Z:=Z) w f
  obtain ⟨k,q⟩ := observe (Z:=Z) w g
  constructor <;> linarith

theorem compare_grams [H.FiniteIndex] [L.FiniteIndex] (a : G ⧸ H) (l : G ⧸ L)
    {τ : Type} [Fintype τ] {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (I i)] [∀ i, Nonempty (I i)]
    {T : (i : τ) → Matrix (I i) (J i) A} [∀ i, Nonempty (Choice (T i))]
    (b : ∀ i, affordable (T i) B) (w : (i : τ) → J i → ℝ)
    (h : margin H (Fintype.card τ) B < K) (p : margin L (Fintype.card τ) B < K) :
    ∃ g f : G, (g : G ⧸ H) = a ∧ (f : G ⧸ L) = l ∧ ∀ i,
    |observation (T i) (w i) g - observation (T i) (w i) f| <
      Fintype.card (I i) * K + Fintype.card (J i) / 2 := by
  obtain ⟨g,f,u,v,e⟩ := compare_scores a l b w h p
  exact ⟨g,f,u,v,fun i => observed_gap _ _ _ (e i)⟩

end Estimate

end Kummer
end FeedbackProof
end
