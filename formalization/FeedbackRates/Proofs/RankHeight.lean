module

public import FeedbackRates.Proofs.MatrixFactors

/-!
# Rank transfer with a common denominator across entries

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

def bounded (M : Matrix ι κ ℂ) (B : ℝ) : Prop :=
  ∀ i j, ‖M i j‖ ≤ exp B

def denominator (Z : Matrix ι κ A) (B : ℝ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ exp B ∧ ∀ i j, IsIntegral ℤ ((b:A)*Z i j)

def controlled (Z : Matrix ι κ A) (B : ℝ) : Prop :=
  denominator Z B ∧ ∀ g, bounded (conjugate Z g) B

omit [Fintype ι] [Fintype κ] in
theorem scale_bound {c : ℂ} (e : ‖c‖ ≤ exp Y) (b : bounded X B) :
    bounded (c • X) (B+Y) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,norm_mul,add_comm B,Real.exp_add]
  exact mul_le_mul e (b _ _) (norm_nonneg _) (Real.exp_pos _).le

theorem scale {c : ℂ} (e : ‖c‖ ≤ exp Y) (a : approximates M B K n) :
    approximates (c • M) (B+Y) K n := by
  obtain ⟨X,E,rfl,h,b,s⟩ := a
  refine ⟨c • X,c • E,smul_add _ _ _, (scale_le _ _).trans h,scale_bound e b,?_⟩
  rw [add_sub_right_comm]
  exact scale_bound e s

omit [Fintype ι] [Fintype κ] in
theorem clear (Z : Matrix ι κ A) (b : ℕ) (g : G) :
    conjugate ((b:A) • Z) g = (b:ℂ) • conjugate Z g := by
  ext i j
  simp only [conjugate,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul,map_natCast]

theorem chosen [H.FiniteIndex] (a : G ⧸ H)
    {τ : Type} [Fintype τ] {I J : τ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {Z : (i : τ) → Matrix (I i) (J i) A}
    (h : ∀ i, controlled (Z i) B) (p : 0 ≤ K) (b : 0 ≤ Y)
    (sz : ∀ i, B + B + log (2*(((Z i).rank:ℝ)+1)) ≤ Y)
    (bound : H.index * (Fintype.card τ * Y) < δ*K) :
    ∃ g : G, (g : G ⧸ H) = a ∧ ∀ i n,
      approximates (conjugate (Z i) g) B K n → (1-δ)*((Z i).rank:ℝ) ≤ n := by
  choose u l x e using fun i => (h i).1
  let W := fun i => (u i:A) • Z i
  have R (i) : (W i).rank = (Z i).rank :=
    scale_eq (by exact_mod_cast (l i).ne') _
  have large (i g) : bounded (conjugate (W i) g) (B+B) := by
    dsimp only [W]
    rw [clear]
    exact scale_bound (by simpa using x i) ((h i).2 g)
  obtain ⟨g,r,w⟩ := common a (Z:=W) (fun i _ _ => e i _ _) large p b
    (fun i => by rw [R]; exact sz i) bound
  refine ⟨g,r,fun i n f => ?_⟩
  rw [← R]
  apply w
  rw [show W i = _ from rfl,clear]
  exact scale (by simpa using x i) f

theorem rank_inequality [H.FiniteIndex] (a : G ⧸ H)
    (h : controlled Z B) (p : 0 ≤ K) (b : 0 ≤ B)
    (low : ∀ g : G, (g : G ⧸ H) = a → approximates (conjugate Z g) B K n) :
    ((Z.rank:ℝ) - n)*K ≤ H.index * expense Z.rank (B+B) := by
  obtain ⟨u,l,x,e⟩ := h.1
  have r : ((u:A) • Z).rank = Z.rank := scale_eq (by exact_mod_cast l.ne') _
  rw [← r]
  refine rank_loss (Z:=(u:A) • Z) a (fun _ _ => e _ _) ?_ p (add_nonneg b b) ?_
  · intro g
    rw [clear]
    exact scale_bound (by simpa using x) (h.2 g)
  intro g i
  rw [clear]
  exact scale (by simpa using x) (low _ i)

omit [Fintype ι] [Fintype κ] in
theorem hadamard_bound (e : bounded M B) (h : bounded X Y) : bounded (M ⊙ X) (B+Y) := by
  intro i j
  rw [hadamard_apply,norm_mul,Real.exp_add]
  exact mul_le_mul (e i j) (h i j) (norm_nonneg _) (Real.exp_pos _).le

theorem hadamard_close (h : bounded X Y) (e : approximates M B K n) :
    approximates (X ⊙ M) (Y+B) K (X.rank*n) := by
  obtain ⟨U,V,rfl,k,f,g⟩ := e
  refine ⟨X ⊙ U,X ⊙ V,?_,(hadamard_rank _ _).trans (Nat.mul_le_mul_left _ k),
    hadamard_bound h f,?_⟩
  · ext i j
    simp [mul_add]
  rw [add_sub_assoc]
  exact hadamard_bound h g

end Estimate

end Kummer
end FeedbackProof
end
