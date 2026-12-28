module

public import FeedbackRates.Proofs.TableRank

/-!
# Transferring bounds on phase ranks to algebraic exponential matrices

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

variable {τ : Type} [Fintype τ] {s : τ → ℝ} {f : τ → A}
  {a : ι → κ → τ → ℕ} {u : ι → ℝ} {v : κ → ℝ}

variable {Z' : Matrix ι κ A} {σ : ℝ}

omit [Fintype ι] [Fintype κ] in
theorem controlled.mono (h : controlled Z Y) (e : Y ≤ B) : controlled Z B := by
  obtain ⟨⟨d,p,l,f⟩,b⟩ := h
  exact ⟨⟨d,p,l.trans (Real.exp_le_exp.mpr e),f⟩,
    fun g i j => (b g i j).trans (Real.exp_le_exp.mpr e)⟩

omit [Fintype ι] [Fintype κ] in
theorem conjugate_hadamard (Z Z' : Matrix ι κ A) (g : G) :
    conjugate (Z ⊙ Z') g = conjugate Z g ⊙ conjugate Z' g := by
  ext i j
  simp only [conjugate,Matrix.map_apply,hadamard_apply,map_mul]

omit [Fintype ι] [Fintype κ] in
theorem controlled.hadamard (h : controlled Z Y) (e : controlled Z' B) :
    controlled (Z ⊙ Z') (Y+B) := by
  obtain ⟨⟨d,p,l,f⟩,b⟩ := h
  obtain ⟨⟨d',p',l',f'⟩,b'⟩ := e
  refine ⟨⟨d*d',Nat.mul_pos p p',?_,?_⟩,fun g => ?_⟩
  · rw [Nat.cast_mul,Real.exp_add]
    exact mul_le_mul l l' (Nat.cast_nonneg _) (Real.exp_pos _).le
  · intro i j
    rw [Nat.cast_mul,hadamard_apply,mul_mul_mul_comm]
    exact (f i j).mul (f' i j)
  rw [conjugate_hadamard]
  exact hadamard_bound (b g) (b' g)

omit [Fintype ι] [Fintype κ] in
theorem controlled.nonnegative (h : controlled Z Y) : 0 ≤ Y := by
  obtain ⟨d,p,l,_⟩ := h.1
  exact Real.one_le_exp_iff.mp (le_trans (by exact_mod_cast p : (1:ℝ) ≤ d) l)

omit [Fintype ι] [Fintype κ] in
theorem guarded (e : controlled Z Y) (d : marked n s f) (p : 0 < n) (g : G) :
    bounded (conjugate Z g ⊙ twistTable n s f a g) Y := by
  intro i j
  rw [hadamard_apply,norm_mul,unit_twist p d,mul_one]
  exact e.2 _ _ _

def phaseRank (Z : Matrix ι κ A) (n : ℕ) (s : τ → ℝ) (f : τ → A)
    (a : ι → κ → τ → ℕ) (g : G) :=
  (conjugate Z g ⊙ twistTable n s f a g).rank

theorem approximation (h : controlled Z Y) (d : marked n s f) (p : 0 < n)
    (w : ∀ i j, pairing n s (a i j) = u i * v j)
    (c : cost s B) (b : ∀ i j l, a i j l ≤ D*n)
    (t : 0 ≤ σ) (k : ℕ) (g : G) :
    approximates (conjugate (Z ⊙ radicalTable f a) g) (Y+exp σ*(D*B)) (σ*k)
      (phaseRank Z n s f a g * k) := by
  rw [conjugate_hadamard,split w,← hadamard_assoc]
  apply twist t _ k (guarded h d p g)
  intro i j
  rw [← w]
  exact mul_le_mul_of_nonneg_left (pair_bound p c (b i j)) (Real.exp_pos _).le

theorem transfer [H.FiniteIndex] (l : G ⧸ H)
    (h : controlled Z Y) (d : marked n s f) (p : 0 < n)
    (w : ∀ i j, pairing n s (a i j) = u i * v j)
    (c : cost s B) (b : ∀ i j q, a i j q ≤ D*n) (t : 0 ≤ σ) (k : ℕ)
    (localRank : ∀ g : G, (g : G ⧸ H) = l → phaseRank Z n s f a g ≤ m) :
    (((Z ⊙ radicalTable f a).rank:ℝ) - ↑(m*k))*(σ*k) ≤ H.index *
      expense (Z ⊙ radicalTable f a).rank (2*(Y+exp σ*(D*B))) := by
  have b0 := c.1
  have y0 := h.nonnegative
  have v := (paid p d c b).mono (le_mul_of_one_le_left (by positivity) (Real.one_le_exp t))
  rw [two_mul]
  apply rank_inequality l (h.hadamard v) (by positivity) (by positivity)
  intro g e
  obtain ⟨X,E,r,i,j,y⟩ := approximation h d p w c b t k g
  exact ⟨X,E,r,i.trans (Nat.mul_le_mul_right k (localRank g e)),j,y⟩

theorem favorable [H.FiniteIndex] (l : G ⧸ H)
    (h : controlled Z Y) (d : marked n s f) (p : 0 < n)
    (w : ∀ i j, pairing n s (a i j) = u i * v j)
    (c : cost s B) (b : ∀ i j q, a i j q ≤ D*n) (t : 0 ≤ σ) (k : ℕ)
    (bound : H.index * (2*(Y+exp σ*(D*B)) +
      log (2*(((Z ⊙ radicalTable f a).rank:ℝ)+1))) < δ*(σ*k)) :
    ∃ g : G, (g : G ⧸ H) = l ∧
      (1-δ)*((Z ⊙ radicalTable f a).rank:ℝ) ≤ ↑(phaseRank Z n s f a g * k) := by
  have b0 := c.1
  have y0 := h.nonnegative
  have v := (paid p d c b).mono (le_mul_of_one_le_left (by positivity) (Real.one_le_exp t))
  let R := (Z ⊙ radicalTable f a).rank
  have q : 0 ≤ log (2*((R:ℝ)+1)) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) R])
  let W := fun _ : Unit => Z ⊙ radicalTable f a
  rw [two_mul] at bound
  obtain ⟨g,x,j⟩ := chosen (Z:=W) (δ:=δ) l (fun _ => h.hadamard v)
    (K:=σ*k) (Y:=(Y+exp σ*(D*B))+(Y+exp σ*(D*B)) + log (2*((R:ℝ)+1)))
    (by positivity) (by positivity) (fun _ => le_rfl) (by simpa [R] using bound)
  exact ⟨g,x,j () _ (approximation h d p w c b t k g)⟩

end Estimate

end Kummer
end FeedbackProof
end
