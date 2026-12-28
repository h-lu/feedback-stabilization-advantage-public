module

public import FeedbackRates.Proofs.Transform

/-!
# Block action and coordinate norms for scalar extensions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Block
variable {A : Family m d} {r : Fin m → Vec k} {a b s t : ℝ} {w : Word m} {x : Vec d} {y : Vec k} {q : Bool}

def side (r : Fin m → Vec k) (w : Word m) (j : Fin k) := (w.map (fun i => r i j)).prod

theorem side_append (r : Fin m → Vec k) (w v : Word m) (j : Fin k) :
    side r (w ++ v) j = side r w j * side r v j := by simp [side]

theorem left (A : Family m d) (r : Fin m → Vec k) (i : Fin m) (j l : Fin d) :
    extend A r i (Fin.castAdd k j) (Fin.castAdd k l) = A i j l := by
  simp [extend,Matrix.reindex_apply]

theorem upper_extend (h : upper A) (r : Fin m → Vec k) : upper (extend A r) := by
  intro i j l
  induction j using Fin.addCases <;> induction l using Fin.addCases
  · intro lt
    rw [left]
    exact h i _ _ lt
  · simp [extend,Matrix.reindex_apply]
  · simp [extend,Matrix.reindex_apply]
  intro lt
  simp [extend,Matrix.reindex_apply,(Fin.natAdd_lt_natAdd_iff _).mp lt |>.ne']

theorem rational_extend (h : rational A) (p : ∀ i j, ∃ u : ℚ, r i j = u) :
    rational (extend A r) := by
  intro i j l
  induction j using Fin.addCases <;> induction l using Fin.addCases
  · rw [left]; exact h _ _ _
  · exact ⟨0,by simp [extend,Matrix.reindex_apply]⟩
  · exact ⟨0,by simp [extend,Matrix.reindex_apply]⟩
  simp only [extend,Matrix.reindex_apply,Matrix.submatrix_apply,finSumFinEquiv_symm_apply_natAdd,
    Matrix.fromBlocks_apply₂₂,Matrix.diagonal_apply]
  split
  · exact p _ _
  exact ⟨0,by simp⟩

theorem regular_extend (h : regular A) (p : ∀ i j, r i j ≠ 0) : regular (extend A r) := by
  intro i
  unfold extend
  rw [Matrix.det_reindex_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal]
  exact mul_ne_zero (h i) (Finset.prod_ne_zero_iff.mpr fun _ _ => p _ _)

theorem injective_extend (h : Function.Injective A) (r : Fin m → Vec k) :
    Function.Injective (extend A r) := by
  intro i j e
  apply h
  ext a b
  rw [← left A r i,← left A r j,e]

theorem split_word (A : Family m d) (r : Fin m → Vec k) (w : Word m) (x : Vec d) (y : Vec k) :
    (prod (extend A r) w).mulVec (Fin.append x y) =
      Fin.append ((prod A w).mulVec x) (fun j => side r w j * y j) := by
  induction w generalizing x y with
  | nil => simp [side]
  | cons i w ih =>
    have e : (extend A r i).mulVec (Fin.append x y) =
        Fin.append ((A i).mulVec x) (fun j => r i j * y j) := by
      ext j
      induction j using Fin.addCases <;>
        simp [Matrix.mulVec,dotProduct,Fin.sum_univ_add,extend,Matrix.reindex_apply,
          Matrix.diagonal_apply]
    rw [prod_cons,← Matrix.mulVec_mulVec,e,ih,prod_cons,← Matrix.mulVec_mulVec]
    congr 1
    ext j
    simp [side,mul_assoc,mul_left_comm]

theorem split_vec (z : Vec (d+k)) :
    ∃ (x : Vec d) (y : Vec k), z = Fin.append x y := by
  refine ⟨fun i => z (Fin.castAdd k i),fun j => z (Fin.natAdd d j),?_⟩
  ext i
  induction i using Fin.addCases <;> simp

theorem split_lt (ps : 0 < s) :
    ‖Fin.append x y‖ < s ↔ ‖x‖ < s ∧ ∀ j, |y j| < s := by
  simp only [pi_norm_lt_iff ps,Real.norm_eq_abs]
  constructor
  · exact fun h => ⟨fun i => by simpa using h (Fin.castAdd k i),
      fun j => by simpa using h (Fin.natAdd d j)⟩
  rintro ⟨a,b⟩ i
  induction i using Fin.addCases with
  | left i => simpa using a i
  | right j => simpa using b j

theorem split_le (ps : 0 ≤ s) :
    ‖Fin.append x y‖ ≤ s ↔ ‖x‖ ≤ s ∧ ∀ j, |y j| ≤ s := by
  simp only [pi_norm_le_iff_of_nonneg ps,Real.norm_eq_abs]
  constructor
  · exact fun h => ⟨fun i => by simpa using h (Fin.castAdd k i),
      fun j => by simpa using h (Fin.natAdd d j)⟩
  rintro ⟨a,b⟩ i
  induction i using Fin.addCases with
  | left i => simpa using a i
  | right j => simpa using b j

theorem split_unit (hx : ‖x‖ = 1) : ‖Fin.append x (1 : Vec k)‖ = 1 := by
  apply le_antisymm ((split_le zero_le_one).mpr ⟨hx.le,by simp⟩)
  exact hx.ge.trans ((split_le (x := x) (y := (1 : Vec k)) (norm_nonneg _)).mp le_rfl).1

end Block
end FeedbackProof
end
