module

public import FeedbackRates.Proofs.IntegralBlocks
public import FeedbackRates.Proofs.Scalar

/-!
# Products and maximum norm tests for two simultaneous matrix blocks

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Direct
open Block
variable {A : Family m d} {B : Family m k} {P : Mat d} {Q : Mat k} {x : Vec d} {y : Vec k} {s : ℝ}

def diag (P : Mat d) (Q : Mat k) : Mat (d+k) :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks P 0 0 Q)

def pair (A : Family m d) (B : Family m k) : Family m (d+k) := fun i => diag (A i) (B i)

@[simp] theorem diag_left (i j : Fin d) :
    diag P Q (Fin.castAdd k i) (Fin.castAdd k j) = P i j := by simp [diag]

@[simp] theorem diag_right (i j : Fin k) :
    diag P Q (Fin.natAdd d i) (Fin.natAdd d j) = Q i j := by simp [diag]

theorem pair_inj (A : Family m d) (h : Function.Injective B) :
    Function.Injective (pair A B) := by
  intro i j p
  apply h
  ext a b
  simpa [pair] using congrArg (fun T : Mat (d+k) => T (Fin.natAdd d a) (Fin.natAdd d b)) p

theorem pair_rat (h : rational A) (g : rational B) : rational (pair A B) := by
  intro i j l
  induction j using Fin.addCases <;> induction l using Fin.addCases
  · simpa [pair] using h i _ _
  · exact ⟨0,by simp [pair,diag]⟩
  · exact ⟨0,by simp [pair,diag]⟩
  simpa [pair] using g i _ _

theorem pair_put (A : Family m d) (B : Family m k) (u : Slot m d) (t : ℝ) :
    pair (put A u t) B = put (pair A B) (u.1, Fin.castAdd k u.2.1,Fin.castAdd k u.2.2) t := by
  ext i j l
  induction j using Fin.addCases <;> induction l using Fin.addCases <;>
    simp [pair,diag,put,Prod.ext_iff]

theorem norm_append (x : Vec d) (y : Vec k) :
    ‖Fin.append x y‖ = max ‖x‖ ‖y‖ := by
  apply le_antisymm
  · apply (split_le (le_max_of_le_left (norm_nonneg x))).mpr
    exact ⟨le_max_left _ _,fun i => (coord_pi y i).trans (le_max_right _ _)⟩
  have b := (split_le (x := x) (y := y) (norm_nonneg _)).mp le_rfl
  exact max_le b.1 ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    by simpa using b.2 i)

theorem act (P : Mat d) (Q : Mat k) (x : Vec d) (y : Vec k) :
    (diag P Q).mulVec (Fin.append x y) =
      Fin.append (P.mulVec x) (Q.mulVec y) := by
  ext i
  induction i using Fin.addCases <;>
    simp [Matrix.mulVec,dotProduct,Fin.sum_univ_add,diag]

theorem pair_act (A : Family m d) (B : Family m k) (w : Word m) (x : Vec d) (y : Vec k) :
    (prod (pair A B) w).mulVec (Fin.append x y) =
      Fin.append ((prod A w).mulVec x) ((prod B w).mulVec y) := by
  induction w generalizing x y with
  | nil => simp
  | cons i w ih =>
    simp only [prod_cons,← Matrix.mulVec_mulVec]
    rw [pair,act,ih]

theorem pair_prod (A : Family m d) (B : Family m k) (w : Word m) :
    prod (pair A B) w = diag (prod A w) (prod B w) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  obtain ⟨x,y,rfl⟩ := split_vec z
  rw [pair_act,act]

variable [NeZero d] [NeZero k]

theorem diag_op (P : Mat d) (Q : Mat k) :
    op (fun z => ‖z‖) (diag P Q) =
      max (op (fun x => ‖x‖) P) (op (fun y => ‖y‖) Q) := by
  apply le_antisymm
  · apply pi_norm.op_le
    intro z
    obtain ⟨x,y,rfl⟩ := split_vec z
    rw [act,norm_append,norm_append,max_le_iff]
    exact ⟨(pi_norm.apply_le P x).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _)
      (norm_nonneg _) (le_max_of_le_left (pi_norm.op_nn _))),
      (pi_norm.apply_le Q y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (norm_nonneg _) (le_max_of_le_right (pi_norm.op_nn _)))⟩
  rw [max_le_iff]
  constructor
  · apply pi_norm.op_le
    intro x
    simpa [act,norm_append] using pi_norm.apply_le (diag P Q) (Fin.append x 0)
  apply pi_norm.op_le
  intro y
  simpa [act,norm_append] using pi_norm.apply_le (diag P Q) (Fin.append 0 y)

variable [NeZero m]

theorem lower (A : Family m d) (B : Family m k) :
    max (F A) (F B) ≤ F (pair A B) ∧ max (L A) (L B) ≤ L (pair A B) := by
  constructor
  · rw [max_le_iff]
    constructor
    · by_contra! h
      have p := (F_nn _).trans_lt h
      apply lt_irrefl (F A)
      apply (F_iff pi_norm p).mpr
      intro x hx
      obtain ⟨w,n,a⟩ := F_contract pi_norm h _ (split_unit (k := k) hx)
      simp only [pair_act,norm_append,max_lt_iff] at a
      exact ⟨w,n,a.1⟩
    by_contra! h
    have p := (F_nn _).trans_lt h
    apply lt_irrefl (F B)
    apply (F_iff pi_norm p).mpr
    intro y hy
    obtain ⟨w,n,a⟩ := F_contract pi_norm h (Fin.append 0 y) (by simp [norm_append,hy])
    exact ⟨w,n,by simpa [pair_act,norm_append] using a⟩
  by_contra! h
  have p := (L_nn _).trans_lt h
  obtain ⟨w,n,a⟩ := (L_iff pi_norm p).mp h
  rw [pair_prod,diag_op,max_lt_iff] at a
  exact (max_lt_iff.mpr ⟨(L_iff pi_norm p).mpr ⟨w,n,a.1⟩,
    (L_iff pi_norm p).mpr ⟨w,n,a.2⟩⟩).false

end Direct
end FeedbackProof
end
