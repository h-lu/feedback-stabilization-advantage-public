module

public import FeedbackRates.Proofs.Coupling

/-!
# Affinity of products at a fixed strictly upper entry

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace One
open Couple Pivot
variable {A : Family 2 d} {a b : Fin d} {u : Slot 2 d} {w X Y : Word 2}
  {l x : Vec d} {s t : ℝ}

theorem same (A : Family 2 d) (t : ℝ) {i : Fin 2} {j k : Fin d} (n : (i,j,k) ≠ u) :
    put A u t i j k = A i j k := by simp [put,n]

theorem same_diag (h : u.2.1 < u.2.2) (A : Family 2 d) (t : ℝ) (i : Fin 2) (j : Fin d) :
    put A u t i j j = A i j j := same A t (by intro e; rw [← e] at h; exact lt_irrefl j h)

theorem triangular (h : u.2.1 < u.2.2) (g : upper A) (t : ℝ) : upper (put A u t) := by
  intro i j k l
  rw [same A t, g i j k l]
  intro e; rw [← e] at h; exact l.not_ge h.le

theorem same_det (h : u.2.1 < u.2.2) (g : upper A) (t : ℝ) (i : Fin 2) :
    (put A u t i).det = (A i).det := by
  rw [Matrix.det_of_isUpperTriangular (show (put A u t i).IsUpperTriangular from
    triangular h g t i),Matrix.det_of_isUpperTriangular (show (A i).IsUpperTriangular from g i)]
  simp only [same_diag h]

theorem critical_put (h : u.2.1 < u.2.2) (g : critical A a b) (t : ℝ) :
    critical (put A u t) a b := by
  refine ⟨fun i => by rw [same_det h g.2.1]; exact g.1 i,triangular h g.2.1 t,g.2.2.1,?_⟩
  simpa only [optimum,roof,line,same_diag h] using g.2.2.2

theorem same_word (h : u.2.1 < u.2.2) (g : upper A) (t : ℝ) (w : Word 2) (i : Fin d) :
    prod (put A u t) w i i = prod A w i i := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [prod_cons,prod_cons,diagonal_mul (triangular_prod (triangular h g t) w)
      (triangular h g t j),diagonal_mul (triangular_prod g w) (g j),ih,same_diag h]

theorem early_column (g : upper A) (t : ℝ) (w : Word 2) (i j : Fin d) (b : j < u.2.2) :
    prod (put A u t) w i j = prod A w i j := by
  induction w generalizing j with
  | nil => simp
  | cons p w ih =>
    rw [prod_cons,prod_cons,Matrix.mul_apply,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    have n : (p,k,j) ≠ u := fun e => b.ne (congrArg (fun z : Slot 2 d => z.2.2) e)
    rw [same A t n]
    rcases le_or_gt k j with h|h
    · rw [ih k (h.trans_lt b)]
    rw [g p k j h,mul_zero,mul_zero]

theorem affine (h : u.2.1 < u.2.2) (g : upper A) (t : ℝ) (w : Word 2) (i j : Fin d) :
    prod (put A u t) w i j = (1-t)*prod (put A u 0) w i j + t*prod (put A u 1) w i j := by
  induction w generalizing j with
  | nil => simp only [prod_nil]; ring
  | cons p w ih =>
    simp only [prod_cons,Matrix.mul_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : (p,k,j) = u
    · have b : k < u.2.2 := by rw [← e] at h ⊢; exact h
      rw [early_column g t w i k b,early_column g 0 w i k b,early_column g 1 w i k b]
      simp [put,e,mul_comm]
    rw [same A t e,same A 0 e,same A 1 e,ih k]
    ring

theorem normalized_affine (h : u.2.1 < u.2.2) (g : upper A)
    (t : ℝ) (w : Word 2) (a b : Fin d) :
    D (put A u t) a b w a b = (1-t)*D (put A u 0) a b w a b + t*D (put A u 1) a b w a b := by
  simp only [D,keep,mask,Matrix.of_apply,frac_val,same_word h g]
  split
  · rw [affine h g t]
    ring
  ring

theorem new_data (h : u.2.1 < u.2.2) (g : critical A a b) (z : Data A a b X Y l x)
    (t : ℝ) : ∃ l' x', signData (put A u t) a b X Y l' x' := by
  have v := critical_put h g t
  apply make v.1 v.2.1 v.2.2.1
  · simpa only [dominant,same_word h g.2.1] using z.dx
  · simpa only [dominant,same_word h g.2.1] using z.dy
  · simpa only [ratio,same_word h g.2.1] using z.high
  · simpa only [ratio,same_word h g.2.1] using z.pos
  simpa only [ratio,same_word h g.2.1] using z.low

end One
end FeedbackProof
end
