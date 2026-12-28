module

public import FeedbackRates.Proofs.Diagonal
public import FeedbackRates.Proofs.Frequencies

/-!
# Diagonal log costs and arbitrary letter counts

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Tri
open Real (exp log)
variable {A : Family m d} {B : Family 2 d} {p q x t s u : ℝ} {a b j : Fin d} {w v : Word m}

theorem nz (r : regular A) (h : upper A) (i : Fin m) (j : Fin d) : A i j j ≠ 0 := by
  intro z
  apply r i
  rw [Matrix.det_of_isUpperTriangular (show (A i).IsUpperTriangular from h i)]
  exact Finset.prod_eq_zero (Finset.mem_univ j) z

theorem abs_pos' (r : regular A) (h : upper A) (i : Fin m) (j : Fin d) :
    0 < |A i j j| := abs_pos.mpr (nz r h i j)

theorem diag_exp (r : regular A) (h : upper A) (w : Word m) (j : Fin d) :
    |prod A w j j| = exp (cost (fun i => log |A i j j|) w) := by
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    rw [prod_cons,diagonal_mul (triangular_prod h w) (h i),abs_mul,ih]
    simp only [cost,List.map_cons,List.sum_cons,Real.exp_add,Real.exp_log (abs_pos' r h i j),mul_comm]

theorem diag_pos (r : regular A) (h : upper A) (w : Word m) (j : Fin d) :
    0 < |prod A w j j| := (diag_exp r h w j).symm ▸ Real.exp_pos _

theorem cost_count (c : Vec m) (w : Word m) :
    cost c w = ∑ i, (w.count i : ℝ) * c i := by
  induction w with
  | nil => simp [cost]
  | cons j w ih =>
    rw [show cost c (j::w) = c j + cost c w from rfl,ih]
    simp [List.count_cons,ite_mul,add_mul,Finset.sum_add_distrib,add_comm]

theorem counts (w : Word m) : ∑ i, (w.count i : ℝ) = w.length := by
  simpa [cost] using (cost_count (fun _ => 1) w).symm

theorem prescribe (n : Fin m → ℕ) : ∃ w : Word m, ∀ i, w.count i = n i := by
  have go (S : Finset (Fin m)) : ∃ w : Word m, ∀ i, w.count i = if i ∈ S then n i else 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨[],by simp⟩
    | @insert j S hj ih =>
      obtain ⟨w,h⟩ := ih
      refine ⟨List.replicate (n j) j ++ w,fun i => ?_⟩
      by_cases e : i = j
      · simp [e,h,hj]
      simp [e,Ne.symm e,h,List.count_replicate]
  simpa using go Finset.univ

def empirical (w : Word m) (i : Fin m) := (w.count i : ℝ) / w.length

theorem empirical_mem (nw : w ≠ []) : empirical w ∈ frequencies m :=
  ⟨fun _ => by unfold empirical; positivity,by
    simp only [empirical,← Finset.sum_div,counts,div_self (Plane.length_pos nw).ne']⟩

theorem word_cost (A : Family m d) (w : Word m) (j : Fin d) :
    diagCost A (empirical w) j = cost (fun i => log |A i j j|) w / w.length := by
  simp only [diagCost,empirical,cost_count,div_mul_eq_mul_div,Finset.sum_div]

theorem two_exp (r : regular B) (h : upper B) {v : Word 2} (nv : v ≠ []) (j : Fin d) :
    |prod B v j j| = exp (line B j (frequency v) * v.length) := by
  rw [diag_exp r h]
  congr 1
  have a := Balance.average (fun i => log |B i j j|) nv
  exact (div_eq_iff (Plane.length_pos nv).ne').mp a

end Tri
end FeedbackProof
end
