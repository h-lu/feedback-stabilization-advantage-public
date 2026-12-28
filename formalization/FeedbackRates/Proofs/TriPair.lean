module

public import FeedbackRates.Proofs.TriMin

/-!
# Binary roofs and a lower bound along each coordinate axis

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

theorem line_zero (B : Family 2 d) (j : Fin d) :
    line B j 0 = log |B 0 j j| := by simp only [line,sub_zero,one_mul,zero_mul,add_zero]

theorem line_one (B : Family 2 d) (j : Fin d) :
    line B j 1 = log |B 1 j j| := by simp only [line,sub_self,zero_mul,one_mul,zero_add]

theorem aff (B : Family 2 d) (j : Fin d) (p : ℝ) :
    line B j p = (1-p)*line B j 0 + p*line B j 1 := by rw [line_zero,line_one]; rfl

theorem line_cont (B : Family 2 d) (j : Fin d) : Continuous (line B j) := by
  unfold line; fun_prop

theorem mix (B : Family 2 d) (j : Fin d) (p q t : ℝ) :
    line B j ((1-t)*p+t*q) = (1-t)*line B j p+t*line B j q := by unfold line; ring

theorem below (B : Family 2 d) (p : ℝ) (j : Fin d) : line B j p ≤ roof B p :=
  under (fun j => line B j p) _

theorem active [NeZero d] (B : Family 2 d) (p : ℝ) : ∃ j, line B j p = roof B p :=
  attains (fun j => line B j p)

theorem roof_le [NeZero d] (h : ∀ j, line B j p ≤ t) : roof B p ≤ t :=
  above (fun j => line B j p) h

theorem mixed (ip : p ∈ Icc (0:ℝ) 1) (iq : q ∈ Icc (0:ℝ) 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    (1-t)*p + t*q ∈ Icc (0:ℝ) 1 := by
  have a := sub_nonneg.mpr t1
  exact ⟨add_nonneg (mul_nonneg a ip.1) (mul_nonneg t0 iq.1),by
    linarith [mul_le_mul_of_nonneg_left ip.2 a,mul_le_mul_of_nonneg_left iq.2 t0]⟩

variable [NeZero d]

theorem pair (r : regular B) (h : upper B) :
    IsLeast (roof B '' Icc (0:ℝ) 1) (log (L B)) := by
  obtain ⟨⟨p,⟨a,b⟩,e⟩,l⟩ := formula r h
  rw [Fin.sum_univ_two] at b
  have u : p = ![1-p 1,p 1] := by ext i; fin_cases i <;> simp; linarith
  have z (q : ℝ) : diagCost B ![1-q,q] = fun j => line B j q := by
    ext j; simp only [diagCost,Fin.sum_univ_two,line]; rfl
  refine ⟨⟨p 1,⟨a 1,by linarith [a 0]⟩,?_⟩,?_⟩
  · change sSup (Set.range fun j => line B j (p 1)) = _
    rw [← z,← u]
    exact e
  rintro _ ⟨q,⟨x,y⟩,rfl⟩
  apply l
  refine ⟨![1-q,q],⟨?_,?_⟩,by simp only [z,roof]⟩
  · intro i
    fin_cases i <;> simp <;> linarith
  simp [Fin.sum_univ_two]

theorem logL (r : regular B) (h : upper B) (op : optimum B p) :
    roof B p = log (L B) := by
  obtain ⟨⟨q,i,e⟩,l⟩ := pair r h
  exact ((op.2 _ i).trans e.le).antisymm (l ⟨_,op.1,rfl⟩)

theorem exists_optimum (r : regular B) (h : upper B) : ∃ p, optimum B p := by
  obtain ⟨⟨p,i,e⟩,l⟩ := pair r h
  exact ⟨p,i,fun q b => e.le.trans (l ⟨_,b,rfl⟩)⟩

theorem logF (r : regular B) (h : upper B) (j : Fin d) :
    min (line B j 0) (line B j 1) ≤ log (F B) := by
  rw [line_zero,line_one,Real.le_log_iff_exp_le (Plane.regular_F r)]
  let t := min (log |B 0 j j|) (log |B 1 j j|)
  apply (le_F_iff eucl_norm (Real.exp_pos _).le).mpr
  refine ⟨axis j,eucl_axis j,fun w nw => ?_⟩
  rw [axis,Matrix.mulVec_single_one]
  apply le_trans _ (coord_bound _ j)
  change exp t ^ w.length ≤ |prod B w j j|
  rw [diag_exp r h,← Real.exp_nat_mul,Real.exp_le_exp]
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    have z : t ≤ log |B i j j| := by
      fin_cases i
      · exact min_le_left _ _
      exact min_le_right _ _
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    by_cases e : w = []
    · simpa [e,cost] using z
    simpa only [cost,List.map_cons,List.sum_cons,add_comm] using add_le_add (ih e) z

end Tri
end FeedbackProof
end
