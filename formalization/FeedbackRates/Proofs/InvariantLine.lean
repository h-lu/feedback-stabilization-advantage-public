module

public import FeedbackRates.Proofs.LineChart

/-!
# Nonnegative conjugates and the test for planar sign change

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Line
open Real (exp log)
open Tri
variable {A : Family m 2} {B : Family 2 2} {P Q : Mat 2} {i j : Fin m}
  {p q x y t s u v : ℝ} {r : Fin 2 → Vec k}

theorem invariant [NeZero m] (g : regular A) (h : upper A) (ps : s ≠ 0)
    (k : ∀ i, 0 < newSlope (A i) ∧ 0 ≤ (newSlope (A i)-1)*t + newOffset (A i) s u) :
    F A = L A := by
  let C : Family m 2 := fun i => |A i 1 1| •
    !![newSlope (A i), newOffset (A i) s (u-t); 0, 1]
  have off (i) : 0 ≤ newOffset (A i) s (u-t) := by
    have b := (k i).2
    unfold newOffset at *
    linarith
  have pos : F C = L C := by
    apply positive_cone
    intro i j l
    fin_cases j <;> fin_cases l <;> simp [C]
    · exact mul_nonneg (abs_nonneg _) (k i).1.le
    exact mul_nonneg (abs_nonneg _) (off i)
  let f (i) := |A i 1 1| / A i 1 1
  have u' (i) : |f i| = 1 := by
    rw [show f i = _ from rfl,abs_div,abs_abs,div_self (abs_pos' g h i 1).ne']
  have e (i) : C i = f i • view A s (u-t) i := by
    have n := nz g h i 1
    ext j l
    fin_cases j <;> fin_cases l <;> simp [C,f,view,newOffset,newSlope] <;> field_simp
  have b : F C ≤ 1 * F (view A s (u-t)) :=
    (factor_bound zero_lt_one fun i => ⟨_,(u' i).le,e i⟩).1
  have l : L (view A s (u-t)) ≤ 1 * L C := by
    apply (factor_bound zero_lt_one _).2
    intro i
    exact ⟨(f i)⁻¹,by simp [u' i],by
      rw [e,inv_smul_smul₀ (abs_pos.mp (by rw [u' i]; norm_num))]⟩
  obtain ⟨a,d⟩ := view_rates h ps (u-t)
  rw [one_mul,← a,pos] at b
  rw [one_mul,← d] at l
  exact (F_le_L _).antisymm (l.trans b)

theorem equality (g : regular B) (h : upper B) (c : crossing B)
    (e : ¬ Commute (B 0) (B 1)) (z : ¬ ∃ i, (B i).det < 0) : F B = L B := by
  obtain ⟨s,u,p,a,b⟩ := choose_chart g h c e
  apply invariant g h p (u := u) (t := 0)
  intro i
  refine ⟨(sign g h i).2.mpr ((le_of_not_gt fun l => z ⟨i,l⟩).lt_of_ne (g i).symm),?_⟩
  fin_cases i <;> simp [a,b]

theorem no_commute (f : F B < L B) : ¬ Commute (B 0) (B 1) := by
  intro g
  apply f.ne
  apply commuting_rates
  intro i j
  fin_cases i <;> fin_cases j
  · exact Commute.refl _
  · exact g
  · exact g.symm
  exact Commute.refl _

theorem strict_cross (g : regular B) (h : upper B) (l : F B < L B) :
    ∃ σ : Equiv.Perm (Fin 2), crossTest (B ∘ σ) := by
  obtain ⟨σ,c⟩ := order g h l
  obtain ⟨x,y⟩ := reindex (A := B) σ
  have f := x.trans_lt (l.trans_eq y.symm)
  exact ⟨σ,c,no_commute f,by_contra fun z => f.ne
    (equality (rep_reg g σ) (rep_tri h σ) c (no_commute f) z)⟩

end Line
end FeedbackProof
end
