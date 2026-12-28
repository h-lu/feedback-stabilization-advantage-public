module

public import FeedbackRates.Proofs.AdjacentEquality
public import FeedbackRates.Proofs.RealControl

/-!
# The third diagonal line at an exterior crossing

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Three
open Tri
open Real (log)
variable {A B : Family 2 3} {a b r s c d' u v t x y : ℝ} {P Q : Mat 3}

def top (A : Family 2 3) := A 0 0 0 / A 0 2 2
def bot (A : Family 2 3) := A 1 0 0 / A 1 2 2
def mid₀ (A : Family 2 3) := A 0 1 1 / A 0 2 2
def mid₁ (A : Family 2 3) := A 1 1 1 / A 1 2 2
def low (A : Family 2 3) := mid₁ A * mid₀ A ^ nu (top A) (bot A) < 1

structure Ordered (A : Family 2 3) : Prop where
  pos : positiveTri A
  cross : crossing (exterior A)

structure Ready (A : Family 2 3) : Prop extends Ordered A where
  ce : critical A 0 2

namespace Ordered
variable (z : Ordered A)
include z

theorem ext : (A 1 0 0 < A 0 0 0 ∧ A 0 2 2 < A 0 0 0) ∧
    A 0 2 2 < A 1 2 2 ∧ A 1 0 0 < A 1 2 2 := by
  have t : (|A 0 0 0| > max |A 1 0 0| |A 0 2 2|) ∧
      |A 1 2 2| > max |A 0 2 2| |A 1 0 0| := z.cross
  simpa only [abs_of_pos (z.pos.2.2 _ _),gt_iff_lt,max_lt_iff] using t

theorem a1 : 1 < top A := (one_lt_div (z.pos.2.2 _ _)).mpr z.ext.1.2
theorem b1 : bot A < 1 := (div_lt_one (z.pos.2.2 _ _)).mpr z.ext.2.2
theorem pb : 0 < bot A := div_pos (z.pos.2.2 _ _) (z.pos.2.2 _ _)
theorem pr : 0 < mid₀ A := div_pos (z.pos.2.2 _ _) (z.pos.2.2 _ _)
theorem ps : 0 < mid₁ A := div_pos (z.pos.2.2 _ _) (z.pos.2.2 _ _)

theorem freq : 0 < nu (top A) (bot A) := div_pos
  (Real.log_pos ((one_lt_div z.pb).mpr z.b1)) (Real.log_pos z.a1)

theorem sep : line A 0 1 < line A 0 0 ∧ line A 2 0 < line A 2 1 := by
  simp only [line_zero,line_one,abs_of_pos (z.pos.2.2 _ _)]
  exact ⟨Real.log_lt_log (z.pos.2.2 _ _) z.ext.1.1,Real.log_lt_log (z.pos.2.2 _ _) z.ext.2.1⟩

theorem diff (j : Fin 3) (t : ℝ) :
    line A j t - line A 2 t = (1-t)*log (A 0 j j / A 0 2 2) + t*log (A 1 j j / A 1 2 2) := by
  simp only [line,abs_of_pos (z.pos.2.2 _ _),Real.log_div (z.pos.2.2 _ _).ne' (z.pos.2.2 _ _).ne']
  ring

theorem low_iff (k : 1-t = t*nu (top A) (bot A)) (t' : 0 < t) :
    low A ↔ line A 1 t < line A 2 t := by
  rw [low,Mech.middle_lt z.pr z.ps,← sub_neg (a := line A 1 t),z.diff,k,mul_assoc,← mul_add]
  rw [← mul_zero t, mul_lt_mul_iff_right₀ t',mul_zero]
  rfl

theorem eq_iff : line A 0 t = line A 2 t ↔ 1-t = t*nu (top A) (bot A) := by
  rw [← sub_eq_zero,z.diff]
  change (1-t)*log (top A)+t*log (bot A)=0 ↔ _
  conv => rhs; rw [← mul_left_inj' (Real.log_pos z.a1).ne']
  have k := Mech.weight_zero z.a1 z.pb
  constructor <;> intro e <;> linarith [congrArg (t * ·) k]

theorem criterion : low A ↔ critical A 0 2 := by
  constructor
  · intro h
    let n := nu (top A) (bot A)
    have u : 0 < n := z.freq
    let t := 1/(n+1)
    have t' : t ∈ Ioo (0:ℝ) 1 :=
      ⟨by unfold t; positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
    have e : 1-t = t*n := by unfold t; field_simp; ring
    have m := z.eq_iff.mpr e
    refine (recognize z.pos.2.1 z.pos.1 (a := 0) (b := 2) (by decide) t' m
      (Or.inl z.sep) ?_).1
    intro j k w
    rw [show j=1 by omega,m]
    exact (z.low_iff e t'.1).mp h
  intro c
  obtain ⟨p,g⟩ := Couple.meet c
  have h := z.eq_iff.mp (g.at_a.trans g.at_b.symm)
  apply (z.low_iff h g.inter.1).mpr
  rw [g.at_b]
  exact g.other 1 (by decide) (by decide)

end Ordered

theorem Ready.good (g : Ready A) (e : A 0 1 1 ≠ A 0 0 0) :
    seriesData (top A) (bot A) (mid₀ A) (mid₁ A) :=
  ⟨g.a1,g.pb,g.b1,g.pr,g.ps,fun l => e ((div_left_inj₀ (g.pos.2.2 0 2).ne').mp l),
    g.criterion.mpr g.ce⟩

end Three
end FeedbackProof
end
