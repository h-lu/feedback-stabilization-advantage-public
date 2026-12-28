module

public import FeedbackRates.Proofs.ReverseChart

/-!
# An arbitrary allowed chart gives the same strict test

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

theorem Ready.reverse (z : Ready A) : Ready (reversePair A) := by
  have k := z.toOrdered.reverse
  obtain ⟨p,m⟩ := Couple.meet z.ce
  refine ⟨k,(recognize k.pos.2.1 k.pos.1 (a := 0) (b := 2) (by decide)
    (p := 1-p) ⟨by linarith [m.inter.2],by linarith [m.inter.1]⟩ ?_ (Or.inl k.sep) ?_).1⟩
  · rw [reverse_line,reverse_line]
    exact m.at_b.trans m.at_a.symm
  intro j t u
  rw [show j = 1 by omega,reverse_line,reverse_line]
  exact (m.other 1 (by decide) (by decide)).trans_eq m.at_b.symm

theorem Ready.orient (z : Ready A) : Ready (oriented A) := by
  rw [oriented]
  split
  · exact z.reverse
  exact z

theorem Ready.free (z : Ready A) : oriented A 0 1 1 ≠ oriented A 0 0 0 := by
  rw [oriented]
  split
  · rename_i k
    have e : mid₀ A = top A := by rw [mid₀,top,k]
    have f : 1 ≤ (mid₀ A)^nu (top A) (bot A) :=
      Real.one_le_rpow (e.trans_ge z.a1.le) z.freq.le
    have l : mid₁ A < 1 := (le_mul_of_one_le_right z.ps.le f).trans_lt (z.criterion.mpr z.ce)
    exact ((div_lt_one (z.pos.2.2 _ _)).mp l).ne
  assumption

theorem Ready.orient_iff (z : Ready A) :
    F A = L A ↔ F (oriented A) = L (oriented A) := by
  rw [eq_raw z.pos z.ce,eq_raw z.orient.pos z.orient.ce,oriented]
  split
  · exact flip_iff.symm
  rfl

theorem diag_agree (h : upper A) (k : upper B) (ph : P.IsUpperTriangular) (hp : P.det ≠ 0)
    (e : ∀ i, P * A i = B i * P) (i : Fin 2) (j : Fin 3) : A i j j = B i j j := by
  rw [Matrix.det_of_isUpperTriangular ph] at hp
  have n := Finset.prod_ne_zero_iff.mp hp j (Finset.mem_univ _)
  have u := congrArg (fun Q : Mat 3 => Q j j) (e i)
  rw [diagonal_mul ph (h i),diagonal_mul (k i) ph,mul_comm (B i j j)] at u
  exact mul_left_cancel₀ n u

theorem critical_copy (h : critical A 0 2) (t : upper B)
    (e : ∀ i j, A i j j = B i j j) : critical B 0 2 := by
  have l : line A = line B := by ext1 i; ext1 p; simp only [line,e]
  have w : roof A = roof B := by unfold roof; rw [l]
  have r := regular_diag t fun i j => (e i j) ▸ abs_pos.mp (abs_pos' h.1 h.2.1 _ _)
  unfold critical optimum at *
  rw [l,w] at h
  exact ⟨r,t,h.2.2⟩

theorem gain_iff (h : positiveTri A) (g : critical A 0 2)
    (t : inChart A a b r s c d' u v) :
    F A < L A ↔ chartGain a b r s c d' u v := by
  obtain ⟨o,m,P,l,up,e⟩ := t
  let T := chart a b r s c d' u v
  let B := fun i => A i 2 2 • T i
  have k : upper B := fun i => Couple.scalar_upper _ (Mech.chart_upper a b r s c d' u v i)
  have j (i) : P*A i=B i*P := by unfold B; rw [e,Matrix.smul_mul]
  have y := critical_copy g k (diag_agree h.1 k up l j)
  have t' : normalizedBlock B 0 2 = T := by
    ext i j k
    have q : T i 2 2 = 1 := by fin_cases i <;> rfl
    rw [Mech.normalized]
    unfold B
    rw [Matrix.smul_apply,Matrix.smul_apply,q,smul_eq_mul,smul_eq_mul,mul_one,
      mul_div_cancel_left₀ _ (h.2.2 _ _).ne']
  obtain ⟨s,f⟩ := similar l j
  rw [s,f,(F_le_L B).lt_iff_ne,Mech.mechanical o m |>.symm]
  exact not_congr ((Mech.safe_iff y).trans (by rw [t']))

theorem ordered_gain (z : Ready A) (h : inChart (oriented A) a b r s c d' u v) :
    F A < L A ↔ chartGain a b r s c d' u v := by
  rw [← gain_iff z.orient.pos z.orient.ce h,(F_le_L A).lt_iff_ne,
    (F_le_L (oriented A)).lt_iff_ne]
  exact not_congr z.orient_iff

end Three
end FeedbackProof
end
