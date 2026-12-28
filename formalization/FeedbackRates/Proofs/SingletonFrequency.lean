module

public import FeedbackRates.Proofs.PlanarTest
public import FeedbackRates.Proofs.SplitTest

/-!
# The unique undistorted frequency on an invariant line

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

theorem at_frequency (g : regular B) (h : upper B) (b : p ∈ balanced B) (j : Fin 2) :
    line B j p ≤ 0 := by
  obtain ⟨w,nw,_,f,v⟩ := b
  apply le_of_tendsto_of_tendsto ((line_cont B j).continuousAt.tendsto.comp v) f
  refine Eventually.of_forall fun n => ?_
  change line B j (frequency (w n)) ≤ _
  rw [le_div_iff₀ (Plane.length_pos (nw n)),distortion,Real.le_log_iff_exp_le
    ((diag_pos g h (w n) j).trans_le (op_entry _ _ _)),← two_exp g h (nw n)]
  exact op_entry _ _ _

theorem both_active (g : regular B) (h : upper B) (l : F B < L B) (o : optimum B p) :
    line B 0 p = roof B p ∧ line B 1 p = roof B p := by
  obtain ⟨i,_,k⟩ := Tri.strict g h l o
  obtain ⟨⟨a,e,u⟩,⟨b,f,v⟩⟩ := straddle o i k
  have z : a ≠ b := by rintro rfl; exact u.not_ge v.le
  fin_cases a <;> fin_cases b
  · contradiction
  · exact ⟨e,f⟩
  · exact ⟨f,e⟩
  contradiction

theorem only (g : unimod B) (h : upper B) (f : F B < 1) :
    ∃ p, endpoints B p p ∧ line B 0 p = 0 ∧ line B 1 p = 0 := by
  have l := f.trans_le (unimod_L g)
  have r := unimod_regular g
  have e (q : ℝ) (m : q ∈ balanced B) : optimum B q := by
    refine ⟨Balance.subset m,?_⟩
    intro t b
    apply (roof_le (at_frequency r h m)).trans
    have u := (pair r h).2 ⟨t,b,rfl⟩
    rwa [unimod_strict g l,Real.log_one] at u
  obtain ⟨p,b⟩ := Balance.nonempty g f
  have o := e p b
  have s : endpoints B p p := by
    apply Balance.endpoints_of g b b
    intro q hq
    rw [(Tri.strict r h l o).2.1 q (e q hq)]
    exact ⟨le_rfl,le_rfl⟩
  have a := both_active r h l o
  rw [logL r h o,unimod_strict g l,Real.log_one] at a
  exact ⟨p,s,a⟩

theorem normal_tri (h : upper B) : upper (normal B) := by
  intro i j k z
  simp [normal,scale,h i j k z]

theorem normal_line (g : regular B) (h : upper B) (j : Fin 2) (p : ℝ) :
    line (normal B) j p = line B j p - avg (costs B) p := by
  have e (i) : log |normal B i j j| = -costs B i + log |B i j j| := by
    rw [normal,scale,Matrix.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (Real.exp_pos _),
      Real.log_mul (Real.exp_pos _).ne' (abs_pos' g h _ _).ne',Real.log_exp]
  rw [line,e,e,line,avg]
  ring

theorem single (g : regular B) (h : upper B) (f : F (normal B) < 1) :
    ∃ p, endpoints (normal B) p p ∧
    line B 0 p = avg (costs B) p ∧ line B 1 p = avg (costs B) p := by
  obtain ⟨p,e,x,y⟩ := only (Plane.normal_unit g) (normal_tri h) f
  rw [normal_line g h,sub_eq_zero] at x y
  exact ⟨p,e,x,y⟩

theorem envelope_vertex (B : Family 2 2) (r : Fin 2 → Vec k) (p : ℝ) :
    envelope B r p p (vertex k) = avg (costs B) p := by
  simp [envelope,vertex,scalarCost]

theorem leader {u : ℝ}
    (h : IsGreatest (envelope B r p p '' simplex k) u)
    (l : ∀ η ∈ face k, envelope B r p p η < u) :
    envelope B r p p (vertex k) = u := by
  obtain ⟨θ,m,e⟩ := h.1
  rcases (Split.main_le_one m).eq_or_lt with y|y
  · rwa [Split.main_one m y] at e
  obtain ⟨η,n,e'⟩ := Split.radial m y
  have v := l _ n
  have z := h.2 ⟨_,Split.vertex_mem k,rfl⟩
  rw [e'] at e
  simp only [envelope,min_self] at e v z
  change avg (Split.line B r (Split.mix θ.1 (vertex k) η)) p = u at e
  rw [Split.mixed_avg] at e
  change avg (Split.line B r (vertex k)) p ≤ _ at z
  change avg (Split.line B r η) p < _ at v
  linarith [mul_lt_mul_of_pos_left v (sub_pos.mpr y),mul_le_mul_of_nonneg_left z m.1]

end Line
end FeedbackProof
end
