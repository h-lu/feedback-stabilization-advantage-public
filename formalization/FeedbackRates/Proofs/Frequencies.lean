module

public import FeedbackRates.Proofs.Undistorted

/-!
# Binary frequencies, repetitions and near-isometric words

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Balance
open Plane
variable {B : Family 2 2} {c : Vec 2} {a b p q r t ε : ℝ} {w v : Word 2} {n : ℕ}

theorem inside (w : Word 2) : frequency w ∈ Icc (0:ℝ) 1 := by
  by_cases h : w = []
  · simp [h,frequency]
  exact ⟨by unfold frequency; positivity,
    (div_le_one (length_pos h)).mpr (by exact_mod_cast List.count_le_length)⟩

theorem interpolate (c : Vec 2) (w : Word 2) :
    cost c w = (w.length - (w.count 1 : ℝ)) * c 0 + (w.count 1 : ℝ) * c 1 := by
  induction w with
  | nil => simp [cost]
  | cons i w ih =>
    rw [show cost c (i::w) = c i + cost c w from rfl,ih,List.length_cons,List.count_cons]
    fin_cases i <;> norm_num <;> ring

theorem average (c : Vec 2) (nw : w ≠ []) :
    cost c w / w.length = avg c (frequency w) := by
  have h := (length_pos nw).ne'
  rw [interpolate,frequency,avg]
  field_simp

theorem count_rep (w : Word 2) (n : ℕ) :
    (repeatWord w n).count 1 = n * w.count 1 := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    unfold repeatWord at *
    rw [List.replicate_succ,List.flatten_cons,List.count_append,ih,Nat.succ_mul,add_comm]

theorem frequency_rep (w : Word 2) (hn : 0 < n) :
    frequency (repeatWord w n) = frequency w := by
  rw [frequency,frequency,count_rep,repeat_length,mul_comm w.length]
  push_cast
  exact mul_div_mul_left _ _ (by positivity)

def thin (B : Family 2 2) (ε : ℝ) (w : Word 2) :=
  distortion B w ≤ ε*w.length

theorem thin.rep (g : unimod B) (h : thin B ε w) (n : ℕ) :
    thin B ε (repeatWord w n) := by
  apply (d_rep g _ _).trans
  rw [repeat_length,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (by apply le_of_eq; ring)

theorem thin.join (g : unimod B) (h : thin B ε w) (i : thin B ε v) :
    thin B ε (w ++ v) := by
  apply (d_append g _ _).trans
  rw [List.length_append,Nat.cast_add,mul_add]
  exact add_le_add h i

theorem freq_eq (nw : w ≠ []) : frequency w * w.length = w.count 1 :=
  div_mul_cancel₀ _ (length_pos nw).ne'

theorem mixture (g : unimod B) (nw : w ≠ []) (nv : v ≠ []) (i : thin B ε w)
    (j : thin B ε v) (s : ℕ) (hs : 0 < s) (n : ℕ) (hn : 0 < n) :
    ∃ u : Word 2, u ≠ [] ∧ thin B ε u ∧
      frequency u = (s * frequency w + n * frequency v) / (s + (n:ℝ)) := by
  let u := repeatWord w (s*v.length) ++ repeatWord v (n*w.length)
  have pw := List.length_pos_iff.mpr nw
  have pv := List.length_pos_iff.mpr nv
  refine ⟨u,List.length_pos_iff.mp ?_,thin.join g (i.rep g _) (j.rep g _),?_⟩
  · simp only [u,List.length_append,repeat_length]
    positivity
  simp only [u,frequency,List.length_append,repeat_length,List.count_append,count_rep]
  push_cast
  field_simp

theorem select (b : p ∈ balanced B) (pe : 0 < ε) (V : Set ℝ) (hV : V ∈ 𝓝 p) :
    ∃ w : Word 2, w ≠ [] ∧ thin B ε w ∧ frequency w ∈ V := by
  obtain ⟨w,n,_,t,l⟩ := b
  obtain ⟨i,a,b⟩ := ((t.eventually (gt_mem_nhds pe)).and (l.eventually hV)).exists
  exact ⟨w i,n i,((div_lt_iff₀ (length_pos (n i))).mp a).le,b⟩

end Balance
end FeedbackProof
end
