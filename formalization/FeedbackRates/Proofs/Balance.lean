module

public import FeedbackRates.Proofs.Frequencies

/-!
# Compactness of the limiting frequency set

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

theorem of_limit (g : unimod B) (u : ℕ → Word 2) (h : ∀ j, u j ≠ [])
    (t : Tendsto (fun j => distortion B (u j) / (u j).length) atTop (𝓝 0))
    (l : Tendsto (fun j => frequency (u j)) atTop (𝓝 p)) : p ∈ balanced B := by
  let v := fun j => repeatWord (u j) (j+1)
  have pos (j : ℕ) : j+1 ≤ (v j).length := by
    rw [show v j = _ from rfl,repeat_length]
    exact Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr (h j))
  have nz (j : ℕ) : v j ≠ [] := List.length_pos_iff.mp (Nat.lt_of_succ_le (pos j) |>.trans_le' (Nat.zero_le _))
  refine ⟨v,nz,tendsto_atTop_mono (fun j => (Nat.le_succ j).trans (pos j)) tendsto_id,?_,?_⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    · intro j
      exact div_nonneg (d_nn g _) (length_pos (nz j)).le
    intro j
    rw [div_le_iff₀ (length_pos (nz j))]
    exact thin.rep g (show thin B (distortion B (u j) / (u j).length) (u j) from
      (div_mul_cancel₀ _ (length_pos (h j)).ne').symm.le) (j+1)
  · simpa only [v,frequency_rep _ (Nat.succ_pos _)] using l

def tol (n : ℕ) : ℝ := 1 / (n + (1:ℝ))
theorem tol_pos (n : ℕ) : 0 < tol n := by unfold tol; positivity
theorem tol_zero : Tendsto tol atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem small (g : unimod B) (u : ℕ → Word 2) (h : ∀ j, u j ≠ [])
    (i : ∀ j, thin B (tol j) (u j)) :
    Tendsto (fun j => distortion B (u j) / (u j).length) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tol_zero
    (fun j => div_nonneg (d_nn g _) (length_pos (h j)).le)
    (fun j => (div_le_iff₀ (length_pos (h j))).mpr (i j))

theorem of_near (g : unimod B)
    (b : ∀ ε > 0, ∃ w : Word 2, w ≠ [] ∧ thin B ε w ∧ frequency w ∈ Ioo (p-ε) (p+ε)) :
    p ∈ balanced B := by
  choose u nu i l using fun n => b _ (tol_pos n)
  apply of_limit g u nu (small g u nu i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tol_zero.const_sub p)
    (by simpa using tol_zero.const_add p) (fun j => (l j).1.le) (fun j => (l j).2.le)

theorem limit_point (g : unimod B) {S : Set ℝ} (c : IsClosed S)
    (b : ∀ ε > 0, ∃ w : Word 2, w ≠ [] ∧ thin B ε w ∧ frequency w ∈ S) :
    ∃ p ∈ balanced B, p ∈ S := by
  choose u nu i l using fun n => b _ (tol_pos n)
  obtain ⟨p,mem,φ,sm,t⟩ := isCompact_Icc.tendsto_subseq (fun j => inside (u j))
  exact ⟨p,of_limit g (u ∘ φ) (fun j => nu _) ((small g u nu i).comp sm.tendsto_atTop) t,
    c.mem_of_tendsto t (Eventually.of_forall fun j => l _)⟩

theorem subset : balanced B ⊆ Icc (0:ℝ) 1 := by
  rintro p ⟨u,_,_,_,l⟩
  exact isClosed_Icc.mem_of_tendsto l (Eventually.of_forall fun i => inside _)

theorem closed (g : unimod B) : IsClosed (balanced B) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  apply of_near g
  intro ε pe
  obtain ⟨q,m,s⟩ := mem_closure_iff_nhds.mp hp _ (Ioo_mem_nhds (sub_lt_self p pe) (lt_add_of_pos_right p pe))
  exact select s pe _ (isOpen_Ioo.mem_nhds m)

theorem nonempty (g : unimod B) (f : F B < 1) : (balanced B).Nonempty := by
  obtain ⟨h,e⟩ := H_finite g f 0
  obtain ⟨p,b,_⟩ := limit_point g isClosed_univ fun _ pe => by
    obtain ⟨w,n,u,_⟩ := H_le.mp e.le _ pe (h+1) (by linarith)
    exact ⟨w,n,u,mem_univ _⟩
  exact ⟨p,b⟩

end Balance
end FeedbackProof
end
