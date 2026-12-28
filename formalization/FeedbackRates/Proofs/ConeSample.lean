module

public import FeedbackRates.Proofs.ConeBox

/-!
# Real and rational descriptions of the five evaluation arguments

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

def sample (a b r s : ℝ) (A B : Beam) : Datum where
  q := A.q
  slope := A.tilt B (nu a b)
  t := B.magnitude (nu a b)*log a
  left := A.cost r s
  right := A.aspect B*B.cost r s
  remainder := W a b r s 1 A B

variable (h : seriesData a b r s) (f : Frame (nu a b) 1 A B)
include h

theorem sample_X (A B : Beam) : (sample a b r s A B).X = A.base r s :=
  (A.base_exp h).symm

theorem sample_Y (A B : Beam) : (sample a b r s A B).Y = B.base r s := by
  rw [B.base_exp h,Datum.Y,sample]
  simp only [Beam.aspect]
  rw [← mul_assoc,mul_div_cancel₀ _ A.positive.ne']

include f

theorem sample_U : (sample a b r s A B).U = A.twist a b := by
  rw [A.twist_exp h,Datum.U,sample]
  simp only [Beam.tilt]
  rw [← mul_assoc,div_mul_cancel₀ _ f.flip.positive.ne',f.mag,one_mul]

theorem sample_V : (sample a b r s A B).V = B.twist a b := by
  rw [B.twist_exp h,Datum.V,sample]
  simp only [f.flip.mag,one_mul,neg_mul,neg_neg]

theorem sample_cost (d : Clears a b r s D) (u : Irrational (nu a b))
    (p : 0 < c) (e : A.Decays a b r s (2*c)) (g : B.Decays a b r s (2*c))
    (t : 1 ≤ H) (v : A.aspect B ≤ H) :
    (sample a b r s A B).Funded (H*height (nu a b) D) := by
  have w := height_pos h.freq d.pos
  have q : (A.q:ℝ)*height (nu a b) D ≤ (sample a b r s A B).q*(H*height (nu a b) D) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w.le t) A.positive.le
  have l : (B.q:ℝ)*height (nu a b) D ≤ (sample a b r s A B).q*(H*height (nu a b) D) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' A.positive).mp v) w.le
  obtain ⟨j,k⟩ := d.basic f
  obtain ⟨m,n⟩ := d.basic f.flip
  constructor
  · rw [sample_X h]; exact j.mono q
  · rw [sample_Y h]; exact m.mono l
  · rw [sample_U h f]; exact k.mono q
  · rw [sample_V h f]; exact n.mono l
  exact (d.normalized h u f p e g).mono q

theorem sample_remainder (p : 0 < c) (e : A.Decays a b r s (2*c))
    (g : B.Decays a b r s (2*c)) (N : ℕ) (l : y ≤ A.q) (m : y ≤ B.q) :
    |(sample a b r s A B).remainder - (sample a b r s A B).atF
      (sectionP (A.tilt B (nu a b)) N)| ≤ exp (-(y*N*c))*factor c := by
  rw [Datum.atF,sample_X h,sample_Y h,sample_U h f,sample_V h f,← section_value f]
  exact remainder_bound h f p e g N l m

end Cone
end FeedbackProof
end
