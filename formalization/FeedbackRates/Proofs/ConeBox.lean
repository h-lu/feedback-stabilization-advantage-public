module

public import FeedbackRates.Proofs.ConeUniform

/-!
# Simultaneous bounds on denominator ratios and error ratios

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

theorem inv_lower (l : y ≤ x) (h : 0 < y) : x⁻¹ ≤ y⁻¹ :=
  (one_div_le_one_div_of_le h l).trans_eq (one_div _)
    |>.trans' (one_div _).symm.le

theorem Beam.aspect_reverse (A B : Beam) : A.aspect B = (B.aspect A)⁻¹ := by
  rw [Beam.aspect,Beam.aspect,inv_div]

theorem Beam.tilt_reverse (A B : Beam) (x : ℝ) : A.tilt B x = (B.tilt A x)⁻¹ := by
  rw [Beam.tilt,Beam.tilt,inv_div]

namespace Clears
variable (d : Clears a b r s D) (h : seriesData a b r s)
    (u : Irrational (nu a b)) (f : Frame (nu a b) σ A B)
    (p : 0 < c) (e : A.Decays a b r s (2*c)) (g : B.Decays a b r s (2*c))

include d h u f p e g

theorem paired :
    A.aspect B ≤ cap (height (nu a b) D) c ∧ B.tilt A (nu a b) ≤ cap (height (nu a b) D) c := by
  have w := W_pos h f (layer_sum h f p e g)
  have t := d.normalized h u f p e g
  have k := constrain p A.unit w t (W_steep h f p e g)
  rw [div_eq_mul_inv,← Beam.tilt_reverse] at k
  exact ⟨(div_le_iff₀' A.positive).mpr (constrain p A.unit w t (W_small h f p e g)),
    le_of_mul_le_mul_left k A.positive⟩

theorem uniform :
    let C := cap (height (nu a b) D) c
    (A.tilt B (nu a b),A.aspect B) ∈ Icc C⁻¹ C ×ˢ Icc C⁻¹ C := by
  intro C
  obtain ⟨z,m⟩ := d.paired h u f p e g
  obtain ⟨w,t⟩ := d.paired h u f.flip p g e
  exact ⟨⟨(inv_lower m f.flip.tilt_pos).trans_eq (A.tilt_reverse B _).symm,t⟩,
    ⟨(inv_lower w (B.aspect_pos A)).trans_eq (A.aspect_reverse B).symm,z⟩⟩

end Clears

end Cone
end FeedbackProof
end
