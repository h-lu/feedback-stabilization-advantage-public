module

public import FeedbackRates.Proofs.ConeClearing

/-!
# Linear logarithmic height of the normalized remainder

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

variable {k : ℕ}

theorem piece_at (h : seriesData a b r s) (k n : ℕ) :
    Mech.piece a r s k ((b^n)⁻¹) = knot r s k +
      Mech.slope a r s 0 * r^k * ((b^n)⁻¹ / a^k - 1) := by
  rw [Mech.piece,slope_change h]
  have := h.pa
  field_simp

namespace Clears
variable (d : Clears a b r s D) (h : seriesData a b r s)
include d

theorem powers (l : n ≤ A.q) (m : k ≤ A.p) :
    Digits D (2*A.span) ((b^n)⁻¹/a^k) := by
  rw [two_mul,div_eq_mul_inv,← inv_pow,← inv_pow]
  exact (d.db.power (l.trans A.q_le)).mul (d.da.power (m.trans A.p_le))

theorem coeff (m : k ≤ A.p) : Digits D (2*A.span) (Mech.slope a r s 0 * r^k) := by
  rw [two_mul]
  exact (d.slope.raise A.span_pos).mul (d.dr.power (m.trans A.p_le))

include h

theorem anchor (l : n ≤ A.q) : Digits D (5*A.span) (anchored a b r s σ A n) := by
  have m := A.index_le σ l
  rw [anchored,piece_at h,show 5*A.span=A.span+(2*A.span+2*A.span) by omega]
  apply (d.ds.power (l.trans A.q_le)).mul
  exact ((d.knot (m.trans A.p_le)).raise (by omega)).add
    ((d.coeff m).mul ((d.powers l m).sub (Digits.one _ _)))

theorem linear (l : n ≤ A.q) : Digits D (5*A.span) (linearPart a b r s σ A n) := by
  have m := A.index_le σ l
  rw [linearPart,slope_change h,show 5*A.span=A.span+(2*A.span+2*A.span) by omega]
  convert (d.ds.power (l.trans A.q_le)).mul ((d.coeff m).mul (d.powers l m)) using 1
  ring

theorem extra (l : n ≤ A.q) : Digits D (9*A.span) (adjust a b r s σ A n) := by
  rw [adjust,show 9*A.span=4*A.span+5*A.span by omega]
  exact ((d.full A).sub ((d.base A).raise (by omega))).mul (d.linear h l)

theorem quotient (p : 0 < c) (e : A.Decays a b r s c) (σ : ℝ) :
    Budget (21*A.span*log D) (approx a b r s σ A) := by
  obtain ⟨u,v⟩ := e.lt p
  have w := (d.full A).budget d.pos |>.gap (A.pos_full h) v
  have z := (d.base A).budget d.pos |>.gap (A.pos_base h) u
  have j := (Digits.slice (A := A) (f := anchored a b r s σ A)
    (fun _ => d.anchor h)).budget d.pos
  have k := (Digits.slice (A := A) (f := adjust a b r s σ A)
    (fun _ => d.extra h)).budget d.pos
  rw [approx,div_eq_mul_inv,div_eq_mul_inv]
  apply (((j.add ((d.total A).budget d.pos)).add (k.mul w)).mul z).mono
  push_cast
  exact le_of_eq (by ring)

theorem residual (u : Irrational (nu a b)) (f : Frame (nu a b) σ A B)
    (p : 0 < c) (e : A.Decays a b r s (2*c)) (g : B.Decays a b r s (2*c)) :
    Budget (23*A.span*log D) (W a b r s σ A B) := by
  rw [remainder_formula h u f p e g,div_eq_mul_inv]
  have t := d.quotient h (by positivity) e σ
  apply ((((d.value.raise A.span_pos).budget d.pos).sub t).mul
    ((d.inv.raise A.span_pos).budget d.pos)).mono
  exact le_of_eq (by ring)

end Clears

end Cone
end FeedbackProof
end
