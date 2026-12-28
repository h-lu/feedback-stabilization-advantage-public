module

public import FeedbackRates.Proofs.ConeAnchor

/-!
# Two geometric ratios and the extra drift for a repeated diagonal

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {a b r s x y σ τ ε c H : ℝ} {A B : Beam}

def offset (r s : ℝ) (p : ℕ) : ℝ := if r = 1 then (1-s)*p else 0
def drift (r s : ℝ) (A : Beam) (n : ℕ) := s^(n+A.q)*offset r s A.p
def totalDrift (r s : ℝ) (A : Beam) := s^(A.q+1)*(if r = 1 then (A.p:ℝ) else 0)

def linearPart (a b r s σ : ℝ) (A : Beam) (n : ℕ) :=
  s^n * Mech.slope a r s (A.index σ n) * (b^n)⁻¹

def adjust (a b r s σ : ℝ) (A : Beam) (n : ℕ) :=
  (A.full a b r s - A.base r s) * linearPart a b r s σ A n

theorem knot_shift (r s : ℝ) (m p : ℕ) :
    knot r s (m+p) = r^p * knot r s m + offset r s p := by
  by_cases e : r = 1
  · subst r; simp [knot,offset,mul_add]
  simp [e,knot,offset,pow_add,mul_comm]

variable (h : seriesData a b r s)
include h

theorem sum_drift (A : Beam) :
    HasSum (fun j => drift r s A (j+1)) (totalDrift r s A) := by
  by_cases e : r = 1
  · have v := h.small e.ge
    have g := (hasSum_geometric_of_lt_one h.ps.le v).mul_right (s^(A.q+1)*offset r s A.p)
    rw [show (1-s)⁻¹*(s^(A.q+1)*offset r s A.p) = totalDrift r s A by
      rw [offset,totalDrift,ite_eq_left e,ite_eq_left e]
      field_simp [sub_pos.mpr v]] at g
    apply g.congr_fun
    intro n
    rw [drift,show n+1+A.q=n+(A.q+1) by omega,pow_add,mul_assoc]
  simp [drift,offset,e,totalDrift]

theorem slope_shift (m p : ℕ) :
    Mech.slope a r s (m+p) = r^p / a^p * Mech.slope a r s m := by
  rw [slope_change h (m+p),slope_change h m,pow_add,pow_add]
  ring

variable (f : Frame (nu a b) σ A B)
include f

theorem linear_shift (l : 0 < n) :
    linearPart a b r s σ A (n+A.q) = A.full a b r s * linearPart a b r s σ A n := by
  simp only [linearPart,f.index_period h.freq l,slope_shift h,pow_add,mul_inv,
    Beam.full,Beam.base,Beam.twist]
  ring

theorem adjust_shift (l : 0 < n) :
    adjust a b r s σ A (n+A.q) = A.full a b r s * adjust a b r s σ A n := by
  simp only [adjust,linear_shift h f l]
  ring

theorem anchor_shift (l : 0 < n) :
    anchored a b r s σ A (n+A.q) =
      A.base r s * anchored a b r s σ A n + adjust a b r s σ A n + drift r s A n := by
  have := h.pa
  simp only [anchored,f.index_period h.freq l,Mech.piece,knot_shift,slope_shift h,
    pow_add,adjust,linearPart,Beam.full,Beam.base,Beam.twist,drift,mul_inv]
  field_simp
  ring

end Cone
end FeedbackProof
end
