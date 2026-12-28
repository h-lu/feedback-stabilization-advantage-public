module

public import FeedbackRates.Proofs.ConeRecurrence
public import FeedbackRates.Proofs.KnotPeriod

/-!
# Oriented neighboring rays and their errors in the continued fraction walk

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

structure Beam where
  q : ℕ
  p : ℕ
  pos : 0 < q

open Real (exp log)
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

namespace Beam

instance : Add Beam := ⟨fun A B => ⟨A.q+B.q,A.p+B.p,Nat.add_pos_left A.pos _⟩⟩

@[simp] theorem q_add (A B : Beam) : (A+B).q = A.q+B.q := rfl
@[simp] theorem p_add (A B : Beam) : (A+B).p = A.p+B.p := rfl

theorem positive (A : Beam) : 0 < (A.q:ℝ) := by exact_mod_cast A.pos
theorem unit (A : Beam) : 1 ≤ (A.q:ℝ) := Nat.one_le_cast.mpr A.pos

def err (A : Beam) (x : ℝ) := A.q*x - A.p
def magnitude (A : Beam) (x : ℝ) := |A.err x|
def det (A B : Beam) : ℝ := A.q * (B.p:ℝ) - (A.p:ℝ) * B.q
def slope (A : Beam) : ℝ := A.p / (A.q:ℝ)
def aspect (A B : Beam) := (B.q:ℝ)/A.q
def tilt (A B : Beam) (x : ℝ) := A.magnitude x / B.magnitude x
def mix (A B : Beam) (i : Point) : Point :=
  (A.q*i.1+B.q*i.2,A.p*i.1+B.p*i.2)

theorem err_add (A B : Beam) (x : ℝ) : (A+B).err x = A.err x + B.err x := by
  simp only [err,q_add,p_add,Nat.cast_add]
  ring

theorem err_ne (u : Irrational x) (A : Beam) : A.err x ≠ 0 :=
  sub_ne_zero.mpr ((u.natCast_mul A.pos.ne').ne_nat _)

theorem det_err (A B : Beam) (x : ℝ) : A.det B = B.q*A.err x - A.q*B.err x := by
  unfold det err
  ring

@[simp] theorem det_add (A B : Beam) : (A+B).det B = A.det B := by
  simp only [det,q_add,p_add,Nat.cast_add]
  ring

@[simp] theorem det_add_right (A B : Beam) : A.det (A+B) = A.det B := by
  simp only [det,q_add,p_add,Nat.cast_add]
  ring

theorem aspect_pos (A B : Beam) : 0 < A.aspect B := div_pos B.positive A.positive

end Beam

/-- Orientation σ = 1 starts on the lower ray and σ = -1 on the upper ray. -/
structure Frame (x σ : ℝ) (A B : Beam) : Prop where
  sign : σ = 1 ∨ σ = -1
  det : A.det B = σ
  left : 0 < σ * A.err x
  right : 0 < -σ * B.err x

namespace Frame
variable (h : Frame x σ A B)
include h

theorem flip : Frame x (-σ) B A := by
  refine ⟨by rcases h.sign with e|e <;> simp [e],?_,h.right,by simpa using h.left⟩
  rw [← h.det,Beam.det,Beam.det]
  ring

theorem mag : A.magnitude x = σ * A.err x := by
  have k := h.left
  unfold Beam.magnitude
  rcases h.sign with e|e
  · rw [e,one_mul] at k ⊢
    exact abs_of_pos k
  rw [e,neg_one_mul] at k ⊢
  exact abs_of_neg (neg_pos.mp k)

theorem positive : 0 < A.magnitude x := h.mag.symm ▸ h.left

theorem total : B.q*A.magnitude x + A.q*B.magnitude x = 1 := by
  have g : σ*σ = 1 := by rcases h.sign with e|e <;> norm_num [e]
  rw [h.mag,h.flip.mag,show (B.q:ℝ)*(σ*A.err x) + A.q*(-σ*B.err x) =
    σ * (B.q*A.err x-A.q*B.err x) by ring,← Beam.det_err,h.det,g]

theorem bound : (B.q:ℝ) * A.magnitude x < 1 := by
  linarith only [h.total,mul_pos A.positive h.flip.positive]

theorem small : A.magnitude x < 1 :=
  (le_mul_of_one_le_left h.positive.le B.unit).trans_lt h.bound

theorem tilt_pos : 0 < A.tilt B x := div_pos h.positive h.flip.positive

theorem inverse_size : (A.q:ℝ) * B.magnitude x = (1 + A.aspect B * A.tilt B x)⁻¹ := by
  have t := h.flip.positive
  have q := A.positive
  rw [← one_div,eq_div_iff (by have := A.aspect_pos B; have := h.tilt_pos; positivity),
    Beam.aspect,Beam.tilt]
  convert h.total using 1
  field_simp
  ring

end Frame

end Cone
end FeedbackProof
end
