module

public import FeedbackRates.Proofs.ConeBeams

/-!
# Exact forward and backward recursions for the successive adjacent rays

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
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

structure Pairing (x : ℝ) where
  lo : Beam
  hi : Beam
  frame : Frame x 1 lo hi

namespace Pairing
variable (w : Pairing x) (u : Irrational x)

def start (p : 0 < x) (u : Irrational x) : Pairing x where
  lo := ⟨1,⌊x⌋₊,one_pos⟩
  hi := ⟨1,⌊x⌋₊+1,one_pos⟩
  frame := by
    constructor
    · exact Or.inl rfl
    · simp [Beam.det]
    · simp [Beam.err,(Nat.floor_le p.le).lt_of_ne (u.ne_nat _).symm]
    simp [Beam.err,Nat.lt_floor_add_one]

theorem plus : w.lo.err x = w.lo.magnitude x := by rw [w.frame.mag,one_mul]
theorem minus : w.hi.err x = -w.hi.magnitude x := by rw [w.frame.flip.mag,neg_one_mul,neg_neg]

def step (w : Pairing x) (u : Irrational x) : Pairing x :=
  if e : 0 < (w.lo + w.hi).err x then
    ⟨w.lo+w.hi,w.hi,⟨Or.inl rfl,by rw [Beam.det_add,w.frame.det],
      by rwa [one_mul],w.frame.right⟩⟩
  else
    ⟨w.lo,w.lo+w.hi,⟨Or.inl rfl,by rw [Beam.det_add_right,w.frame.det],
      w.frame.left,by rw [neg_one_mul,neg_pos]; exact (not_lt.mp e).lt_of_ne (Beam.err_ne u _)⟩⟩

def ratios (w : Pairing x) : ℝ × ℝ := (w.lo.tilt w.hi x,w.lo.aspect w.hi)

theorem forward : (w.step u).ratios.1 = shift w.ratios.1 := by
  have p := w.frame.flip.positive
  have t := Beam.err_add w.lo w.hi x
  rw [w.plus,w.minus,← sub_eq_add_neg] at t
  simp only [ratios,Beam.tilt,step]
  unfold shift
  split
  · rename_i e
    have g := sub_pos.mp (t ▸ e : 0 < w.lo.magnitude x - w.hi.magnitude x)
    rw [ite_eq_left ((one_lt_div p).mpr g)]
    change (w.lo+w.hi).magnitude x / w.hi.magnitude x = _
    rw [Beam.magnitude,abs_of_pos e,t,sub_div,div_self p.ne']
  rename_i e
  have m := (not_lt.mp e).lt_of_ne (Beam.err_ne u _)
  have g := sub_neg.mp (t ▸ m : w.lo.magnitude x - w.hi.magnitude x < 0)
  rw [ite_eq_right (not_lt.mpr ((div_lt_one p).mpr g).le)]
  change w.lo.magnitude x / (w.lo+w.hi).magnitude x = _
  rw [show (w.lo+w.hi).magnitude x = -(w.lo+w.hi).err x from abs_of_neg m,t,neg_sub,← div_div_div_cancel_right₀
    (show w.hi.magnitude x ≠ 0 from p.ne') (w.lo.magnitude x)
    (w.hi.magnitude x - w.lo.magnitude x),sub_div,div_self p.ne']

theorem backward : w.ratios.2 = shift (w.step u).ratios.2 := by
  have l := w.lo.positive
  have r := w.hi.positive
  simp only [ratios,Beam.aspect,step,shift]
  split
  · simp only [Beam.q_add,Nat.cast_add]
    rw [ite_eq_right (not_lt.mpr ((div_lt_one (add_pos l r)).mpr (by linarith)).le)]
    rw [← div_div_div_cancel_right₀ (add_pos l r).ne' (w.hi.q:ℝ) (w.lo.q:ℝ),
      show (w.lo.q:ℝ)/(w.lo.q+w.hi.q) = 1-(w.hi.q:ℝ)/(w.lo.q+w.hi.q) by
        rw [eq_sub_iff_add_eq,← add_div,div_self (add_pos l r).ne']]
  simp only [Beam.q_add,Nat.cast_add]
  rw [ite_eq_left ((one_lt_div l).mpr (by linarith)),add_div,div_self l.ne']
  ring

theorem sum_lt : w.lo.q + w.hi.q < (w.step u).lo.q + (w.step u).hi.q := by
  have := w.lo.pos
  have := w.hi.pos
  unfold step
  split <;> simp only [Beam.q_add] <;> omega

def walk (p : 0 < x) (u : Irrational x) : ℕ → Pairing x
  | 0 => start p u
  | n+1 => (walk p u n).step u

theorem grow (p : 0 < x) (u : Irrational x) :
    Tendsto (fun n => (walk p u n).lo.q + (walk p u n).hi.q) atTop atTop :=
  (strictMono_nat_of_lt_succ fun n => (walk p u n).sum_lt u).tendsto_atTop

end Pairing

end Cone
end FeedbackProof
end
