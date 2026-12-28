module

public import FeedbackRates.Proofs.ConeDecay
public import FeedbackRates.Proofs.ConeLeading

/-!
# Evaluation of the lattice series along neighboring rational rays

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

/-- A point in a family of evaluations. The decay parameters are expressed per
unit of the scale q. The parameter t tends to zero from the positive side. -/
structure Datum where
  q : ℝ
  slope : ℝ
  t : ℝ
  left : ℝ
  right : ℝ
  remainder : ℝ

namespace Datum

def X (z : Datum) := exp (-(z.q * z.left))
def Y (z : Datum) := exp (-(z.q * z.right))
def U (z : Datum) := exp (z.slope * z.t)
def V (z : Datum) := exp (-z.t)
def atC (z : Datum) (p : Coef) := value z.U z.V p
def atF (z : Datum) (p : Poly) := evaluate z.X z.Y z.U z.V p
def atP (z : Datum) (P : Pattern D) := output P z.X z.Y z.U z.V z.remainder
def exponent (z : Datum) (i : Point) := wt z.left z.right i

theorem monomial (z : Datum) (i : Point) :
    mono z.X z.Y i = exp (-(z.q * z.exponent i)) := by
  rw [mono,X,Y,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,exponent,wt_formula]
  congr 1
  ring

theorem evalF (z : Datum) (F : Poly) :
    z.atF F = ∑ i ∈ F.coeff.support, z.atC (F.coeff i) * exp (-(z.q * z.exponent i)) := by
  rw [atF,evaluate,eval_sum]
  simp only [monomial,atC]

end Datum

structure Track (s : ℕ → Datum) (a v b c : ℝ) : Prop where
  pa : 0 < a
  pv : 0 < v
  pb : 0 < b
  pc : 0 < c
  left : b < c
  right : b < c*v
  grow : Tendsto (fun n => (s n).q) atTop atTop
  slope : Tendsto (fun n => (s n).slope) atTop (𝓝 a)
  tiny : Tendsto (fun n => (s n).t) atTop (𝓝 0)
  size : ∃ τ > (0:ℝ), Tendsto (fun n => (s n).q * (s n).t) atTop (𝓝 τ)
  x : Tendsto (fun n => (s n).left) atTop (𝓝 c)
  y : Tendsto (fun n => (s n).right) atTop (𝓝 (c*v))
  w : Tendsto (fun n => (s n).remainder) atTop (𝓝 0)
  tail : ∀ M : ℕ, 0 < M → Fast (fun n => (s n).q) (fun n =>
    exp ((s n).q * (b * M)) * ((s n).remainder -
      (s n).atF (sectionP (s n).slope M)))

variable {s : ℕ → Datum} {a v b c : ℝ} {P : Pattern D} {F : Poly}

namespace Track
variable (h : Track s a v b c)
include h

theorem xl : Tendsto (fun n => (s n).X) atTop (𝓝 0) := (Fast.varying h.grow h.pc h.x).lim
theorem yl : Tendsto (fun n => (s n).Y) atTop (𝓝 0) := (Fast.varying h.grow
  (mul_pos h.pc h.pv) h.y).lim
theorem ul : Tendsto (fun n => (s n).U) atTop (𝓝 1) := by
  simpa [Datum.U] using (h.slope.mul h.tiny).rexp
theorem vl : Tendsto (fun n => (s n).V) atTop (𝓝 1) := by
  simpa [Datum.V] using h.tiny.neg.rexp

theorem coef_lim (p : Coef) : Tendsto (fun n => (s n).atC p) atTop (𝓝 (value 1 1 p)) := by
  simp only [Datum.atC,value,eval_sum,mono]
  exact tendsto_finsetSum _ fun i _ => ((h.ul.pow _).mul (h.vl.pow _)).const_mul _

theorem poly_lim (F : Poly) :
    Tendsto (fun n => (s n).atF F) atTop (𝓝 (evaluate 0 0 1 1 F)) := by
  simp only [Datum.atF,evaluate,eval_sum,mono]
  exact tendsto_finsetSum _ fun i _ =>
    (h.coef_lim (F.coeff i)).mul ((h.xl.pow _).mul (h.yl.pow _))

theorem rate (i : Point) :
    Tendsto (fun n => (s n).exponent i) atTop (𝓝 (c * wt 1 v i)) := by
  have t := (h.x.const_mul (i.1:ℝ)).add (h.y.const_mul (i.2:ℝ))
  rw [wt_formula,show c*(i.1*1+i.2*v) = i.1*c + i.2*(c*v) by ring]
  exact t

theorem stable (u : Irrational a) (M : ℕ) (p : 0 < M) :
    Fast (fun n => (s n).q) (fun n =>
      exp ((s n).q * (b * M)) * ((s n).remainder - (s n).atF (sectionP a M))) := by
  apply (h.tail M p).congr
  filter_upwards [h.slope.eventually (stable_section u M)] with n k
  rw [k]

end Track

end Cone
end FeedbackProof
end
