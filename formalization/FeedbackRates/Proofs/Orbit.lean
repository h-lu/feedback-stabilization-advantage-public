module

public import FeedbackRates.Proofs.PlaneCost
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Dense positive powers of infinite-order plane rotations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Rot
variable {P Q G T : Mat 2} {x y : Vec 2} {B : Family 2 2} {t u : ℝ}

def mat (z : ℂ) : Mat 2 := !![z.re,-z.im;z.im,z.re]

theorem mat_mul (z w : ℂ) : mat (z*w) = mat z * mat w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

@[simp] theorem mat_one : mat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat]

theorem mat_pow (z : ℂ) (n : ℕ) : mat (z^n) = mat z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mat_mul,ih,pow_succ]

def coord (x : Vec 2) : ℂ := ⟨x 0,x 1⟩

theorem coord_norm (x : Vec 2) : ‖coord x‖ = eucl x := by
  simp [Complex.norm_def,Complex.normSq_apply,coord,eucl,Fin.sum_univ_two,sq]

theorem coord_mul (z : ℂ) (x : Vec 2) :
    coord ((mat z).mulVec x) = z * coord x := by
  apply Complex.ext <;> simp [mat,coord,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem coord_injective : Function.Injective coord := by
  intro x y h
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  exact congrArg Complex.im h

def unit (x : Vec 2) (h : eucl x = 1) : Circle :=
  ⟨coord x,by change coord x ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere,coord_norm] using h⟩

theorem of_orthogonal (ort : P.transpose * P = 1) (det : P.det = 1) :
    ∃ z : Circle, P = mat z := by
  have e : P.transpose = P.adjugate := by
    calc
      _ = P.transpose * (P * P.adjugate) := by rw [Matrix.mul_adjugate,det,one_smul,Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc,ort,Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at e
  have x := Matrix.ext_iff.mpr e 0 0
  have y := Matrix.ext_iff.mpr e 1 0
  simp at x y
  let z : ℂ := ⟨P 0 0,P 1 0⟩
  have m : P = mat z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat,z,x,y]
  rw [m,Matrix.det_fin_two] at det
  simp [mat] at det
  have h : ‖z‖ = 1 := by
    rw [Complex.norm_def,Complex.normSq_apply,show _ = (1:ℝ) from det,Real.sqrt_one]
  exact ⟨⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; simpa [Metric.mem_sphere] using h⟩,m⟩

theorem dense_powers (z : Circle) (h : ∀ n : ℕ, 0 < n → z^n ≠ 1) :
    DenseRange (fun n : ℕ => z^n) := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)
  obtain ⟨a,rfl⟩ := e.surjective z
  have u : addOrderOf a = 0 := by
    by_contra b
    apply h (addOrderOf a) (Nat.pos_of_ne_zero b)
    rw [show e a = a.toCircle from AddCircle.homeomorphCircle_apply _ _,← AddCircle.toCircle_nsmul,
      addOrderOf_nsmul_eq_zero,AddCircle.toCircle_zero]
  have d := denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_iff.mpr u)
  simpa only [Function.comp_def,e,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_nsmul] using
    e.surjective.denseRange.comp d e.continuous

theorem orbit (ort : P.transpose * P = 1) (det : P.det = 1)
    (h : ∀ n : ℕ, 0 < n → P^n ≠ 1) (hx : eucl x = 1) (hy : eucl y = 1)
    {V : Set (Vec 2)} (b : V ∈ 𝓝 y) : ∃ n : ℕ, (P^n).mulVec x ∈ V := by
  obtain ⟨z,rfl⟩ := of_orthogonal ort det
  have i (n : ℕ) (p : 0 < n) (e : z^n = 1) : False := by
    apply h n p
    rw [← mat_pow,← Circle.coe_pow,e,Circle.coe_one,mat_one]
  let f (v : Circle) := (mat v).mulVec x
  have ct : Continuous f := by
    apply Continuous.matrix_mulVec _ continuous_const
    apply continuous_matrix
    intro a b
    fin_cases a <;> fin_cases b <;> simp [mat] <;> fun_prop
  have e : f (unit y hy / unit x hx) = y := by
    apply coord_injective
    rw [show f (unit y hy / unit x hx) = (mat ↑(unit y hy / unit x hx)).mulVec x from rfl,
      coord_mul,Circle.coe_div]
    exact div_mul_cancel₀ _ (Circle.coe_ne_zero (unit x hx))
  obtain ⟨n,u⟩ := (dense_powers z i).mem_nhds ((ct.tendsto _).eventually (e.symm ▸ b))
  refine ⟨n,?_⟩
  rw [← mat_pow,← Circle.coe_pow]
  exact u

end Rot
end FeedbackProof
end
