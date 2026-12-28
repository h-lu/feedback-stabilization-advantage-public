module

public import FeedbackRates.Proofs.Stable

/-!
# Dominant coordinate eigenvectors and convergence to rank one

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Pivot
open Matrix
variable {P Q : Mat d} {x y : Vec d} {a b i j : Fin d} {u : ℝ}

theorem left_eigen (h : P.IsUpperTriangular) (b : ∀ j, j ≠ a → |P j j| < 1)
    (e : P *ᵥ axis a = axis a) :
    ∃ y, y ᵥ* P = y ∧ y a = 1 := by
  obtain ⟨t,q,_⟩ := stable_complement h b
  let N := (1-E a)*P
  have n : N *ᵥ axis a = 0 := by
    rw [show N = _ from rfl,← mulVec_mulVec,e,sub_mulVec,one_mulVec,E_col,
      axis_self,one_smul,sub_self]
  let y := (axis a ᵥ* P) ᵥ* (1-N)⁻¹
  have r : y ᵥ* (1-N) = axis a ᵥ* P := by
    rw [show y = _ from rfl,vecMul_vecMul,nonsing_inv_mul _ (invert (t.mul h) q),vecMul_one]
  have u : y a = 1 := by
    have k := congrArg (fun z => dotProduct z (axis a)) r
    rwa [← dotProduct_mulVec,← dotProduct_mulVec _ P,sub_mulVec,n,one_mulVec,sub_zero,e,
      coord_axis,axis_coord,axis_self] at k
  refine ⟨y,?_,u⟩
  rw [vecMul_sub,vecMul_one,show N = _ from rfl,← vecMul_vecMul,vecMul_sub,vecMul_one,
    E_row,u,one_smul,sub_vecMul] at r
  exact (sub_eq_zero.mp (by linear_combination -r : y ᵥ* P - y = 0))

theorem right_eigen (h : P.IsUpperTriangular) (b : ∀ j, j ≠ a → |P j j| < 1)
    (e : axis a ᵥ* P = axis a) :
    ∃ x, P *ᵥ x = x ∧ x a = 1 := by
  obtain ⟨t,_,q⟩ := stable_complement h b
  let N := P*(1-E a)
  have n : axis a ᵥ* N = 0 := by
    rw [show N = _ from rfl,← vecMul_vecMul,e,vecMul_sub,vecMul_one,E_row,
      axis_self,one_smul,sub_self]
  let x := (1-N)⁻¹ *ᵥ (P *ᵥ axis a)
  have r : (1-N) *ᵥ x = P *ᵥ axis a := by
    rw [show x = _ from rfl,mulVec_mulVec _ _ (1-N)⁻¹,mul_nonsing_inv _ (invert (h.mul t) q),one_mulVec]
  have u : x a = 1 := by
    have k := congrArg (fun z => dotProduct (axis a) z) r
    rwa [dotProduct_mulVec,dotProduct_mulVec _ P,vecMul_sub,n,vecMul_one,sub_zero,e,
      axis_coord,axis_coord,axis_self] at k
  refine ⟨x,?_,u⟩
  rw [sub_mulVec,one_mulVec,show N = _ from rfl,← mulVec_mulVec,sub_mulVec,one_mulVec,
    E_col,u,one_smul,mulVec_sub] at r
  exact (sub_eq_zero.mp (by linear_combination -r : P *ᵥ x - x = 0))

theorem col_pow (e : P *ᵥ x = u • x) (n : ℕ) : (P^n) *ᵥ x = u^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',← mulVec_mulVec,ih,mulVec_smul,e,smul_smul,pow_succ]

theorem row_pow (e : x ᵥ* P = u • x) (n : ℕ) : x ᵥ* (P^n) = u^n • x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,← vecMul_vecMul,ih,smul_vecMul,e,smul_smul,pow_succ]

theorem left_limit [NeZero d] (h : P.IsUpperTriangular) (b : ∀ j, j ≠ a → |P j j| < 1)
    (e : P *ᵥ axis a = axis a) (l : y ᵥ* P = y) (u : y a = 1) :
    Tendsto (fun n : ℕ => P^n) atTop (𝓝 (vecMulVec (axis a) y)) := by
  let Z := vecMulVec (axis a) y
  let N := (1-E a)*P
  have f (n : ℕ) : (P^n-Z) * E a = 0 := by
    have r := col_pow (u := 1) (e.trans (one_smul _ _).symm) n
    rw [E,mul_vecMulVec,sub_mulVec,r,show Z = _ from rfl,pair_col,coord_axis,u,
      one_pow,sub_self]
    ext i j; simp [vecMulVec]
  have k (n : ℕ) : (1-Z)*N^n = P^n-Z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← Matrix.mul_assoc,ih,show N = _ from rfl,← Matrix.mul_assoc,
        Matrix.mul_sub,Matrix.mul_one,f,sub_zero,Matrix.sub_mul,pow_succ]
      rw [show Z = _ from rfl,vecMulVec_mul,l]
  obtain ⟨t,q,_⟩ := stable_complement h b
  have a' := ((tendsto_const_nhds (x := 1-Z)).mul (stable (t.mul h) q)).add_const Z
  rw [Matrix.mul_zero,zero_add] at a'
  exact a'.congr' (Eventually.of_forall fun n => (congrArg (· + Z) (k n)).trans (sub_add_cancel _ _))

theorem right_limit [NeZero d] (h : P.IsUpperTriangular) (b : ∀ j, j ≠ a → |P j j| < 1)
    (e : axis a ᵥ* P = axis a) (l : P *ᵥ x = x) (u : x a = 1) :
    Tendsto (fun n : ℕ => P^n) atTop (𝓝 (vecMulVec x (axis a))) := by
  let Z := vecMulVec x (axis a)
  let N := P*(1-E a)
  have f (n : ℕ) : E a * (P^n-Z) = 0 := by
    have r := row_pow (u := 1) (e.trans (one_smul _ _).symm) n
    rw [E,vecMulVec_mul,vecMul_sub,r,show Z = _ from rfl,vecMul_vecMulVec,axis_coord,u,
      one_pow,sub_self]
    ext i j; simp [vecMulVec]
  have k (n : ℕ) : N^n*(1-Z) = P^n-Z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',Matrix.mul_assoc,ih,show N = _ from rfl,Matrix.mul_assoc,
        Matrix.sub_mul,Matrix.one_mul,f,sub_zero,Matrix.mul_sub,pow_succ']
      rw [show Z = _ from rfl,mul_vecMulVec,l]
  obtain ⟨t,_,q⟩ := stable_complement h b
  have a' := ((stable (h.mul t) q).mul_const (1-Z)).add_const Z
  rw [Matrix.zero_mul,zero_add] at a'
  exact a'.congr' (Eventually.of_forall fun n => (congrArg (· + Z) (k n)).trans (sub_add_cancel _ _))

end Pivot
end FeedbackProof
end
