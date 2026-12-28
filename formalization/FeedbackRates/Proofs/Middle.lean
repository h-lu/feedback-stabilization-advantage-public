module

public import FeedbackRates.Proofs.Zoom

/-!
# Convergence of the nonleading rows of the expanding word

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Couple
open Real (exp log)
open Pivot Tri
variable {A : Family 2 d} {a b i j : Fin d} {X Y w v : Word 2} {l x y : Vec d}
  {P Q : Mat d} {p q t s u : ℝ}

open Matrix

theorem erase_power (h : upper A) (a b : Fin d) (w : Word 2) {n : ℕ} (p : 0 < n) :
    (1-E a)*D A a b w^n = ((1-E a)*D A a b w)^n := by
  have left (k : ℕ) : (1-E a)*D A a b w^k * E a = 0 := by
    rw [← (multiplicity h _ _ w k).1,Matrix.mul_assoc,column h,
      Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,proj,sub_self,smul_zero]
  induction n, p using Nat.le_induction with
  | base => simp
  | succ n pn ih =>
    rw [pow_succ,pow_succ,← ih,← Matrix.mul_assoc ((1-E a)*D A a b w^n),
      Matrix.mul_sub,Matrix.mul_one,left,sub_zero,← Matrix.mul_assoc]

theorem remainder [NeZero d] (z : Data A a b X Y l x) :
    ∃ y : Vec d, y a = 0 ∧ y b = 1 ∧
      Tendsto (fun n : ℕ => (1-E a)*D A a b X^n) atTop (𝓝 (vecMulVec y (axis b))) := by
  let N := (1-E a)*D A a b X
  have p : (1-E a).IsUpperTriangular := Matrix.blockTriangular_one.sub (E_upper _)
  have h : N.IsUpperTriangular := p.mul (D_upper z.tri _ _ _)
  have v (j) (e : j ≠ b) : |N j j| < 1 := by
    unfold N
    rw [diagonal_mul p (D_upper z.tri _ _ _),Matrix.sub_apply,
      Matrix.one_apply_eq,E_diag]
    by_cases f : j = a
    · simp [f]
    simpa [f] using (small z.reg z.tri z.dx f e).2
  have b' : axis b ᵥ* N = axis b := by
    rw [show N = _ from rfl,← vecMul_vecMul,vecMul_sub,vecMul_one,E_row,
      show axis b a = 0 by simp [axis,z.lt.ne],zero_smul,sub_zero,row_b z.reg z.tri]
  obtain ⟨y,e,f⟩ := right_eigen h v b'
  have ya : y a = 0 := by
    have r := congrFun e a
    rw [show N = _ from rfl,← mulVec_mulVec,sub_mulVec,one_mulVec,E_col,
      Pi.sub_apply,Pi.smul_apply,axis_self,smul_eq_mul,mul_one,sub_self] at r
    exact r.symm
  refine ⟨y,ya,f,(right_limit h v b' e f).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n pn
  exact (erase_power z.tri _ _ _ pn).symm

def rankLimit (a b : Fin d) (l y : Vec d) :=
  vecMulVec (axis a) l + vecMulVec y (axis b)

theorem expanding_limit [NeZero d] (z : Data A a b X Y l x) :
    ∃ y : Vec d, y a = 0 ∧ y b = 1 ∧
      Tendsto (fun n : ℕ => dilation a (ratio A a b X ^ n)⁻¹ * D A a b X ^ n)
        atTop (𝓝 (rankLimit a b l y)) := by
  obtain ⟨y,h,i,g⟩ := remainder z
  have t := (z.lead_lim.const_mul (E a)).add g
  rw [mul_vecMulVec,E_col,axis_self,one_smul] at t
  refine ⟨y,h,i,t.congr' (Eventually.of_forall fun n => ?_)⟩
  simp only [lead,smul_pow,Matrix.mul_smul,inv_pow,dilation,Matrix.add_mul,Matrix.smul_mul]
  exact add_comm _ _

theorem product_limit (z : Data A a b X Y l x) (P R : Word 2) (y : Vec d) :
    rankLimit a b l y * D A a b P * Matrix.vecMulVec x (axis b) * D A a b R =
      Matrix.vecMulVec (pairing A a b l x P • axis a + y) (axis b) := by
  rw [Matrix.mul_assoc _ _ (D A a b R),vecMulVec_mul,row_b z.reg z.tri,
    mul_vecMulVec,← mulVec_mulVec,rankLimit,add_mulVec,pair_col,pair_col,axis_coord,
    coordinate z.reg z.tri,z.xb,one_smul]
  rfl

end Couple
end FeedbackProof
end
