module

public import FeedbackRates.Proofs.OppositeWords

/-!
# The scaled displacement of a completed period converges to the pairing

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

open Couple Pivot
variable {T : Family 2 3} {X Y w R : Word 2} {L' V : Vec 3}

theorem project (h : upper T) (R : Word 2) :
    (1-E 0)*D T 0 2 R*(1-E 0) = (1-E 0)*D T 0 2 R := by
  have t : (1-E 0)*D T 0 2 R*E 0 = 0 := by
    unfold E
    rw [Matrix.mul_vecMulVec,← Matrix.mulVec_mulVec,col_a h,Matrix.mulVec_smul,
      Matrix.sub_mulVec,Matrix.one_mulVec,pair_col,coord_axis,axis_self,one_smul,sub_self,
      smul_zero]
    ext i j; simp
  rw [Matrix.mul_sub,Matrix.mul_one,t,sub_zero]

theorem scaled_displacement {M : ℕ → Mat 3} {t : ℕ → ℝ} {y w : Vec 3}
    (e : Tendsto (fun n => t n • M n) atTop (𝓝 (Matrix.vecMulVec y (axis 2))))
    (d : Tendsto (fun n => (1-E 0)*M n) atTop (𝓝 (Matrix.vecMulVec w (axis 2)))) :
    Tendsto (fun n => t n * displacement (M n)) atTop (𝓝 (y 0)) := by
  have a := entry_lim.mp e 0 2
  have b := entry_lim.mp e 0 1
  have c := entry_lim.mp d 1 1
  have f := entry_lim.mp d 1 2
  have k (P : Mat 3) (j : Fin 3) : ((1-E (0 : Fin 3))*P) 1 j = P 1 j := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply,E,Matrix.vecMulVec_mul]
    simp [Matrix.vecMulVec,axis]
  simp only [k,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,
    axis_self,show (axis 2 : Vec 3) 1 = 0 by simp [axis],mul_zero,mul_one] at a b c f
  have l := (a.mul ((tendsto_const_nhds (x := 1)).sub c)).add (b.mul f)
  simp only [sub_zero,mul_one,zero_mul,add_zero] at l
  apply l.congr'
  filter_upwards with n
  simp only [displacement]
  ring

def closeWord (X Y w R : Word 2) (n : ℕ) := repeatWord Y n ++ w ++ repeatWord X n ++ R

theorem disp_lim (z : Data T 0 2 X Y L' V) (w R : Word 2) :
    Tendsto (fun n => ((ratio T 0 2 X)⁻¹)^n *
      displacement (D T 0 2 (closeWord X Y w R n))) atTop
        (𝓝 (pairing T 0 2 L' V w * ratio T 0 2 R)) := by
  obtain ⟨y,_,_,t⟩ := remainder z
  let P := D T 0 2 R
  let A := D T 0 2 w
  let M (n : ℕ) := D T 0 2 (closeWord X Y w R n)
  have f (n : ℕ) : M n = P*((D T 0 2 X)^n*A*(D T 0 2 Y)^n) := by
    simp only [M,closeWord,Couple.append z.tri,(Couple.multiplicity z.tri _ _ X n).1,
      (Couple.multiplicity z.tri _ _ Y n).1,P,A,Matrix.mul_assoc]
  have u := ((z.lead_lim.mul_const A).mul z.follow_lim).const_mul P
  rw [Matrix.mul_vecMulVec,Matrix.mul_vecMulVec,← Matrix.mulVec_mulVec,pair_col,
    Matrix.mulVec_smul] at u
  have v := ((t.mul_const A).mul z.follow_lim).const_mul ((1-E 0)*P)
  rw [Matrix.mul_vecMulVec,Matrix.mul_vecMulVec] at v
  have e : Tendsto (fun n : ℕ => ((ratio T 0 2 X)⁻¹)^n • M n) atTop
      (𝓝 (Matrix.vecMulVec ((dotProduct L' (A.mulVec V)) • P.mulVec (axis 0)) (axis 2))) := by
    apply u.congr'
    filter_upwards with n
    rw [f,lead,smul_pow,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul]
  have k : Tendsto (fun n => (1-E 0)*M n) atTop
      (𝓝 (Matrix.vecMulVec (((1-E 0)*P).mulVec
        ((Matrix.vecMulVec y (axis 2) * A).mulVec V)) (axis 2))) := by
    apply v.congr'
    filter_upwards with n
    rw [f]
    simp only [← Matrix.mul_assoc,P,project z.tri]
  have l := scaled_displacement e k
  rw [Pi.smul_apply,smul_eq_mul,show P.mulVec (axis 0) = ratio T 0 2 R • axis 0 from
    col_a z.tri _ _ _,Pi.smul_apply,smul_eq_mul,axis_self,mul_one] at l
  exact l

end Mech
end FeedbackProof
end
