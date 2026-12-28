module

public import FeedbackRates.Proofs.ClausControl

/-!
# Limits of conjugated balanced products of the two controls

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
open Pivot Couple
variable {a b : ℝ} {l z x : Vec 6} {P : Mat 6} {A : Family m 6}

abbrev E₀ := E (0:Fin 6)
abbrev dil := Couple.dilation (0:Fin 6)

def zoom (A : Family m 6) (a : ℝ) (n : ℕ) :=
  Couple.change (dil ((a^2)^n)⁻¹) (dil ((a^2)^n)) A

theorem inv_lim (h : 1 < a) :
    Tendsto (fun n : ℕ => ((a^2)^n)⁻¹) atTop (𝓝 0) := by
  have g : 1 < a^2 := one_lt_pow₀ h (by decide)
  simpa [inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_lt_one.trans g).le) (inv_lt_one_of_one_lt₀ g)

theorem dil_lim₀ (h : 1 < a) :
    Tendsto (fun n : ℕ => dil ((a^2)^n)⁻¹) atTop (𝓝 (1-E₀)) :=
  dil_lim (one_lt_pow₀ h (by decide)) tendsto_id _

theorem expand (l : Vec 6) (h : 0 < b) :
    dil b⁻¹ * (1+(b-1) • up l) = dil b⁻¹ + (1-b⁻¹) • up l := by
  have e : E₀ * up l = up l := by
    rw [up,Matrix.mul_vecMulVec,E_col,firstVec,axis_self,one_smul]
  have f : dil b⁻¹ * up l = b⁻¹ • up l := by
    rw [dil,Couple.dilation,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,e,Matrix.smul_mul,e,
      sub_self,zero_add]
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,f,smul_smul,
    show (b-1)*b⁻¹ = 1-b⁻¹ by field_simp]

theorem contract (z : Vec 6) (h : 0 < b) :
    (b⁻¹ • (1:Mat 6)+(1-b⁻¹) • down z) * dil b =
      b⁻¹ • (1:Mat 6) + (1-b⁻¹) • (down z + E₀) := by
  have e : down z * E₀ = 0 := by
    change down z * Matrix.vecMulVec firstVec firstVec = _
    rw [Matrix.mul_vecMulVec,down_apply,top_bot,zero_smul]
    ext i j; simp [Matrix.vecMulVec]
  have f : down z * dil b = down z := by
    rw [dil,Couple.dilation,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,e,Matrix.mul_smul,e,
      smul_zero,sub_zero,add_zero]
  rw [Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,f,dil,Couple.dilation,
    smul_add,smul_smul,inv_mul_cancel₀ h.ne',one_smul]
  module

theorem sandwich (h : 0 < a) (p : l 0 = 1) (q : z 5 = 1) (P : Mat 6) (n : ℕ) :
    dil ((a^2)^n)⁻¹ * ((X a l)^n * P * (Y a z)^n) * dil ((a^2)^n) =
      (dil ((a^2)^n)⁻¹ + (1-((a^2)^n)⁻¹) • up l) * P *
        (((a^2)^n)⁻¹ • (1:Mat 6) + (1-((a^2)^n)⁻¹) • (down z + E₀)) := by
  have r := pow_pos (pow_pos h 2) n
  rw [← expand l r,← contract z r,X_pow p,Y_pow q]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,smul_smul,inv_pow,
    mul_inv_cancel₀ (pow_pos h n).ne',one_smul]

def tau (l z : Vec 6) (P : Mat 6) := (1-E₀+up l)*P*(down z+E₀)

theorem realizes (h : 1 < a) (p : l 0 = 1) (q : z 5 = 1)
    (i j : Fin m) (xi : A i = X a l) (yj : A j = Y a z) (w : Word m) :
    realized (zoom A a) (tau l z (prod A w)) := by
  refine ⟨fun n => repeatWord [j] n ++ w ++ repeatWord [i] n,?_⟩
  have t := inv_lim h
  have g := t.const_sub 1
  have f := (((dil_lim₀ h).add (g.smul_const (up l))).mul_const (prod A w)).mul
    ((t.smul_const (1:Mat 6)).add (g.smul_const (down z+E₀)))
  simp only [sub_zero,one_smul,zero_smul,zero_add] at f
  apply f.congr'
  filter_upwards with n
  have pa := zero_lt_one.trans h
  obtain ⟨u,v⟩ := cancel (0:Fin 6) (pow_pos (pow_pos pa 2) n)
  simp only [zoom,prod_change _ u v,prod_append,prod_repeat,prod_cons,prod_nil,Matrix.one_mul,
    xi,yj,← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ _ (prod A w)]
  simpa only [Matrix.mul_assoc] using (sandwich pa p q (prod A w) n).symm


theorem tau_action (p : l 0 = 1) (e : P.mulVec firstVec = firstVec) (x : Vec 6) :
    (tau l z P).mulVec x = (x 0+dotProduct l (P.mulVec z)*x 5) • firstVec +
      x 5 • ((1-E₀).mulVec (P.mulVec z)) := by
  rw [tau,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.add_mulVec (down z),down_apply,E_col,Matrix.mulVec_add P,
    Matrix.mulVec_smul,Matrix.mulVec_smul,e,Matrix.mulVec_add,Matrix.mulVec_smul,
    Matrix.mulVec_smul,Matrix.add_mulVec,up_apply,
    Matrix.add_mulVec,up_apply,coord_axis,p,one_smul]
  have f : ((1:Mat 6)-E₀).mulVec firstVec = 0 := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,E_col,firstVec,axis_self,one_smul,sub_self]
  rw [f]
  module

def fixed (P : Mat 6) (b : ℝ) := (1-E₀)*P + b • E₀

theorem fixed_lim (h : 1 < a) (i : Fin m) (e : (A i).mulVec firstVec = b • firstVec) :
    realized (zoom A a) (fixed (A i) b) := by
  have m : A i * E₀ = b • E₀ := by
    change A i * Matrix.vecMulVec firstVec firstVec = _
    rw [Matrix.mul_vecMulVec,e,Matrix.smul_vecMulVec]
    rfl
  refine ⟨fun _ => [i],?_⟩
  have f := ((dil_lim₀ h).mul_const (A i)).add
    ((((inv_lim h).const_sub 1).mul_const b).smul_const E₀)
  rw [sub_zero,one_mul] at f
  apply f.congr'
  filter_upwards with n
  let t := (a^2)^n
  have pt : 0 < t := pow_pos (pow_pos (zero_lt_one.trans h) _) _
  have y : dil t = 1+(t-1) • E₀ := by rw [dil,Couple.dilation,sub_smul,one_smul]; abel
  have r : dil t⁻¹ * E₀ = t⁻¹ • E₀ := by
    rw [dil,Couple.dilation,Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,Matrix.smul_mul,proj,
      sub_self,zero_add]
  rw [prod_cons,prod_nil,Matrix.one_mul]
  change dil t⁻¹ * A i + ((1-t⁻¹)*b) • E₀ = dil t⁻¹ * A i * dil t
  rw [y,Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_assoc,m,Matrix.mul_smul,
    r,smul_smul,smul_smul,show (t-1)*b*t⁻¹ = (1-t⁻¹)*b by field_simp]

end Claus
end FeedbackProof
end
