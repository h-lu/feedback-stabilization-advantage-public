module

public import FeedbackRates.Proofs.ClausZoom

/-!
# Balanced translations and a uniform lower norm cannot coexist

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

theorem X_col (h : 0 < a) (p : l 0 = 1) : (X a l).mulVec firstVec = a • firstVec := by
  rw [X_action,coord_axis,p,mul_one,sub_smul,one_smul,add_sub_cancel,
    smul_smul,sq,inv_mul_cancel_left₀ h.ne']

theorem Y_small (h : 0 < a) (z : Vec 6) (e : x 5 = 0) : (Y a z).mulVec x = a⁻¹ • x := by
  rw [Y_action,e,mul_zero,zero_smul,add_zero,smul_smul,
    show a*(a^2)⁻¹ = a⁻¹ by field_simp]

theorem fixed_X (a : ℝ) (l x : Vec 6) : (fixed (X a l) a).mulVec x 5 = a⁻¹*x 5 := by
  rw [fixed,Matrix.add_mulVec,← Matrix.mulVec_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,
    E_col,Matrix.smul_mulVec,E_col]
  simp [X_action,firstVec,axis]

theorem fixed_Y (h : 0 < a) (z : Vec 6) (e : x 5 = 0) :
    (fixed (Y a z) a⁻¹).mulVec x = a⁻¹ • x := by
  rw [fixed,Matrix.add_mulVec,← Matrix.mulVec_mulVec,Y_small h z e,
    Matrix.mulVec_smul,Matrix.smul_mulVec,← smul_add,← Matrix.add_mulVec,sub_add_cancel,
    Matrix.one_mulVec]

variable {M : Set (Vec 6)}

theorem nz (h : 1 < a) (lb : ∀ x ∈ M, 1 ≤ ‖x‖)
    (s : MapsTo (fixed (Y a z) a⁻¹).mulVec M M) (m : x ∈ M) : x 5 ≠ 0 := by
  intro e
  have p := zero_lt_one.trans h
  have g (n : ℕ) : (a⁻¹)^n • x ∈ M := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have r := s ih
      rw [fixed_Y p _ (by simp [e]),smul_smul,← pow_succ'] at r
      exact r
  have f := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_pos.mpr p).le (inv_lt_one_of_one_lt₀ h)).smul_const x).norm
  have b := ge_of_tendsto f (Eventually.of_forall fun n => lb _ (g n))
  norm_num at b

def translation (s : ℝ) (y : Vec 6) (x : Vec 6) := (x 0 + s*x 5) • firstVec + x 5 • y

theorem shorten {s t : ℝ} {y v : Vec 6} (p : 0 < s) (q : t < 0)
    (ya : y 0 = 0) (yb : y 5 = 1) (va : v 0 = 0) (vb : v 5 = 1)
    (a : MapsTo (translation s y) M M) (b : MapsTo (translation t v) M M)
    (m : x ∈ M) (e : x 5 ≠ 0) :
    ∃ u ∈ M, ‖u‖ ≤ |x 5| * (max s (-t)*‖firstVec‖ + max ‖y‖ ‖v‖) := by
  obtain ⟨r,i,n,l,f⟩ := jump p q (x 0/x 5)
  obtain ⟨w,wa,wb,g,h⟩ : ∃ w : Vec 6, w 0 = 0 ∧ w 5 = 1 ∧
      ‖w‖ ≤ max ‖y‖ ‖v‖ ∧ MapsTo (translation r w) M M := by
    rcases i with rfl|rfl
    · exact ⟨y,ya,yb,le_max_left _ _,a⟩
    exact ⟨v,va,vb,le_max_right _ _,b⟩
  have k := translate_n (a := 0) (b := 5) (s := r) (by decide) wa wb
    (fun _ v => h v) m n l
  refine ⟨_,k,(norm_add_le _ _).trans ?_⟩
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_add,← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    (mul_le_mul_of_nonneg_left g (abs_nonneg _))
  have b' := mul_le_mul_of_nonneg_left f (abs_nonneg (x 5))
  rwa [← abs_mul,mul_add,mul_div_cancel₀ _ e,mul_comm (x 5) ((n:ℝ)*r)] at b'


theorem gain [NeZero m] (h : 1 < a) (p : l 0 = 1) (q : z 5 = 1)
    (i j : Fin m) (xi : A i = X a l) (yj : A j = Y a z)
    (T : Set (Word m)) (col : ∀ w ∈ T, (prod A w).mulVec firstVec = firstVec)
    (end₅ : ∀ w ∈ T, (prod A w).mulVec z 5 = 1)
    (u v : Word m) (tu : u ∈ T) (tv : v ∈ T)
    (pu : 0 < dotProduct l ((prod A u).mulVec z))
    (nv : dotProduct l ((prod A v).mulVec z) < 0) : F A < 1 := by
  by_contra! bad
  have pa := zero_lt_one.trans h
  have bnd (n) : 1 ≤ F (zoom A a n) := by
    rw [zoom,rates_change A (cancel _ (pow_pos (pow_pos pa 2) n)).1]
    exact bad
  obtain ⟨M,⟨x,mx⟩,_,lb,stable⟩ := orbit bnd
  have ix := stable _ (fixed_lim h i (b := a) (by rw [xi,X_col pa p]))
  have jy := stable _ (fixed_lim h j (b := a⁻¹) (by rw [yj,Y_small pa _ top_bot]))
  rw [xi] at ix
  rw [yj] at jy
  let g (w : Word m) := ((1:Mat 6)-E₀).mulVec ((prod A w).mulVec z)
  have t (w) (f : w ∈ T) : g w 0 = 0 ∧ g w 5 = 1 ∧
      MapsTo (translation (dotProduct l ((prod A w).mulVec z)) (g w)) M M := by
    refine ⟨?_,?_,fun x m => ?_⟩
    · unfold g; rw [Matrix.sub_mulVec,Matrix.one_mulVec,E_col]; simp
    · unfold g; rw [Matrix.sub_mulVec,Matrix.one_mulVec,E_col]; simp [end₅ w f,axis]
    have b := stable _ (realizes h p q i j xi yj w) m
    rw [tau_action p (col w f)] at b
    exact b
  obtain ⟨ua,ub,us⟩ := t u tu
  obtain ⟨va,vb,vs⟩ := t v tv
  have it (n : ℕ) : ∃ w ∈ M, w 5 = (a⁻¹)^n * x 5 := by
    induction n with
    | zero => exact ⟨x,mx,by simp⟩
    | succ n ih =>
      obtain ⟨w,r,e⟩ := ih
      exact ⟨_,ix r,by rw [fixed_X,e,pow_succ',mul_assoc]⟩
  let C := max (dotProduct l ((prod A u).mulVec z)) (-dotProduct l ((prod A v).mulVec z)) *
    ‖firstVec‖ + max ‖g u‖ ‖g v‖
  have f := ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.mpr pa).le
    (inv_lt_one_of_one_lt₀ h)).mul_const (x 5)).abs.mul_const C
  rw [zero_mul,abs_zero,zero_mul] at f
  obtain ⟨n,c⟩ := (f.eventually_lt_const zero_lt_one).exists
  obtain ⟨w,r,e⟩ := it n
  obtain ⟨y,j,k⟩ := shorten pu nv ua ub va vb us vs r (nz h lb jy r)
  rw [e] at k
  exact (k.trans_lt c).not_ge (lb _ j)

end Claus
end FeedbackProof
end
