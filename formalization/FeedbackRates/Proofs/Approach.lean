module

public import FeedbackRates.Proofs.UnitPlane

/-!
# Arbitrarily small images, projective returns, and an axis estimate

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {A : Family m d} {x : Vec d} {r q : ℝ}

/-- Relative to a prescribed rate, arbitrarily small images by finite words. -/
def shrinks (A : Family m d) (r : ℝ) (x : Vec d) :=
  ∀ ε > (0:ℝ), ∃ w : Word m, ‖(prod A w).mulVec x‖ < ε * r^w.length

theorem shrinks_F [NeZero m] [NeZero d] (hr : 0 ≤ r) (b : ∀ x, shrinks A r x) : F A < r := by
  by_contra! le
  obtain ⟨x,hx,miss⟩ := (le_F_iff pi_norm hr).mp le
  obtain ⟨w,hw⟩ := b x 1 zero_lt_one
  rw [one_mul] at hw
  by_cases e : w = []
  · subst w
    simp [hx] at hw
  exact hw.not_ge (miss w e)

theorem shrinks_zero (A : Family m d) (r : ℝ) : shrinks A r 0 :=
  fun ε hε => ⟨[],by simpa using hε⟩

theorem shrinks_smul (h : shrinks A r x) (a : ℝ) : shrinks A r (a • x) := by
  by_cases z : a = 0
  · rw [z,zero_smul]; exact shrinks_zero _ _
  intro ε p
  have pa := abs_pos.mpr z
  obtain ⟨w,hw⟩ := h (ε/|a|) (div_pos p pa)
  refine ⟨w,?_⟩
  rw [Matrix.mulVec_smul,norm_smul,Real.norm_eq_abs,mul_comm,← lt_div_iff₀ pa]
  rwa [div_mul_eq_mul_div] at hw

theorem shrinks_pull (p : 0 < r) (w : Word m)
    (h : shrinks A r ((prod A w).mulVec x)) : shrinks A r x := by
  intro ε pe
  obtain ⟨u,b⟩ := h (ε*r^w.length) (by positivity)
  exact ⟨w ++ u,by rw [prod_append,← Matrix.mulVec_mulVec,List.length_append,pow_add,← mul_assoc]
                   exact b⟩

theorem shrinks_iterate (hr : 0 < r) (hq : 0 ≤ q) (lt : q < 1)
    (S : Set (Vec d)) (hx : x ∈ S)
    (good : ∀ y ∈ S, ∃ w : Word m, (prod A w).mulVec y ∈ S ∧
      ‖(prod A w).mulVec y‖ ≤ q * r^w.length * ‖y‖) : shrinks A r x := by
  have go (n : ℕ) : ∃ w : Word m, (prod A w).mulVec x ∈ S ∧
      ‖(prod A w).mulVec x‖ ≤ ‖x‖ * q^n * r^w.length := by
    induction n with
    | zero => exact ⟨[],by simpa using hx,by simp⟩
    | succ n ih =>
      obtain ⟨u,hu,bu⟩ := ih
      obtain ⟨v,hv,bv⟩ := good _ hu
      refine ⟨u ++ v,?_,?_⟩
      · rwa [prod_append,← Matrix.mulVec_mulVec]
      rw [prod_append,← Matrix.mulVec_mulVec,List.length_append,pow_add,pow_succ]
      exact bv.trans ((mul_le_mul_of_nonneg_left bu (by positivity)).trans_eq (by ring))
  intro ε pe
  obtain ⟨n,hn⟩ := (geometric_lt hq lt (‖x‖/ε)).exists
  rw [one_pow,div_mul_eq_mul_div,div_lt_one pe] at hn
  obtain ⟨w,_,b⟩ := go n
  exact ⟨w,b.trans_lt (mul_lt_mul_of_pos_right hn (by positivity))⟩

theorem shrinks_eigen (i : Fin m) {c : ℝ} (e : (A i).mulVec x = c • x)
    (lt : |c| < r) : shrinks A r x := by
  have p := (abs_nonneg _).trans_lt lt
  apply shrinks_iterate p (show 0 ≤ |c|/r by positivity) ((div_lt_one p).mpr lt)
    (Set.range fun a : ℝ => a • x) ⟨1,one_smul _ _⟩
  rintro _ ⟨a,rfl⟩
  refine ⟨[i],?_,?_⟩
  · exact ⟨a*c,by simp [Matrix.mulVec_smul,e,mul_smul]⟩
  simp only [prod_cons,prod_nil,one_mul,Matrix.mulVec_smul,e,List.length_singleton,pow_one,
    norm_smul, Real.norm_eq_abs,div_mul_cancel₀ _ p.ne']
  exact le_of_eq (by ring)

theorem coord_pi (x : Vec d) (i : Fin d) : |x i| ≤ ‖x‖ := norm_le_pi_norm x i

theorem op_entry [NeZero d] (P : Mat d) (i j : Fin d) : |P i j| ≤ op eucl P := by
  have e := eucl_norm.apply_le P (axis j)
  rw [eucl_axis,mul_one,axis,Matrix.mulVec_single_one] at e
  exact (coord_bound (P.col j) i).trans e

def point (t : ℝ) : Vec 2 := ![t,1]

theorem point_norm {t : ℝ} (ht : |t| ≤ 1) : ‖point t‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i
    · exact ht
    · simp [point]
  simpa [point] using coord_pi (point t) 1

theorem plane_cases {P : Vec 2 → Prop} (smul : ∀ x, P x → ∀ a : ℝ, P (a • x))
    (h : P (axis 0)) (v : ∀ t, P (point t)) (x : Vec 2) : P x := by
  by_cases z : x 1 = 0
  · have e : x 0 • axis 0 = x := by
      ext i
      fin_cases i <;> simp [axis,z]
    exact e ▸ smul _ h (x 0)
  have e : x 1 • point (x 0 / x 1) = x := by
    ext i
    fin_cases i <;> simp [point,mul_div_cancel₀ _ z]
  exact e ▸ smul _ (v _) (x 1)


variable {B : Family m 2} {S : Set ℝ} {t b : ℝ}

theorem axis_lb [NeZero m] (p : 0 < r) (good : ∀ i, ∃ a : ℝ,
    (B i).mulVec (axis 0) = a • axis 0 ∧ r ≤ |a|) : r ≤ F B := by
  apply away (x := axis 0) eucl_norm p zero_lt_one
  intro w
  rw [one_mul]
  induction w with
  | nil => rw [prod_nil,Matrix.one_mulVec,eucl_axis,List.length_nil,pow_zero]
  | cons i w ih =>
    obtain ⟨a,ha,b⟩ := good i
    rw [prod_cons,← Matrix.mulVec_mulVec,ha,Matrix.mulVec_smul,eucl_norm.smul,
      List.length_cons,pow_succ']
    exact mul_le_mul b ih (by positivity) (abs_nonneg _)

theorem shrinks_return (hr : 0 < r) (hq : 0 ≤ q) (lt : q < 1)
    (bound : ∀ t ∈ S, |t| ≤ 1) (ht : t ∈ S)
    (good : ∀ y ∈ S, ∃ (w : Word m) (u c : ℝ), u ∈ S ∧
      (prod B w).mulVec (point y) = c • point u ∧ |c| ≤ q * r^w.length) :
    shrinks B r (point t) := by
  apply shrinks_iterate hr hq lt {x | ∃ a : ℝ, ∃ y ∈ S, x = a • point y}
    ⟨1,t,ht,(one_smul _ _).symm⟩
  rintro _ ⟨a,y,hy,rfl⟩
  obtain ⟨w,u,c,hu,e,le⟩ := good y hy
  refine ⟨w,⟨a*c,u,hu,by rw [Matrix.mulVec_smul,e,mul_smul]⟩,?_⟩
  rw [Matrix.mulVec_smul,e,norm_smul,norm_smul,norm_smul,point_norm (bound u hu),
    point_norm (bound y hy),mul_one,mul_one,Real.norm_eq_abs c,mul_comm]
  exact mul_le_mul_of_nonneg_right le (norm_nonneg _)

theorem shrinks_entry (hr : 0 < r) (i : Fin m) (hb : |b| < 1)
    (step : ∀ y, ∃ a : ℝ, (B i).mulVec (point y) = a • point (b*y))
    (near : S ∈ 𝓝 (0:ℝ)) (good : ∀ y ∈ S, shrinks B r (point y)) (t : ℝ) :
    shrinks B r (point t) := by
  have reach (n : ℕ) : ∃ (w : Word m) (a : ℝ), (prod B w).mulVec (point t) =
      a • point (b^n*t) := by
    induction n with
    | zero => exact ⟨[],1,by simp⟩
    | succ n ih =>
      obtain ⟨w,a,e⟩ := ih
      obtain ⟨c,hc⟩ := step (b^n*t)
      refine ⟨w ++ [i],a*c,?_⟩
      rw [prod_append,prod_cons,prod_nil,one_mul,← Matrix.mulVec_mulVec,e,
        Matrix.mulVec_smul,hc,pow_succ',mul_assoc,mul_smul]
  have lim := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb).mul_const t
  rw [zero_mul] at lim
  obtain ⟨n,hn⟩ := (lim.eventually near).exists
  obtain ⟨w,a,e⟩ := reach n
  exact shrinks_pull hr w (by rw [e]; exact shrinks_smul (good _ hn) _)

end FeedbackProof
end
