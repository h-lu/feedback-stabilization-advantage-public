module

public import FeedbackRates.Proofs.RealFinite
public import FeedbackRates.Proofs.Norms

/-!
# A strict finite grid test on the real projective line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

variable {P : Mat 2} {r ε : ℝ} {x y : Vec 2}

def segment (P : Mat 2) (r : ℝ) (x y : Vec 2) (s ε : ℝ) :=
  eucl (P.mulVec (x + s • y)) + ε * eucl (P.mulVec y) <
    r * (eucl (x + s • y) - ε * eucl y)

theorem segment_lt (pr : 0 ≤ r) (h : segment P r x y a ε) (b : |t-a| ≤ ε) :
    eucl (P.mulVec (x + t • y)) < r * eucl (x + t • y) := by
  have h₁ : eucl (P.mulVec (x + t • y)) ≤ eucl (P.mulVec (x + a • y)) + ε * eucl (P.mulVec y) := by
    rw [show x + t • y = x + a • y + (t-a) • y by ext i; simp; ring, Matrix.mulVec_add,Matrix.mulVec_smul]
    apply (eucl_norm.add _ _).trans
    rw [eucl_norm.smul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right b (eucl_norm.nn _))
  apply (h₁.trans_lt h).trans_le (mul_le_mul_of_nonneg_left _ pr)
  rw [sub_le_iff_le_add]
  conv_lhs => rw [show x + a • y = x + t • y + (a-t) • y by ext i; simp; ring]
  apply (eucl_norm.add _ _).trans
  rw [eucl_norm.smul,abs_sub_comm]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right b (eucl_norm.nn _))

def node (n j : ℕ) : ℝ := j/((n:ℝ)+1)-1
def mesh (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem node_mem (n j : ℕ) (l : j < 2*(n+1)+1) : node n j ∈ Icc (-1:ℝ) 1 := by
  have p : 0 < (n:ℝ)+1 := by positivity
  have c : (j:ℝ) ≤ 2*((n:ℝ)+1) := by exact_mod_cast Nat.le_of_lt_succ l
  unfold node
  constructor
  · linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) p.le]
  linarith [(div_le_iff₀ p).mpr c]

theorem near (n : ℕ) (h : t ∈ Icc (-1:ℝ) 1) :
    ∃ j < 2*(n+1)+1, |t-node n j| ≤ mesh n := by
  have p : 0 < (n:ℝ)+1 := by positivity
  let a := (t+1)*((n:ℝ)+1)
  have z : 0 ≤ a := mul_nonneg (by linarith [h.1]) p.le
  have e := Nat.floor_le z
  have b : a ≤ 2*((n:ℝ)+1) := mul_le_mul_of_nonneg_right (by linarith [h.2]) p.le
  refine ⟨⌊a⌋₊,Nat.lt_succ_of_le (by exact_mod_cast e.trans b),?_⟩
  unfold node mesh
  have c := (div_le_iff₀ p).mpr e
  have d := (lt_div_iff₀ p).mpr (Nat.lt_floor_add_one a)
  rw [add_div] at d
  rw [abs_of_nonneg (by linarith)]
  linarith


variable {W : Type} {s : Set W} {M : W → Mat 2} {radii : W → ℝ}

def grid (s : Set W) (M : W → Mat 2) (radii : W → ℝ) (x y : Vec 2) :=
  ∃ n : ℕ, ∀ j < 2*(n+1)+1, ∃ w ∈ s, segment (M w) (radii w) x y (node n j) (mesh n)

theorem grid_iff (pos : ∀ w ∈ s, 0 ≤ radii w) :
    grid s M radii x y ↔ ∀ t ∈ Icc (-1:ℝ) 1, ∃ w ∈ s,
      eucl ((M w).mulVec (x + t • y)) < radii w * eucl (x + t • y) := by
  constructor
  · rintro ⟨n,b⟩ t ht
    obtain ⟨j,l,c⟩ := near n ht
    obtain ⟨w,e,h⟩ := b j l
    exact ⟨w,e,segment_lt (pos w e) h c⟩
  intro h
  by_contra k
  unfold grid at k
  push Not at k
  choose j l g using k
  obtain ⟨t,ht,φ,a,b⟩ := isCompact_Icc.tendsto_subseq (fun n => node_mem n (j n) (l n))
  obtain ⟨w,e,u⟩ := h t ht
  have d : Tendsto (mesh ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp a.tendsto_atTop
  have i := tendsto_const_nhds (x := x) |>.add (b.smul (tendsto_const_nhds (x := y)))
  have c : Continuous (fun z => eucl ((M w).mulVec z)) :=
    eucl_norm.continuous.comp (continuous_const.matrix_mulVec continuous_id)
  have v := (c.tendsto _).comp i
  have m := (eucl_norm.continuous.tendsto _).comp i
  have z := (v.add (d.mul_const (eucl ((M w).mulVec y)))).eventually_lt
    ((m.sub (d.mul_const (eucl y))).const_mul (radii w)) (by simpa using u)
  obtain ⟨n,hn⟩ := z.exists
  exact g (φ n) w e hn


def hits (s : Set W) (M : W → Mat 2) (radii : W → ℝ) :=
  ∀ x, eucl x = 1 → ∃ w ∈ s, eucl ((M w).mulVec x) < radii w

theorem hits_at (h : hits s M radii) (hx : x ≠ 0) :
    ∃ w ∈ s, eucl ((M w).mulVec x) < radii w * eucl x := by
  obtain ⟨w,e,l⟩ := h _ (eucl_norm.unit hx)
  rw [Matrix.mulVec_smul,eucl_norm.smul,abs_of_pos (inv_pos.mpr (eucl_norm.pos hx)),
    inv_mul_lt_iff₀ (eucl_norm.pos hx),mul_comm] at l
  exact ⟨w,e,l⟩

theorem hits_smul (h : ∃ w ∈ s, eucl ((M w).mulVec y) < radii w * eucl y)
    (e : x = a • y) (u : eucl x = 1) : ∃ w ∈ s, eucl ((M w).mulVec x) < radii w := by
  obtain ⟨w,z,l⟩ := h
  have p : 0 < |a| := abs_pos.mpr fun k => eucl_norm.unit_ne u (by simp [e,k])
  rw [e,eucl_norm.smul] at u
  refine ⟨w,z,?_⟩
  rw [e,Matrix.mulVec_smul,eucl_norm.smul]
  calc
    _ < _ := mul_lt_mul_of_pos_left l p
    _ = _ := by rw [mul_left_comm,u,mul_one]

theorem hits_iff (pos : ∀ w ∈ s, 0 ≤ radii w) :
    hits s M radii ↔ grid s M radii (axis 0) (axis 1) ∧ grid s M radii (axis 1) (axis 0) := by
  rw [grid_iff pos,grid_iff pos]
  constructor
  · intro h
    constructor
    · exact fun _ _ => hits_at h (fun k => by simpa [axis] using congrFun k 0)
    exact fun _ _ => hits_at h (fun k => by simpa [axis] using congrFun k 1)
  rintro ⟨h,g⟩ x u
  have nc (i j : Fin 2) (ne : i ≠ j) (l : |x j| ≤ |x i|) :
      x i ≠ 0 ∧ x j / x i ∈ Icc (-1:ℝ) 1 := by
    have a : x i ≠ 0 := by
      intro b
      have c : x j = 0 := by simpa [b] using l
      apply eucl_norm.unit_ne u
      ext z
      rcases (show z = i ∨ z = j by omega) with rfl|rfl <;> assumption
    exact ⟨a,abs_le.mp (by rw [abs_div]; exact (div_le_one (abs_pos.mpr a)).mpr l)⟩
  rcases le_total |x 1| |x 0| with l|l
  · obtain ⟨z,q⟩ := nc 0 1 (by decide) l
    apply hits_smul (a := x 0) (h _ q) _ u
    rw [smul_add,smul_smul,mul_div_cancel₀ _ z]
    simpa [Fin.sum_univ_two] using (basis_sum x).symm
  obtain ⟨z,q⟩ := nc 1 0 (by decide) l
  apply hits_smul (a := x 1) (g _ q) _ u
  rw [smul_add,smul_smul,mul_div_cancel₀ _ z,add_comm]
  simpa [Fin.sum_univ_two] using (basis_sum x).symm

end Cut
end FeedbackProof
end
