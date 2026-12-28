module

public import FeedbackRates.Proofs.BlockAction

/-!
# Quadratic control of the positive part of accumulated costs

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Block
variable {A : Family m d} {r : Fin m → Vec k} {a b s t : ℝ} {w : Word m} {x : Vec d} {y : Vec k} {q : Bool}

def dot (u v : Weight k) := u.1*v.1+∑ j, u.2 j*v.2 j
def normSq (v : Weight k) := dot v v
def pos (z : Weight k) : Weight k := (max (0:ℝ) z.1,fun j => max (0:ℝ) (z.2 j))

theorem dot_scale (a : ℝ) (u v : Weight k) : dot (a • u) v = a * dot u v := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.mul_sum,mul_assoc]

theorem simplex_scale (z : Weight k) :
    ∃ θ ∈ simplex k, ∀ v, dot θ v < 0 → dot (pos z) v ≤ 0 := by
  let u := pos z
  let b := u.1 + ∑ j, u.2 j
  have f : 0 ≤ u.1 := le_max_left _ _
  have g (j) : 0 ≤ u.2 j := le_max_left _ _
  have d : 0 ≤ b := add_nonneg f (Finset.sum_nonneg (fun j _ => g j))
  rcases d.eq_or_lt with h|h
  · have l : u.1 = 0 := by
      unfold b at h
      linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => g j)]
    have r (i) : u.2 i = 0 := by
      have b' := Finset.single_le_sum (f := u.2) (fun j _ => g j) (Finset.mem_univ i)
      unfold b at h
      linarith [g i]
    refine ⟨vertex k,by simp [simplex,vertex],fun v _ => ?_⟩
    change dot u v ≤ 0
    simp [dot,l,r]
  refine ⟨b⁻¹ • u,?_,fun v hv => ?_⟩
  · simp only [simplex,Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
    exact ⟨mul_nonneg (inv_pos.mpr h).le f,fun j => mul_nonneg (inv_pos.mpr h).le (g j),
      by rw [← Finset.mul_sum,← mul_add]; exact inv_mul_cancel₀ h.ne'⟩
  rw [dot_scale] at hv
  exact le_of_not_gt fun a => hv.not_ge (mul_nonneg (inv_pos.mpr h).le a.le)

theorem coordinate (x y : ℝ) :
    max 0 (x+y) * max 0 (x+y) ≤ max 0 x * max 0 x + 2*(max 0 x*y) + y*y := by
  rcases le_total 0 x with h|h <;> rcases le_total 0 (x+y) with e|e
  · rw [max_eq_right h,max_eq_right e]; exact le_of_eq (by ring)
  · rw [max_eq_right h,max_eq_left e]; nlinarith [sq_nonneg (x+y)]
  · rw [max_eq_left h,max_eq_right e]; nlinarith
  rw [max_eq_left h,max_eq_left e]; nlinarith

theorem increase {z v : Weight k} (h : dot (pos z) v ≤ 0) :
    normSq (pos (z+v)) ≤ normSq (pos z)+normSq v := by
  have b := Finset.sum_le_sum (s := Finset.univ) (fun j _ => coordinate (z.2 j) (v.2 j))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at b
  simp only [normSq,dot,pos,Prod.fst_add,Prod.snd_add,Pi.add_apply] at h ⊢
  linarith [coordinate z.1 v.1]

theorem coordinate_limit {z : Weight k} (pt : 0 < t) (b : normSq (pos z) < t^2) :
    z.1 < t ∧ ∀ j, z.2 j < t := by
  have c (x : ℝ) (a : max 0 x * max 0 x ≤ normSq (pos z)) : x < t := by
    by_contra! u
    rw [max_eq_right (pt.le.trans u)] at a
    nlinarith
  have l (j) (_ : j ∈ Finset.univ) := mul_self_nonneg ((pos z).2 j)
  exact ⟨c _ (le_add_of_nonneg_right (Finset.sum_nonneg l)),fun j =>
    c _ ((Finset.single_le_sum l (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left (mul_self_nonneg _)))⟩

theorem simplex_compact (k : ℕ) : IsCompact (simplex k) := by
  have ct : Continuous (fun z : Weight k => z.1+∑ i, z.2 i) := by fun_prop
  have cl : IsClosed (simplex k) := by
    have eq : simplex k = {z : Weight k | 0 ≤ z.1} ∩
        (⋂ i, {z : Weight k | 0 ≤ z.2 i}) ∩ {z : Weight k | z.1+∑ i, z.2 i = 1} := by
      ext; simp [simplex,and_assoc]
    rw [eq]
    exact ((isClosed_le continuous_const continuous_fst).inter (isClosed_iInter
      fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_snd))).inter
        (isClosed_eq ct continuous_const)
  apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Weight k)) (b := (1 : Weight k))) cl
  rintro z ⟨l,b,e⟩
  refine ⟨⟨l,b⟩,?_,?_⟩
  · change z.1 ≤ 1
    linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => b j)]
  intro i
  change z.2 i ≤ 1
  linarith [Finset.single_le_sum (f := z.2) (fun j _ => b j) (Finset.mem_univ i)]

end Block
end FeedbackProof
end
