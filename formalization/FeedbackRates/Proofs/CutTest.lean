module

public import FeedbackRates.Proofs.HomogeneousTest

/-!
# An affine sign test for a lower semicomputable cut

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Subseq
open List
variable {u v w ξ : Word 2} {a b i j n : ℕ}

variable {α t : ℝ}

def codesCut (p : MvPolynomial (Fin (k+2)) ℤ) (α : ℝ) :=
  ∀ a b : ℕ, (a:ℝ) / ((b:ℝ)+1) < α ↔
    ∃ z : Fin (k+2) → ℕ, z 0 = a ∧ z 1 = b ∧
      MvPolynomial.eval (fun i => (z i : ℤ)) p = 0

variable (p : MvPolynomial (Fin (k+2)) ℤ)

def cutTest (t : ℝ) (w : Word 2) :=
  let c : ℝ := C (k+2) w
  let x : ℝ := 2*doubled (0:Fin (k+2)) w
  let y : ℝ := 2*doubled (1:Fin (k+2)) w
  (1+x)^2 * error p w + c*(t*(c+y)-x)

theorem cut_pad (t : ℝ) (w : Word 2) (a b : ℕ) :
    cutTest p t (pad a w b) = cutTest p t w := by
  simp only [cutTest,error,homogenized_pad,C_pad,doubled_pad]

theorem dominates {x y c u : ℝ} (px : 0 ≤ x) (py : 0 ≤ y) (pc : 1 ≤ c)
    (pt : 0 ≤ t) (b : c^2 ≤ u) : 0 < (1+x)^2 * u + c*(t*(c+y)-x) := by
  have q : 0 < c := zero_lt_one.trans_le pc
  have a : x < (1+x)^2 * c :=
    (show x < (1+x)^2 by nlinarith).trans_le (le_mul_of_one_le_right (sq_nonneg _) pc)
  have e : c * x < (1+x)^2 * c^2 := by
    convert mul_lt_mul_of_pos_left a q using 1
    ring
  linarith [mul_le_mul_of_nonneg_left b (sq_nonneg (1+x)),
    mul_nonneg q.le (mul_nonneg pt (add_nonneg q.le py))]

theorem cut_positive (pt : 0 ≤ t) : ∃ w, 0 < cutTest p t w := by
  obtain ⟨w,h,b⟩ := abundant (k+2)
  exact ⟨w,dominates (by positivity) (by positivity)
    (by exact_mod_cast (show 1 ≤ C (k+2) w from h)) pt (positive_error _ b)⟩

theorem at_tuple {z : Fin (k+2) → ℕ} (h : represented w z) (t : ℝ) :
    cutTest p t w =
      (1 + 2 * (doubled (0:Fin (k+2)) w:ℝ))^2 * error p w +
        (C (k+2) w:ℝ)^2 * (t*((z 1:ℝ)+1)-z 0) := by
  unfold cutTest
  simp only [coordinates h]
  ring

theorem dense_fraction (pt : 0 ≤ t) (b : t < α) :
    ∃ a b : ℕ, t < (a:ℝ)/((b:ℝ)+1) ∧ (a:ℝ)/((b:ℝ)+1) < α := by
  obtain ⟨q,l,u⟩ := exists_rat_btwn b
  have p : (0:ℚ) < q := by exact_mod_cast (pt.trans_lt l)
  have e : (q.num.toNat:ℝ) / (((q.den-1 : ℕ):ℝ)+1) = q := by
    have d : 1 ≤ q.den := q.den_pos
    rw [Nat.cast_sub d,Nat.cast_one,sub_add_cancel,
      show (q.num.toNat:ℝ) = ↑q.num by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr p.le)]
    exact_mod_cast Rat.num_div_den q
  exact ⟨q.num.toNat,q.den-1,e.symm ▸ l,e.symm ▸ u⟩

theorem cut_iff (r : codesCut p α) (pt : 0 ≤ t) :
    (∃ w, cutTest p t w < 0) ↔ t < α := by
  constructor
  · rintro ⟨w,b⟩
    have pc : 0 < C (k+2) w := by
      by_contra! g
      have d : 0 ≤ error p w := by unfold error;positivity
      simp [cutTest,Nat.eq_zero_of_le_zero g] at b
      exact (mul_nonneg (sq_nonneg _) d).not_gt b
    have q : error p w < (C (k+2) w:ℝ)^2 := by
      by_contra! w'
      exact b.not_ge (dominates (by positivity) (by positivity)
        (by exact_mod_cast (show 1 ≤ C (k+2) w from pc)) pt w').le
    obtain ⟨_,z,h,e⟩ := small_error q
    apply lt_trans _ ((r (z 0) (z 1)).mpr ⟨z,rfl,rfl,e⟩)
    rw [lt_div_iff₀ (by positivity)]
    rw [at_tuple p h] at b
    by_contra! g
    have d : 0 ≤ error p w := by unfold error;positivity
    exact b.not_ge (add_nonneg (mul_nonneg (sq_nonneg _) d)
      (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr g)))
  intro b
  obtain ⟨a,u,v,h⟩ := dense_fraction pt b
  obtain ⟨z,rfl,rfl,e⟩ := (r a u).mp h
  obtain ⟨w,c,b,g⟩ := encode z
  rw [lt_div_iff₀ (by positivity)] at v
  refine ⟨w,?_⟩
  rw [at_tuple p g,error_zero g b e,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr v)

end Subseq
end FeedbackProof
end
