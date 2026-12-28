module

public import FeedbackRates.Proofs.ClockMove

/-!
# The nonvanishing diagonal produced by a single translated label with cyclic carries

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

variable {X M N U V : Matrix (Fin n) (Fin n) ℂ}

variable {g : G} {c : Fin n} {h h' : ι → Fin n} {H : Subgroup G}

def offset (c : Fin n) (h h' : ι → Fin n) (t : ι → ℝ) (i : ι) (j : Fin n) :=
  translated c (h' i) (t i) j - ((c*j+h i).val:ℂ)

theorem offset_limit (c : Fin n) (h h' : ι → Fin n) (t : ι → ℝ) (i : ι) :
    limitOn (diagonal (offset c h h' t i)) (n+‖normalized t i‖+n) := by
  refine limitOn.diag fun j => ?_
  unfold offset translated
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add ?_ le_rfl)) ?_
  · rw [Complex.norm_natCast]
    exact_mod_cast (c*j+h' i).isLt.le
  rw [Complex.norm_natCast]
  exact_mod_cast (c*j+h i).isLt.le

theorem offset_small (a : (z:ℂ) = primitive n) (l : Labels n z r g c h')
    (p : 0 < n) (u : marked n t r) (i : ι) (b : small (clock n (t i)) k Y)
    (h : ι → Fin n) :
    small (conjugate (increment n z (r i) c (h i)) g - diagonal (offset c h h' t i))
      k (n*(exp |t i| * Y)) := by
  have e : diagonal (offset c h h' t i) = diagonal (translated c (h' i) (t i)) -
      diagonal (fun j => ((c*j+h i).val:ℂ)) := by rw [Matrix.diagonal_sub]; rfl
  rw [increment_at,e,sub_sub_sub_cancel_right]
  exact action_small a l p u i b

theorem offset_evaluation (q : Shape ι) (a : (z:ℂ) = primitive n) (l : Labels n z r g c h')
    (p : 0 < n) (u : marked n t r) (v : ∀ i, small (clock n (t i)) k B)
    (b : 0 ≤ B) (d : 0 ≤ Y)
    (e : ∀ i, exp |t i| ≤ Y) (f : ∀ i, ceiling n (t i) ≤ Y)
    (w : ∀ i, (n:ℝ)+‖normalized t i‖+n ≤ Y) (h : ι → Fin n) :
    small (conjugate (probe q n z r c h) g -
      diagonal (fun j => q.quad (fun i => offset c h h' t i j)))
      (4*k) (4*(n*(Y*(n*(Y*B))))) := by
  exact evaluate q (fun i => increment n z (r i) c (h i)) (offset c h h' t) g
    (fun i => (offset_small a l p u i (v i) h).mono le_rfl
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (e i) b) (Nat.cast_nonneg _)))
    (fun i => (increment_limit a l p u i _).mono (f i))
    (fun i => (offset_limit _ _ _ _ _).mono (w i)) d

theorem offset_gap (q : Shape ι) (e : q.quad t = 0) (v : moved q h h')
    (c j : Fin n) :
    ‖normalized t q.b‖ ≤ ‖q.quad (fun i => offset c h h' t i j)‖ := by
  let : NeZero n := ⟨(Nat.zero_lt_of_lt j.isLt).ne'⟩
  have a (i : ι) (b : i ≠ q.a) : offset c h h' t i j = normalized t i := by
    rw [offset,translated,v.2 i b,add_sub_cancel_left]
    rfl
  have k : q.quad (normalized t) = 0 := by rw [q.normalized_quad,e,Complex.ofReal_zero,zero_div]
  have w : q.quad (fun i => offset c h h' t i j) =
      (((c*j+h' q.a).val:ℂ) - (c*j+h q.a).val) * normalized t q.b := by
    rw [Shape.quad,a _ q.ab.symm,a _ q.ac.symm,a _ q.ad.symm,offset,translated]
    rw [Shape.quad,sub_eq_zero] at k
    rw [← k]
    unfold normalized
    ring
  rw [w,norm_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (integral_gap fun b => v.1 (add_left_cancel b))

end Clock

end Kummer
end FeedbackProof
end
