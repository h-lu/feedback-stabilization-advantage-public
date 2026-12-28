module

public import FeedbackRates.Proofs.ClusterEnergy
public import FeedbackRates.Proofs.ClusterCircle

/-!
# A bound linear in the total degree and height, without restricting them

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Spectrum
open Real (exp log)
open Polynomial
variable {D n m : ℕ} {p q : ℤ[X]} {P Q : ℂ[X]} {z w : ℂ} {A B H M d x : ℝ}

namespace Cluster
variable {K E : ℝ} {a b : ℂ} {s : Multiset ℂ}

open Level
variable {r : ℝ} {l : Level}

def radius (l : Level) := l.degree*l.height

theorem radius_pos (a : 0 < l.degree) : 0 < radius l := mul_pos a (a.trans_le l.larger)

theorem outside (e : p ≠ 0) (a : ¬l.accepts p) : radius l ≤ limit 1 l p := by
  have d := l.nonneg
  have h := d.trans l.larger
  have n := Nat.cast_nonneg (α:=ℝ) p.natDegree
  have b := height_nonneg e
  rw [limit,one_mul,radius]
  rcases not_and_or.mp a with t|t
  · have v := mul_le_mul_of_nonneg_left (le_of_not_ge t) h
    linarith only [v,mul_nonneg d b,mul_nonneg h n]
  have v := mul_le_mul_of_nonneg_left (le_of_not_ge t) d
  linarith only [v,mul_nonneg h n]

theorem square_price (e : p ≠ 0) (l : Level) :
    radius l * price p p ≤ (limit 1 l p)^2 := by
  have d := l.nonneg
  have h := d.trans l.larger
  have n := Nat.cast_nonneg (α:=ℝ) p.natDegree
  have b := height_nonneg e
  have v := mul_le_mul_of_nonneg_right l.larger (show 0 ≤ l.height*(p.natDegree:ℝ)^2 by positivity)
  unfold radius price limit
  linarith only [v,sq_nonneg (l.height*p.natDegree),sq_nonneg (l.degree*height p),
    show 0 ≤ l.height*l.degree*height p*p.natDegree by positivity]

theorem large_factor (i : Irreducible p) (n : p.natDegree ≠ 0)
    (a : ¬l.accepts p) (k : 0 < l.degree) (z : ℂ) :
    total (radius l) z (overC p).roots ≤ 2*limit 1 l p := by
  have b := i.ne_zero
  have t := outside b a
  let S := total (radius l) z (overC p).roots
  have v := energy (radius_pos k) z i n
  have w := square_price b l
  have u : 0 ≤ S := total_nn
  have r : S ^ 2 ≤ limit 1 l p * S + (limit 1 l p)^2 := by
    rw [mul_add] at v
    exact v.trans (add_le_add (mul_le_mul_of_nonneg_right t u) w)
  change S ≤ 2*limit 1 l p
  by_contra! m
  have j := mul_lt_mul_of_pos_left m (show 0 < S by linarith [radius_pos k])
  have f := mul_lt_mul_of_pos_left m ((radius_pos k).trans_le t)
  nlinarith only [r,j,f,sq_nonneg (limit 1 l p)]

theorem irreducible_bound (i : Irreducible p) (u : 2 ≤ r) (g : good r l x) (k : 0 < l.degree) :
    exp (-limit r l p) ≤ ((overC p).comp (disk (radius l) x)).mahlerMeasure := by
  have b := i.ne_zero
  have a := eval_to_disk (overC p) (radius l) x
  rw [← real_as_complex] at a
  rcases Nat.eq_zero_or_pos p.natDegree with c|c
  · exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (limit.nonneg _ (by linarith) b))).trans
      ((constant_bound b c x).trans a)
  by_cases h : l.accepts p
  · exact (g.lower (by linarith) b h).trans a
  apply le_trans _ (disk_lower b _ _)
  rw [Real.exp_le_exp,neg_le_neg_iff]
  refine (large_factor i c.ne' h k _).trans ?_
  rw [show limit r l p = r * limit 1 l p by unfold limit; ring]
  exact mul_le_mul_of_nonneg_right u (limit.nonneg _ zero_le_one b)

end Cluster

end Spectrum
end LogMatrix
end FeedbackProof
end
