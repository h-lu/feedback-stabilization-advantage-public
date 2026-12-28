module

public import FeedbackRates.Proofs.KnotCode

/-!
# Effective bounds by shifting a linear times geometric majorant

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Endpoint
open Real (log exp)
open Mech Eff Computable
variable {X : Type} [Primcodable X] {D : X → Prop}

def rest (c t : ℝ) (n : ℕ) :=
  t^n * (c * (t/(1-t)^2 + 1/(1-t)) + c*n*(1/(1-t)))

theorem rest_eq {c t : ℝ} (p : 0 < t) (s : t < 1) (n : ℕ) :
    HasSum (fun j => major c t (j+n)) (rest c t n) := by
  have l := (hasSum_geometric_of_lt_one p.le s).mul_left (c*n)
  rw [rest,one_div]
  have z := major_sum (C := c) p s
  rw [one_div] at z
  apply ((z.add l).mul_left (t^n)).congr_fun
  intro j
  simp only [major,pow_add,Nat.cast_add]
  ring

theorem rest_lim {c t : ℝ} (p : 0 < t) (s : t < 1) :
    Tendsto (rest c t) atTop (𝓝 0) := by
  have h := major_sum (C := c) p s
  have l := tendsto_const_nhds.sub h.tendsto_sum_nat (a := c * (t/(1-t)^2 + 1/(1-t)))
  rw [sub_self] at l
  apply l.congr'
  filter_upwards with n
  have k := h.summable.sum_add_tsum_nat_add n
  rw [h.tsum_eq,(rest_eq p s n).tsum_eq] at k
  exact sub_eq_iff_eq_add'.mpr k.symm

abbrev costX (x : SeriesInput) := Mech.cost (A x) (B x) (R x) (S x)
abbrev tX (x : SeriesInput) := (S x:ℝ) * (R x:ℝ) ^ freq x

def bound (x : SeriesInput) (n : ℕ) : ℝ :=
  (part x n:ℝ) + rest (costX x) (tX x) n

theorem sandwich {x : SeriesInput} (hx : seriesPromise x) (n : ℕ) :
    (part x n:ℝ) ≤ finiteEnd x ∧ finiteEnd x ≤ bound x n := by
  have h := data hx
  have g := (summable h).sum_add_tsum_nat_add n
  rw [← part_eq hx] at g
  change _ = finiteEnd x at g
  rw [bound,← g]
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg fun i => (bounds h _).1)
  have w := rest_eq (c := costX x) h.prod_pos h.decay n
  change _ ≤ _ + rest (costX x) ((S x:ℝ) * (R x:ℝ)^nu (A x) (B x)) n
  rw [← w.tsum_eq]
  exact add_le_add_right (Summable.tsum_le_tsum (fun i => (bounds h _).2)
    ((summable_nat_add_iff n).mpr (summable h)) w.summable) _

theorem partial_lim {x : SeriesInput} (hx : seriesPromise x) :
    Tendsto (fun n => (part x n:ℝ)) atTop (𝓝 (finiteEnd x)) := by
  simp_rw [part_eq hx]
  exact (summable (data hx)).hasSum.tendsto_sum_nat

theorem bound_lim {x : SeriesInput} (hx : seriesPromise x) :
    Tendsto (bound x) atTop (𝓝 (finiteEnd x)) := by
  have h := data hx
  have g := (partial_lim hx).add (rest_lim (c := costX x) h.prod_pos h.decay)
  rw [add_zero] at g
  exact g

end Endpoint
end FeedbackProof
end
