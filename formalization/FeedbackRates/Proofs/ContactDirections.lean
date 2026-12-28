module

public import FeedbackRates.Proofs.ContactRulings

/-!
# Passing from one transverse monomial to products in all four coordinates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}


theorem coeff_moments (p : depth w c L R) (m : e+r < R) (l : K+r ≤ L) (v : ℝ) :
    moments w (fun i => weight w c e i * along (w i) v ^ r) K := by
  intro d x y
  exact weighted_along p m (by have := d.isLt; omega) x.val y.val v

theorem direction (h : depth w c (L+1) (R+1)) (s : Fin 4) :
    depth w (fun i => c i * (w i s:ℝ)) L R := by
  intro e el j x z
  let f := weight w c e
  have g := h e (by omega)
  have a : ∑ i, f i * (w i 1:ℝ) * linear (w i) x.val z.val ^ j.val = 0 := by
    simpa [f,along] using weighted_along (e:=e) (r:=1) (j:=j.val)
      h (by omega) (by have := j.isLt; omega) x.val z.val 0
  have b : ∑ i, f i * (w i 3:ℝ) * linear (w i) x.val z.val ^ j.val = 0 := by
    simpa [f,weight,pow_succ,mul_assoc] using
      (h (e+1) (by omega)).real (j:=j.val) (by have := j.isLt; omega) x.val z.val
  have v : ∑ i, f i * second w x.val i * linear (w i) x.val z.val ^ j.val = 0 := by
    simpa only [pow_one,first,second,linear] using differentiate_many (j:=1) (k:=j.val)
      (a:=fun i => first w x.val i) (b:=fun i => second w x.val i)
      (c:=f) (fun y => g.real (by have := j.isLt; omega) x.val y) z.val
  have d : ∑ i, f i * (w i 2:ℝ) * linear (w i) x.val z.val ^ j.val = 0 := by
    rw [← v,← sub_zero (∑ i, f i * second w x.val i * linear (w i) x.val z.val ^ j.val),← mul_zero (x.val:ℝ),← b,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold second
    ring
  have o : ∑ i, f i * (w i 0:ℝ) * linear (w i) x.val z.val ^ j.val = 0 := by
    have p := g.real (j:=j.val+1) (by have := j.isLt; omega) x.val z.val
    calc
      _ = (∑ i, f i * linear (w i) x.val z.val ^ (j.val+1)) -
          (x.val:ℝ) * (∑ i, f i * (w i 1:ℝ) * linear (w i) x.val z.val ^ j.val) -
          (z.val:ℝ) * (∑ i, f i * second w x.val i * linear (w i) x.val z.val ^ j.val) := by
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [pow_succ,linear,second]
        ring
      _ = 0 := by rw [a,v,p]; ring
  have r : ∑ i, f i * (w i s:ℝ) * linear (w i) x.val z.val ^ j.val = 0 := by
    fin_cases s
    exact o
    exact a
    exact d
    exact b
  refine Eq.trans ?_ r
  apply Finset.sum_congr rfl
  intro i _
  unfold f weight
  ring

end Contact
end LogMatrix.Patch
end FeedbackProof
end
