module

public import FeedbackRates.Proofs.NegativeLine

/-!
# An extremal pair and the forward invariant half-line

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Line
open Real (exp log)
open Tri
variable {A : Family m 2} {B : Family 2 2} {P Q : Mat 2} {i j : Fin m}
  {p q x y t s u v : ℝ} {r : Fin 2 → Vec k}

theorem endpoint {S : Set ℝ} (ne : S.Nonempty) (nn : ∀ t ∈ S, 0 ≤ t)
    (cl : ∀ i t, t ∈ S → newSlope (A i)*t + newOffset (A i) s u ∈ S)
    (nz' : ∀ i, newSlope (A i) ≠ 0)
    (f : newOffset (A i) s u = 0) (f' : newOffset (A j) s u = 1)
    (px : 1 < newSlope (A i)) (py : 0 < newSlope (A j)) :
    ∃ r : ℝ, ∀ k, 0 < newSlope (A k) ∧ 0 ≤ (newSlope (A k)-1)*r + newOffset (A k) s u := by
  have runs : ∃ v ∈ S, 0 < v := by
    obtain ⟨a,ha⟩ := ne
    refine ⟨_,cl j a ha,?_⟩
    rw [f']
    exact add_pos_of_nonneg_of_pos (mul_nonneg py.le (nn a ha)) zero_lt_one
  obtain ⟨a,ha,pa⟩ := runs
  have orbit (n : ℕ) : newSlope (A i)^n*a ∈ S := by
    induction n with
    | zero => simpa
    | succ n ih => simpa only [f,add_zero,pow_succ',mul_assoc] using cl i _ ih
  refine ⟨sInf S,fun k => ?_⟩
  have bdd : BddBelow S := ⟨0,fun t ht => nn t ht⟩
  have pos : 0 < newSlope (A k) := by
    by_contra! le
    have neg := lt_of_le_of_ne le (nz' k)
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((-newOffset (A k) s u/newSlope (A k))/a) px
    rw [div_lt_iff₀ pa,div_lt_iff_of_neg neg] at hn
    linarith [nn _ (cl k _ (orbit n))]
  refine ⟨pos,?_⟩
  have l : (sInf S - newOffset (A k) s u) / newSlope (A k) ≤ sInf S := by
    apply le_csInf ne
    intro t ht
    rw [div_le_iff₀ pos]
    linarith [csInf_le bdd (cl k _ ht)]
  rw [div_le_iff₀ pos] at l
  linarith

theorem extreme [NeZero m] (g : regular A) (h : upper A)
    (ps : s ≠ 0) (f : newOffset (A i) s u = 0) (f' : newOffset (A j) s u = 1)
    (px : 1 < newSlope (A i)) (py : 0 < newSlope (A j))
    (axisLt : |A j 0 0| < L A) (neg : ∀ a > 0, shrinks (view A s u) (L A) (point (-a)))
    (e : F A = L A) :
    ∃ r : ℝ, ∀ k, 0 < newSlope (A k) ∧ 0 ≤ (newSlope (A k)-1)*r + newOffset (A k) s u := by
  let S : Set ℝ := {t | ¬ shrinks (view A s u) (L A) (point t)}
  have ne : S.Nonempty := by
    by_contra none
    have b (t : ℝ) : shrinks (view A s u) (L A) (point t) :=
      by_contra fun l => none ⟨t,l⟩
    have z := shrinks_F (Plane.regular_L g).le
      (plane_cases (fun _ hyp => shrinks_smul hyp) (shrinks_eigen j (axis_action A j s u) axisLt) b)
    exact z.ne ((view_rates h ps u).1.symm.trans e)
  refine endpoint ne ?_ ?_ (fun k => div_ne_zero (nz g h k 0) (nz g h k 1)) f f' px py
  · intro t ht
    by_contra! l
    exact ht (by simpa using neg (-t) (neg_pos.mpr l))
  intro k t ht hyp
  apply ht
  apply shrinks_pull (Plane.regular_L g) [k]
  rw [prod_cons,prod_nil,Matrix.one_mul,action g h]
  exact shrinks_smul hyp _

end Line

open Line

theorem prove_halfLine :
  ∀ (m : ℕ) (A : Family m 2), regular A → upper A →
    ∀ i j, crossing (duo (A i) (A j)) → ¬ Commute (A i) (A j) →
    L (duo (A i) (A j)) = L A →
      (((A i).det < 0 ∨ (A j).det < 0) → F A < L A) ∧
      (0 < (A i).det → 0 < (A j).det →
        ∃ s u : ℝ, s ≠ 0 ∧ newOffset (A i) s u = 0 ∧ newOffset (A j) s u = 1 ∧
          1 < newSlope (A i) ∧ newSlope (A j) ∈ Ioo (0 : ℝ) 1 ∧
          (F A = L A ↔ ∃ r : ℝ, ∀ h, 0 < newSlope (A h) ∧
            0 ≤ (newSlope (A h) - 1) * r + newOffset (A h) s u)) := by
  intro m A g h i j c e l
  let : NeZero m := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let B := duo (A i) (A j)
  let σ : Fin 2 → Fin m := ![i,j]
  have b : B = A ∘ σ := by funext k; fin_cases k <;> rfl
  have gb : regular B := by rw [b]; exact fun k => g (σ k)
  have hb : upper B := by rw [b]; exact fun k => h (σ k)
  constructor
  · intro z
    have test : crossTest B := by
      refine ⟨c,e,?_⟩
      exact z.elim (fun a => ⟨0,a⟩) (fun a => ⟨1,a⟩)
    have sub : range B ⊆ range A := by rw [b]; exact range_comp_subset_range _ _
    exact (range_bound sub).1.trans_lt ((suffices_cross gb hb test).trans_eq l)
  intro pos neg
  obtain ⟨s,u,ps,f,f'⟩ := choose_chart gb hb c e
  have px : 1 < newSlope (B 0) := by
    simpa only [abs_of_pos ((sign gb hb 0).2.mpr pos)] using slope_high gb hb c
  have py : newSlope (B 1) ∈ Ioo (0:ℝ) 1 :=
    ⟨(sign gb hb 1).2.mpr neg,(le_abs_self _).trans_lt (slope_low gb hb c)⟩
  refine ⟨s,u,ps,f,f',px,py,?_,fun ⟨_,z⟩ => invariant g h ps z⟩
  intro eq
  refine extreme (i := i) (j := j) g h ps f f' px py.1 ((contract_axis gb hb c py).trans_eq l)
    ?_ eq
  intro a pa ε pe
  obtain ⟨w,hw⟩ := negative gb hb c f f' px py pa ε pe
  refine ⟨w.map σ,?_⟩
  rw [prod_map,List.length_map,← l]
  rw [show duo (A i) (A j) = A ∘ σ from b]
  rw [b] at hw
  exact hw

end FeedbackProof
end
