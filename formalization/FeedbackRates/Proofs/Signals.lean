module

public import FeedbackRates.Proofs.Rates

/-!
# Compact signal space and concatenation with bounded overshoot

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

variable {N : Vec d → ℝ} {A : Family m d} {x : Vec d} {r s R : ℝ}

theorem first_add (σ : ℕ → Fin m) (n l : ℕ) :
    first σ (n+l) = first σ n ++ first (fun j => σ (n+j)) l := by
  simp [first, List.range_add, List.map_map, Function.comp_def]

theorem first_cons (σ : ℕ → Fin m) (n : ℕ) :
    first σ (n+1) = σ 0 :: first (fun j => σ (1+j)) n := by
  rw [Nat.add_comm,first_add]
  rfl

theorem first_ofFn (σ : ℕ → Fin m) (n : ℕ) :
    first σ n = List.ofFn (fun i : Fin n => σ i) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [first]

theorem continuous_first {Y : Type} [TopologicalSpace Y] (G : Word m → Y) (n : ℕ) :
    Continuous fun σ => G (first σ n) := by
  simp_rw [first_ofFn]
  have hf : Continuous (fun f : Fin n → Fin m => G (List.ofFn f)) :=
    continuous_of_discreteTopology
  exact hf.comp (f := fun σ : ℕ → Fin m => fun i : Fin n => σ i)
    (continuous_pi fun _ => continuous_apply _)

theorem signal_of_word [NeZero m] (w : Word m) :
    ∃ σ, ∀ n ≤ w.length, first σ n = w.take n := by
  refine ⟨fun i => w[i]?.getD 0, ?_⟩
  intro n hn
  apply List.ext_getElem
  · simp [min_eq_left hn]
  · intro i hi hj
    have hw : i < w.length := (show i < n by simpa using hi).trans_le hn
    simp [first, List.getElem?_eq_getElem hw]

theorem signal_compact [NeZero m] (G : Word m → ℝ) (b : ℕ → ℝ)
    (h : ∀ n, ∃ w : Word m, n ≤ w.length ∧ ∀ j ≤ n, G (w.take j) ≤ b j) :
    ∃ σ, ∀ n, G (first σ n) ≤ b n := by
  let V (n : ℕ) := {σ | G (first σ n) ≤ b n}
  have closed (n) : IsClosed (V n) := isClosed_le (continuous_first G n) continuous_const
  have finite (t : Finset ℕ) : ((univ : Set (ℕ → Fin m)) ∩ ⋂ i ∈ t, V i).Nonempty := by
    obtain ⟨w,hw,bw⟩ := h (t.sup id)
    obtain ⟨σ,hσ⟩ := signal_of_word w
    refine ⟨σ,mem_univ _,mem_iInter₂.mpr ?_⟩
    intro j hj
    have hj' : j ≤ t.sup id := Finset.le_sup (f := id) hj
    change G (first σ j) ≤ b j
    rw [hσ j (hj'.trans hw)]
    exact bw j hj'
  obtain ⟨σ,_,hs⟩ := isCompact_univ.inter_iInter_nonempty V closed finite
  exact ⟨σ,mem_iInter.mp hs⟩

/-- At each endpoint there is a good next block. The rule need not be consistent
for different finite horizons. Compactness supplies one infinite path. -/
theorem concatenate [NeZero m] (G : Word m → ℝ) {k : ℕ} (hs : 0 < s)
    (hR : 0 ≤ R) (hn : ∀ w, 0 ≤ G w)
    (step : ∀ u v, G (u ++ v) ≤ R ^ v.length * G u)
    (good : ∀ u, ∃ v : Word m, v ≠ [] ∧ v.length ≤ k ∧ G (u ++ v) ≤ s^v.length * G u) :
    ∃ σ, ∀ n, G (first σ n) ≤ (max 1 (R/s))^k * s^n * G [] := by
  let C := (max 1 (R/s))^k
  have hC : 1 ≤ C := one_le_pow₀ (le_max_left _ _)
  have small (j : ℕ) (hj : j ≤ k) : R^j ≤ C * s^j := by
    rw [← div_le_iff₀ (pow_pos hs _), ← div_pow]
    exact (pow_le_pow_left₀ (div_nonneg hR hs.le) (le_max_right _ _) j).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  have claim (n : ℕ) (u : Word m) :
      ∃ w : Word m, n ≤ w.length ∧ ∀ j ≤ n, G (u ++ w.take j) ≤ C * s^j * G u := by
    induction n using Nat.strong_induction_on generalizing u with
    | ind n ih =>
      obtain ⟨v,hv,kv,bv⟩ := good u
      have hv' := List.length_pos_iff.mpr hv
      have base (j : ℕ) (hj : j ≤ v.length) :
          G (u ++ v.take j) ≤ C * s^j * G u := by
        apply (step _ _).trans
        rw [List.length_take, min_eq_left hj]
        exact mul_le_mul_of_nonneg_right (small _ (hj.trans kv)) (hn _)
      by_cases e : n ≤ v.length
      · exact ⟨v,e,fun j hj => base j (hj.trans e)⟩
      obtain ⟨t,ht,bt⟩ := ih (n-v.length) (by omega) (u++v)
      refine ⟨v++t, by rw [List.length_append]; omega, ?_⟩
      intro j hj
      by_cases l : j ≤ v.length
      · rw [List.take_append_of_le_length l]
        exact base j l
      rw [List.take_append, List.take_of_length_le (by omega : v.length ≤ j), ← List.append_assoc]
      apply (bt (j-v.length) (by omega)).trans
      calc
        _ ≤ C * s^(j-v.length) * (s^v.length * G u) :=
          mul_le_mul_of_nonneg_left bv (mul_nonneg (zero_le_one.trans hC) (by positivity))
        _ = _ := by
          rw [← mul_assoc, mul_assoc C, ← pow_add, Nat.sub_add_cancel (by omega)]
  apply signal_compact
  intro n
  simpa using claim n []

section
variable [NeZero m] [NeZero d]

theorem block_common (h : IsNorm N) (hs : 0 < s) {v : Word m} (hv : v ≠ [])
    (b : op N (prod A v) ≤ s^v.length) : s ∈ commonRates A N := by
  obtain ⟨R,hR,bR⟩ := global_bound A h
  have step (u w : Word m) : op N (prod A (u++w)) ≤ R^w.length * op N (prod A u) := by
    rw [prod_append]
    exact (h.op_mul _ _).trans (mul_le_mul_of_nonneg_right (bR _) (h.op_nn _))
  obtain ⟨σ,bσ⟩ := concatenate (fun w => op N (prod A w)) (k := v.length) hs
    (zero_le_one.trans hR) (fun _ => h.op_nn _) step (fun u => by
      refine ⟨v,hv,le_rfl,?_⟩
      rw [prod_append]
      exact (h.op_mul _ _).trans (mul_le_mul_of_nonneg_right b (h.op_nn _)))
  refine ⟨hs,σ,(max 1 (R/s))^v.length,pow_pos (lt_max_of_lt_left zero_lt_one) v.length,?_⟩
  intro x n
  apply (h.apply_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (h.nn _)
  simpa only [prod_nil,h.op_one,mul_one] using bσ n

theorem block_point (A : Family m d) (h : IsNorm N) (hs : 0 < s) (cov : covers A N s k) :
    ∃ C > 0, ∀ x, ∃ σ, boundedAt A N s C σ x := by
  obtain ⟨R,hR,bR⟩ := global_bound A h
  have good (x : Vec d) :
      ∃ v : Word m, v ≠ [] ∧ v.length ≤ k ∧ N ((prod A v).mulVec x) ≤ s^v.length * N x := by
    by_cases hx : x = 0
    · obtain ⟨y,hy⟩ := h.sphere_ne
      obtain ⟨v,hv,kv,_⟩ := cov y hy
      exact ⟨v,hv,kv,by simp [hx,h.zero]⟩
    obtain ⟨v,hv,kv,bv⟩ := cov _ (h.unit hx)
    rw [Matrix.mulVec_smul,h.smul,abs_of_pos (inv_pos.mpr (h.pos hx)),
      inv_mul_lt_iff₀ (h.pos hx), mul_comm] at bv
    exact ⟨v,hv,kv,bv.le⟩
  refine ⟨(max 1 (R/s))^k, pow_pos (lt_max_of_lt_left zero_lt_one) k, ?_⟩
  intro x
  have step (u v : Word m) :
      N ((prod A (u++v)).mulVec x) ≤ R^v.length * N ((prod A u).mulVec x) := by
    rw [prod_act]
    exact (h.apply_le _ _).trans (mul_le_mul_of_nonneg_right (bR _) (h.nn _))
  obtain ⟨σ,bσ⟩ := concatenate (fun w => N ((prod A w).mulVec x)) (k := k) hs
    (zero_le_one.trans hR) (fun _ => h.nn _) step (fun u => by
      obtain ⟨v,hv,kv,bv⟩ := good ((prod A u).mulVec x)
      exact ⟨v,hv,kv,by rw [prod_act]; exact bv⟩)
  exact ⟨σ, by simpa only [boundedAt,prod_nil,Matrix.one_mulVec] using bσ⟩

end
end FeedbackProof
end
