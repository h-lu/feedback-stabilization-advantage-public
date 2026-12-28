module

public import FeedbackRates.Proofs.DiagonalCost
public import FeedbackRates.Proofs.Balance

/-!
# The variational formula for arbitrary triangular families

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Tri
open Real (exp log)
variable {A : Family m d} {B : Family 2 d} {p q x t s u : ℝ} {a b j : Fin d} {w v : Word m}

theorem compact (m : ℕ) : IsCompact (frequencies m) := by
  have c : Continuous (fun x : Vec m => ∑ i, x i) := by fun_prop
  have e : frequencies m = Icc (0:Vec m) (fun _ => 1) ∩ {x | ∑ i, x i = (1:ℝ)} := by
    ext x
    constructor
    · rintro ⟨p,u⟩
      exact ⟨⟨p,fun i => (Finset.single_le_sum (f := x) (fun j _ => p j)
        (Finset.mem_univ i)).trans u.le⟩,u⟩
    exact fun h => ⟨h.1.1,h.2⟩
  rw [e]
  exact isCompact_Icc.inter_right (isClosed_eq c continuous_const)

theorem attains [NeZero d] (f : Vec d) : ∃ i, f i = sSup (Set.range f) := by
  have a := (Set.finite_range f).isCompact
  obtain ⟨x,h⟩ := a.exists_isGreatest (Set.range_nonempty _)
  obtain ⟨i,rfl⟩ := h.1
  exact ⟨i,h.csSup_eq.symm⟩

theorem under (f : Vec d) (i : Fin d) : f i ≤ sSup (Set.range f) :=
  le_csSup (Set.finite_range f).bddAbove (Set.mem_range_self _)

theorem above [NeZero d] (f : Vec d) (b : ∀ i, f i ≤ t) : sSup (Set.range f) ≤ t := by
  obtain ⟨i,e⟩ := attains f
  exact e ▸ b i

variable [NeZero m] [NeZero d]

theorem best_letter (h : upper A) (w : Word m) : ∃ j, L A^w.length ≤ |prod A w j j| := by
  obtain ⟨j,e⟩ := attains (fun i => |prod A w i i|)
  exact ⟨j,triangular_L h _ (abs_nonneg _) fun i => (under _ i).trans e.ge⟩

theorem lower (r : regular A) (h : upper A) {q : Vec m} (b : q ∈ frequencies m) :
    log (L A) ≤ sSup (Set.range (diagCost A q)) := by
  by_contra! lt
  let f (n : ℝ) (i) := ⌊q i * n⌋₊
  let c (j : Fin d) (i) := log |A i j j| - log (L A)
  have bound (j : Fin d) : ∀ᶠ n in atTop, (∑ i, (f n i : ℝ) * c j i) < 0 := by
    have l : (∑ i, q i * c j i) < 0 := by
      simpa only [c,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,b.2,one_mul,sub_neg,
        diagCost] using ((under (diagCost A q) j).trans_lt lt)
    have z : Tendsto (fun n : ℝ => ∑ i, ((f n i:ℝ) / n) * c j i) atTop
        (𝓝 (∑ i, q i*c j i)) :=
      tendsto_finsetSum _ fun i _ => (tendsto_nat_floor_mul_div_atTop (b.1 i)).mul_const _
    filter_upwards [z.eventually (gt_mem_nhds l),eventually_gt_atTop 0] with n t pn
    simp only [div_mul_eq_mul_div,← Finset.sum_div] at t
    simpa only [zero_mul] using (div_lt_iff₀ pn).mp t
  obtain ⟨n,t⟩ := (eventually_all.mpr bound).exists
  obtain ⟨w,hw⟩ := prescribe (f n)
  obtain ⟨j,v⟩ := best_letter h w
  have z := t j
  simp only [← hw,c,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,counts,← cost_count,
    sub_neg] at z
  rw [diag_exp r h,← Real.exp_log (Plane.regular_L r),← Real.exp_nat_mul] at v
  exact z.not_ge (Real.exp_le_exp.mp v)

theorem approx (r : regular A) (h : upper A) (p : log (L A) < t) :
    ∃ q ∈ frequencies m, ∀ j, diagCost A q j < t := by
  obtain ⟨w,nw,f⟩ := (L_iff eucl_norm (Real.exp_pos _)).mp
    ((Real.log_lt_iff_lt_exp (Plane.regular_L r)).mp p)
  refine ⟨_,empirical_mem nw,fun i => ?_⟩
  have b := (op_entry _ i i).trans_lt f
  rw [diag_exp r h,← Real.exp_nat_mul,mul_comm,Real.exp_lt_exp] at b
  rw [word_cost,div_lt_iff₀ (Plane.length_pos nw)]
  exact b

theorem formula (r : regular A) (h : upper A) :
    IsLeast ((fun q => sSup (Set.range (diagCost A q))) '' frequencies m) (log (L A)) := by
  choose q m' b using fun n => approx r h (lt_add_of_pos_right _ (Balance.tol_pos n))
  obtain ⟨p,i,φ,g,l⟩ := (compact m).tendsto_subseq m'
  refine ⟨⟨p,i,le_antisymm (above _ fun j => ?_) (lower r h i)⟩,?_⟩
  · have c : Continuous (fun q => diagCost A q j) := by unfold diagCost; fun_prop
    have e : Tendsto (fun n => log (L A) + Balance.tol (φ n)) atTop (𝓝 (log (L A))) := by
      simpa using (Balance.tol_zero.comp g.tendsto_atTop).const_add (log (L A))
    exact le_of_tendsto_of_tendsto (c.continuousAt.tendsto.comp l) e
      (Eventually.of_forall fun n => (b _ j).le)
  rintro _ ⟨q,hq,rfl⟩
  exact lower r h hq

end Tri
end FeedbackProof
end
