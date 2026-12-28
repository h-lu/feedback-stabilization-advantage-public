module

public import FeedbackRates.Proofs.RateHierarchy

/-!
# A noncomputable lower cut from stage approximations to the halting set

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LowerCut
open Eff Computable
variable {t : ℕ × ℕ → Bool}

def mass (e : ℕ) : ℚ := (1/4)^(e+1)
def part (t : ℕ × ℕ → Bool) (n e : ℕ) : ℚ := if t (e,n) then mass e else 0
def q (t : ℕ × ℕ → Bool) (n : ℕ) := ∑ e ∈ Finset.range n, part t n e

theorem weight (e : ℕ) : 0 < mass e := by unfold mass; positivity

theorem nonneg (t : ℕ × ℕ → Bool) (n e : ℕ) : 0 ≤ part t n e := by
  unfold part
  split
  · exact (weight _).le
  exact le_rfl

theorem up (h : tracks t halt) {n m : ℕ} (a : n ≤ m) (e : ℕ) :
    part t n e ≤ part t m e := by
  by_cases b : t (e,n) = true
  · simp [part,b,h.2.1 _ _ _ a b]
  simpa [part,b] using nonneg t m e

theorem increasing (h : tracks t halt) : Monotone (q t) := by
  intro n m a
  apply le_trans (Finset.sum_le_sum (s := Finset.range n) (fun i _ => up h a i))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono a) fun _ _ _ => nonneg _ _ _

theorem bound (n : ℕ) : q t n ≤ 1/3 := by
  have e : ∑ j ∈ Finset.range n, mass j = (1-(1/4)^n)/3 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,mass,pow_succ]
      ring
  apply le_trans (b := ∑ j ∈ Finset.range n, mass j)
  · apply Finset.sum_le_sum
    intro i _
    unfold part
    split
    · exact le_rfl
    exact (weight _).le
  rw [e]
  linarith [show 0 < (1/4:ℚ)^n by positivity]

theorem jump (h : tracks t halt) {n m e : ℕ} (a : e < n) (b : n ≤ m)
    (c : t (e,n) ≠ true) (g : t (e,m) = true) :
    q t n + mass e ≤ q t m := by
  have v := Finset.single_le_sum (f := fun i => part t m i - part t n i)
    (fun i _ => sub_nonneg.mpr (up h b i)) (Finset.mem_range.mpr a)
  rw [Finset.sum_sub_distrib] at v
  have f : part t m e - part t n e = mass e := by simp [part,c,g]
  rw [f] at v
  have u : ∑ i ∈ Finset.range n, part t m i ≤ q t m :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono b) (fun _ _ _ => nonneg _ _ _)
  unfold q at *
  linarith

theorem computable (h : tracks t halt) : Computable (q t) := by
  refine sumQ (s := part t) Computable.id ?_
  exact Eff.choose (of_bool (h.1.comp (snd.pair fst))) (by unfold mass;fun_prop) (const 0)


def ask (t : ℕ × ℕ → Bool) (e n : ℕ) := q t n + mass e / 2
theorem legal (t : ℕ × ℕ → Bool) (e n : ℕ) : ask t e n ∈ Icc (0:ℚ) 1 := by
  have a : 0 ≤ q t n := Finset.sum_nonneg (fun _ _ => nonneg _ _ _)
  have b : mass e ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have g := bound (t := t) n
  unfold ask
  constructor <;> linarith [weight e]

variable {α : ℝ}

theorem recognizes (h : tracks t halt)
    (r : Tendsto (fun n => (q t n:ℝ)) atTop (𝓝 α)) (e : ℕ) :
    ¬ halt e ↔ ∃ n, e < n ∧ t (e,n) ≠ true ∧ ¬ (ask t e n:ℝ) < α := by
  have p : 0 < (mass e:ℝ) := by exact_mod_cast weight e
  constructor
  · intro a
    obtain ⟨n,b,c⟩ := ((eventually_gt_atTop e).and
      (r.eventually_const_lt (show α - mass e / 2 < α by linarith))).exists
    refine ⟨n,b,fun k => a ((h.2.2 e).mpr ⟨n,k⟩),?_⟩
    unfold ask
    push_cast
    linarith
  rintro ⟨n,a,b,c⟩ u
  obtain ⟨j,v⟩ := (h.2.2 e).mp u
  have am : Monotone (fun n => (q t n:ℝ)) := fun i j a => by dsimp; exact_mod_cast increasing h a
  have z := am.ge_of_tendsto r (max n j)
  have y : (q t n:ℝ) + mass e ≤ q t (max n j) := by
    exact_mod_cast jump h a (le_max_left n j) b (h.2.1 _ _ _ (le_max_right _ _) v)
  apply c
  unfold ask
  push_cast
  linarith

def admissible (n : ℕ) := rat n ∈ Icc (0:ℚ) 1
def below (α : ℝ) (n : ℕ) := (rat n:ℝ) < α

theorem impossible (h : tracks t halt)
    (r : Tendsto (fun n => (q t n:ℝ)) atTop (𝓝 α)) : ¬ decides admissible (below α) := by
  rintro ⟨g,c,s⟩
  have cq := computable h
  let u (x : ℕ × ℕ) := pack (ask t x.1 x.2)
  have cu : Computable u := by unfold u ask mass; fun_prop
  have v : REPred fun x : ℕ × ℕ => ¬ (ask t x.1 x.2 : ℝ) < α := by
    refine (re_graph (c.comp cu) (const false)).of_eq fun x => ?_
    obtain ⟨b,e,a⟩ := s (u x) (by simp only [admissible,u,pack_spec]; exact legal _ _ _)
    simp only [below,u,pack_spec] at a
    rw [← a]
    cases b
    · exact iff_of_true e (by decide)
    exact iff_of_false (fun r => Bool.false_ne_true (Part.mem_unique r e)) (by simp)
  apply no_complement
  refine (re_exists (re_inter (p := fun x : ℕ × ℕ => x.1 < x.2) ?_
    (re_inter (of_bool h.1).not.to_re v))).of_eq (fun e => (recognizes h r e).symm)
  apply ComputablePred.to_re
  fun_prop

theorem exists_cut : ∃ α ∈ Ioo (0:ℝ) 1, fromBelow α ∧ ¬ decides admissible (below α) := by
  obtain ⟨t,h⟩ := Eff.stages re_halt
  have m : Monotone (fun n => (q t n:ℝ)) := fun i j a => by dsimp; exact_mod_cast increasing h a
  let α := ⨆ i, (q t i:ℝ)
  have b (i) : (q t i:ℝ) ≤ 1/3 := by simpa using (Rat.cast_le (K := ℝ)).mpr (bound (t := t) i)
  have r : Tendsto (fun n => (q t n:ℝ)) atTop (𝓝 α) :=
    tendsto_atTop_ciSup m ⟨1/3,by rintro _ ⟨i,rfl⟩; exact b i⟩
  have a := impossible h r
  refine ⟨α,⟨?_,(le_of_tendsto r (Eventually.of_forall b)).trans_lt (by norm_num)⟩,
    ⟨pack ∘ q t,comp_pack.comp (computable h),by simpa [pack_spec] using increasing h,
      by simpa [pack_spec] using r⟩,a⟩
  by_contra! z
  apply a
  refine ⟨fun _ => Part.some false,(const false).partrec,fun n v => ⟨false,Part.mem_some _,?_⟩⟩
  exact iff_of_false (by decide) (not_lt_of_ge (z.trans (by exact_mod_cast v.1)))

end LowerCut
end FeedbackProof
end
