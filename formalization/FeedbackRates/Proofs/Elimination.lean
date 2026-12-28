module

public import FeedbackRates.Proofs.FiniteLists

/-!
# Fourier–Motzkin elimination of a real variable from finite weak inequalities

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LinearTest
open Eff Computable
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

abbrev Row := List ℚ
abbrev System := List Row

def atQ (r : Row) (j : ℕ) := (r[j]?).getD 0
def rate (n : ℕ) (r : Row) := atQ r (n+1)
def val (n : ℕ) (r : Row) (x : ℕ → ℝ) :=
  (atQ r 0 : ℝ) + ∑ j ∈ Finset.range n, (rate j r:ℝ)*x j
def feasible (n : ℕ) (R : System) :=
  ∃ x, ∀ r ∈ R, 0 ≤ val n r x

theorem between (L U : Set ℝ) (l : L.Finite) (u : U.Finite)
    (h : ∀ x ∈ L, ∀ y ∈ U, x ≤ y) : ∃ t, (∀ x ∈ L, x ≤ t) ∧ ∀ y ∈ U, t ≤ y := by
  by_cases ne : L.Nonempty
  · exact ⟨sSup L,fun _ hx => le_csSup l.bddAbove hx,fun y hy =>
      csSup_le ne fun x hx => h x hx y hy⟩
  obtain ⟨t,b⟩ := u.bddBelow
  exact ⟨t,fun x hx => (ne ⟨x,hx⟩).elim,fun _ hy => b hy⟩

theorem eliminate (R : System) (a b : Row → ℝ) :
    (∃ t, ∀ r ∈ R, 0 ≤ b r + a r * t) ↔
      (∀ r ∈ R, a r = 0 → 0 ≤ b r) ∧
      ∀ r ∈ R, ∀ s ∈ R, 0 < a r → a s < 0 → 0 ≤ a r * b s - a s * b r := by
  constructor
  · rintro ⟨t,h⟩
    refine ⟨fun r hr z => by simpa [z] using h r hr,?_⟩
    intro r hr s hs pr ns
    linarith only [mul_nonneg pr.le (h s hs),mul_nonpos_of_nonpos_of_nonneg ns.le (h r hr)]
  rintro ⟨zero,mix⟩
  let q (r : Row) := -b r / a r
  let L := {r | r ∈ R ∧ 0 < a r}
  let U := {r | r ∈ R ∧ a r < 0}
  have lo : L.Finite := R.finite_toSet.subset fun _ hr => hr.1
  have hi : U.Finite := R.finite_toSet.subset fun _ hr => hr.1
  have h : ∀ x ∈ q '' L, ∀ y ∈ q '' U, x ≤ y := by
    rintro _ ⟨r,⟨hr,p⟩,rfl⟩ _ ⟨s,⟨hs,n⟩,rfl⟩
    simp only [q,div_le_iff₀ p,div_mul_eq_mul_div,le_div_iff_of_neg n]
    linarith [mix r hr s hs p n]
  obtain ⟨t,tl,tu⟩ := between _ _ (lo.image q) (hi.image q) h
  refine ⟨t,fun r hr => ?_⟩
  rcases lt_trichotomy (a r) 0 with n|z|p
  · have e := tu _ ⟨r,⟨hr,n⟩,rfl⟩
    unfold q at e
    rw [le_div_iff_of_neg n] at e
    linarith
  · simpa [z] using zero r hr z
  have e := tl _ ⟨r,⟨hr,p⟩,rfl⟩
  unfold q at e
  rw [div_le_iff₀ p] at e
  linarith

def combine (n : ℕ) (r s : Row) : Row :=
  tab (n+1) fun i => rate n r * atQ s i - rate n s * atQ r i

def reduce (n : ℕ) (R : System) : System :=
  R.flatMap fun r => (if rate n r = 0 then [r] else []) ++
    R.flatMap fun s => if 0 < rate n r ∧ rate n s < 0 then [combine n r s] else []

theorem val_combine (n : ℕ) (r s : Row) (x : ℕ → ℝ) :
    val n (combine n r s) x = rate n r * val n s x - rate n s * val n r x := by
  have h (j) (hj : j < n+1) : atQ (combine n r s) j =
      rate n r * atQ s j - rate n s * atQ r j := lookup hj _ _
  have t (j) (hj : j ∈ Finset.range n) :
      (rate j (combine n r s):ℝ)*x j =
        rate n r * ((rate j s:ℝ)*x j) - rate n s * ((rate j r:ℝ)*x j) := by
    rw [rate,h _ (Nat.succ_lt_succ (Finset.mem_range.mp hj))]
    push_cast
    simp only [rate]
    ring
  unfold val
  rw [h 0 (Nat.succ_pos _),Finset.sum_congr rfl t,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum]
  push_cast
  ring


theorem reduced (n : ℕ) (R : System) (x : ℕ → ℝ) :
    (∀ r ∈ reduce n R, 0 ≤ val n r x) ↔
      ∃ t, ∀ r ∈ R, 0 ≤ val n r x + (rate n r:ℝ) * t := by
  rw [eliminate]
  simp only [reduce,List.forall_mem_flatMap,List.forall_mem_append]
  have a (p : Prop) [Decidable p] (r : Row) :
      (∀ s ∈ (if p then [r] else [] : System), 0 ≤ val n s x) ↔ (p → 0 ≤ val n r x) := by
    split <;> simp_all
  simp only [a,val_combine,Rat.cast_eq_zero, Rat.cast_pos,Rat.cast_lt_zero,and_imp]
  exact ⟨fun h => ⟨fun r hr => (h r hr).1,fun r hr => (h r hr).2⟩,
    fun ⟨h,k⟩ r hr => ⟨h r hr,k r hr⟩⟩

theorem val_next (n : ℕ) (r : Row) (x : ℕ → ℝ) :
    val (n+1) r x = val n r x + (rate n r:ℝ)*x n := by
  rw [val,val,Finset.sum_range_succ,add_assoc]

theorem feasible_next (n : ℕ) (R : System) :
    feasible (n+1) R ↔ feasible n (reduce n R) := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x,(reduced n R x).mpr ⟨x n,fun r hr => by rw [← val_next]; exact h r hr⟩⟩
  rintro ⟨x,h⟩
  obtain ⟨t,b⟩ := (reduced n R x).mp h
  let y (j : ℕ) := if j = n then t else x j
  have e (r : Row) : val n r y = val n r x := by
    unfold val
    congr 1
    exact Finset.sum_congr rfl fun j hj => by simp [y,(Finset.mem_range.mp hj).ne]
  refine ⟨y,fun r hr => ?_⟩
  rw [val_next,e,show y n = t by simp [y]]
  exact b r hr

def step (p : ℕ × System) := (p.1-1,reduce (p.1-1) p.2)
def result (n : ℕ) (R : System) := (step^[n] (n,R)).2

theorem correct (n : ℕ) (R : System) :
    feasible n R ↔ ∀ r ∈ result n R, 0 ≤ atQ r 0 := by
  induction n generalizing R with
  | zero => simp [feasible,val,result]
  | succ n ih =>
    rw [feasible_next,ih,result,result,Function.iterate_succ_apply]
    rfl


variable {i : X → ℕ} {r s : X → Row} {R : X → System}

@[fun_prop] theorem catQ (hr : Computable r) (hi : Computable i) :
    Computable fun x => atQ (r x) (i x) := getD (get hr hi) (const 0)

@[fun_prop] theorem crate (hi : Computable i) (hr : Computable r) :
    Computable fun x => rate (i x) (r x) := catQ hr (natSucc hi)

@[fun_prop] theorem ccombine (hi : Computable i) (hr : Computable r) (hs : Computable s) :
    Computable fun x => combine (i x) (r x) (s x) := by
  unfold combine
  apply table (natSucc hi)
  apply qSub <;> apply qMul <;> fun_prop

@[fun_prop] theorem creduce (hi : Computable i) (hR : Computable R) :
    Computable fun x => reduce (i x) (R x) := by
  unfold reduce
  apply Eff.flatMap hR
  apply Eff.append
  · apply Eff.choose <;> fun_prop
  apply Eff.flatMap (hR.comp fst)
  apply Eff.choose
  · apply Eff.and <;> apply qLt <;> fun_prop
  · apply Eff.cons _ (const [])
    apply ccombine <;> fun_prop
  exact const []

@[fun_prop] theorem cstep : Computable step := by
  unfold step
  fun_prop

@[fun_prop] theorem cresult (hi : Computable i) (hR : Computable R) :
    Computable fun x => result (i x) (R x) := by
  apply Computable.comp snd
  exact recur (a := fun x n => step^[n] (i x,R x)) (step := fun t => step t.2.2)
    hi (hi.pair hR) (cstep.comp (snd.comp snd))
    (fun _ _ => Function.iterate_succ_apply' _ _ _)

@[fun_prop] theorem cfeasible (hi : Computable i) (hR : Computable R) :
    ComputablePred fun x => feasible (i x) (R x) := by
  simp only [correct]
  apply all_mem (cresult hi hR)
  exact qLe (const 0) (catQ snd (const 0))

end LinearTest
end FeedbackProof
end
