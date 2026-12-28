module

public import FeedbackRates.Proofs.LowerCut
public import FeedbackRates.Proofs.DecisionRules
public import FeedbackRates.Proofs.BinaryReduction

/-!
# An undecidable entry with explicitly marked bit-template data

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

open Binary hiding rat
open Eff LowerCut Computable

theorem prove_undecidableEntry :
  ∃ (d : ℕ) (A : Family 2 (d+2)) (a b : Fin (d+2)) (u : Slot 2 (d+2))
      (c l : ℚ) (α : ℝ),
    rational A ∧ u.2.1 < u.2.2 ∧ c ≠ 0 ∧ α ∈ Ioo (0 : ℝ) 1 ∧ fromBelow α ∧
    bitTemplate (fun t : ℝ => put A u ((c : ℝ)*t + l)) ∧
    (∀ t ∈ Icc (0 : ℚ) 1, F (put A u ↑(c*t+l)) < 1 ↔ (t : ℝ) < α) ∧
    ¬ decides (fun n => rat n ∈ Icc (0 : ℚ) 1) (fun n => (rat n : ℝ) < α) ∧
    (∀ q : ℚ, let B := put A u q
              positiveTri B ∧ L B = 1 ∧ critical B a b ∧ Function.Injective B) ∧
    REPred (rationalGain A u) ∧ ¬ ComputablePred (rationalGain A u) ∧
    ¬ decides (fun z => ∃ q : ℚ, presents (put A u q) z) equal := by
  obtain ⟨α,ia,la,nd⟩ := exists_cut
  obtain ⟨d,P,i,j,b,h⟩ := cut_counter la
  have y : axis i j = 0 := by simp [axis,b.symm]
  let A := B P (axis i)
  let u := slot j
  have ra : rational A := Binary.rat _ _ (Qval.unit i)
  have p (q : ℚ) : positiveTri (put A u q) ∧ L (put A u q) = 1 ∧
      critical (put A u q) 0 (last d) ∧ Function.Injective (put A u q) := by
    have e : put A u q = B P (axis i + ((q:ℝ)/4) • axis j) := by
      simpa only [mul_div_cancel₀ _ (show (4:ℝ) ≠ 0 by norm_num)] using
        put_eq P (axis i) j y ((q:ℝ)/4)
    rw [e]
    exact ⟨positive _ _,(critical_rate _ _).2.2,(critical_rate _ _).1,injective _ _⟩
  have gain (t : ℚ) (it : t ∈ Icc (0:ℚ) 1) :
      F (put A u ↑(4*t+0)) < L (put A u ↑(4*t+0)) ↔ (t:ℝ) < α := by
    simp only [A,u,add_zero,Rat.cast_mul,Rat.cast_ofNat,put_eq _ _ _ y]
    exact h _ (by exact_mod_cast it.1)
  let c (n : ℕ) := pack (4*rat n+0)
  have cc : Computable c := by unfold c;fun_prop
  have test (n : ℕ) (v : LowerCut.admissible n) : rationalGain A u (c n) ↔ LowerCut.below α n := by
    simpa only [c,rationalGain,pack_spec,LowerCut.below] using gain (rat n) v
  obtain ⟨g,cg,pr⟩ := entry_record (by decide) (by omega) ra u (Exact.rat comp_rat)
  have s (n) : presents (put A u (rat n)) (g n) := pr n (p _).2.2.2
  have r (n) : strict (g n) ↔ rationalGain A u n := by
    rw [strict,(same_rates (s n)).1,(same_rates (s n)).2]
    exact Iff.rfl
  refine ⟨d,A,0,last d,u,4,0,α,ra,lt_top _,by norm_num,ia,la,?_,?_,nd,p,?_,?_,?_⟩
  · simp only [Rat.cast_ofNat,Rat.cast_zero,add_zero]
    exact unit_template P (axis i) j (Qval.unit _) y
  · intro t it
    simpa only [(p _).2.1] using gain t it
  · refine (LinearTest.re_cut true cg (const 1)).of_eq fun n => ?_
    change valid (g n) ∧ F (read (g n)) < ↑(1:ℚ) ↔ _
    rw [and_iff_right (s n).1,← r,strict,(same_rates (s n)).2,(p _).2.1,Rat.cast_one]
  · intro dec
    exact nd ((decides.of_comp (Eff.pull dec cc)).iff test)
  intro dec
  apply nd
  have r' : decides LowerCut.admissible (fun n => ¬equal (g (c n))) :=
    dec.not.comp (cg.comp cc) (fun n _ => ⟨rat (c n),s _⟩)
  apply r'.iff
  intro n v
  rw [← Hierarchy.not_strict (s _).1,not_not,r,test n v]

end FeedbackProof
end
