module

public import FeedbackRates.Proofs.SeparatedSlots
public import FeedbackRates.Proofs.EffectiveNames

/-!
# Upper arithmetical bounds for the two decision predicates

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hierarchy
open Eff Computable LinearTest
variable {X : Type} [Primcodable X] {D P S : X → Prop}

theorem re_all {R : X × ℕ → Prop} (h : REPred R) :
    piTwo fun x => ∀ i, R (x,i) := by
  obtain ⟨t,c,_,a⟩ := Eff.stages h
  have b : Computable fun x : X × ℕ × ℕ => t ((x.1,x.2.1),x.2.2) := by fun_prop
  exact ⟨_,of_bool b,fun _ => forall_congr' (fun _ => a _)⟩

theorem pi_of_re (h : REPred P) : piTwo P := by
  simpa using re_all (re_pull h (fst (β := ℕ)))

theorem add_test (a : ComputablePred D) (h : piTwo P) :
    piTwo fun x => D x ∧ P x := by
  obtain ⟨R,c,e⟩ := h
  refine ⟨_,Eff.and (pull a fst) c,fun x => ?_⟩
  dsimp only
  rw [e]
  exact ⟨fun ⟨d,b⟩ i => (b i).imp (fun _ u => ⟨d,u⟩),
    fun b => ⟨(b 0).choose_spec.1,fun i => (b i).imp (fun _ u => u.2)⟩⟩

theorem implies (a b : X × ℕ → Prop) (ha : REPred a) (hb : REPred b) :
    piTwo fun x => ∀ i, a (x,i) → b (x,i) := by
  obtain ⟨t,c,_,h⟩ := Eff.stages ha
  have p : Computable fun x : X × ℕ => t ((x.1,x.2.unpair.1),x.2.unpair.2) := by fun_prop
  have r : REPred (fun x : X × ℕ =>
      ¬ t ((x.1,x.2.unpair.1),x.2.unpair.2) = true ∨ b (x.1,x.2.unpair.1)) :=
    re_union (of_bool p).not.to_re (re_pull hb (fst.pair (fst.comp (unpair.comp snd))))
  have v : (fun x => ∀ i, a (x,i) → b (x,i)) =
      (fun x => ∀ j : ℕ, ¬ t ((x,j.unpair.1),j.unpair.2) = true ∨ b (x,j.unpair.1)) := by
    ext x
    constructor
    · intro u i
      exact or_iff_not_imp_left.mpr (fun q => u _ ((h _).mpr ⟨_,not_not.mp q⟩))
    intro u i bi
    obtain ⟨j,a⟩ := (h _).mp bi
    simpa [a] using u (Nat.pair i j)
  rw [v]
  exact re_all r

theorem not_strict {z : Input} (v : valid z) : ¬strict z ↔ equal z := by
  let : NeZero z.1 := ⟨v.1.ne'⟩
  let : NeZero z.2.1 := ⟨v.2.1.ne'⟩
  exact ⟨fun h => le_antisymm (F_le_L _) (le_of_not_gt h),fun e => (show F (read z) = L (read z) from e).not_lt⟩

theorem sigma_strict : sigmaTwo fun z => valid z ∧ strict z := by
  have p := implies _ _ (re_radius true) (re_radius false)
  unfold sigmaTwo
  convert p using 1
  ext z
  change ¬ (valid z ∧ F (read z) < L (read z)) ↔
    ∀ i, valid z ∧ F (read z) < (rat i : ℝ) → valid z ∧ L (read z) < (rat i : ℝ)
  constructor
  · intro h i a
    exact ⟨a.1,(le_of_not_gt (fun b => h ⟨a.1,b⟩)).trans_lt a.2⟩
  rintro h ⟨v,g⟩
  obtain ⟨q,x,y⟩ := exists_rat_btwn g
  obtain ⟨i,rfl⟩ := rat_onto q
  exact y.not_gt (h i ⟨v,x⟩).2

theorem pi_equal : piTwo fun z => valid z ∧ equal z := by
  have p := add_test cvalid sigma_strict
  convert p using 1
  ext z
  exact and_congr_right fun v => by simp [v,not_strict v]

theorem recovers {f : ℕ → X} (c : Computable f)
    {T : ℕ → Prop} (h : ∀ n, D (f n) ∧ (T n ↔ P (f n))) (d : decides D P) :
    REPred T ∧ REPred (fun n => ¬ T n) := by
  obtain ⟨g,p,a⟩ := d
  constructor
  · refine (re_graph (p.comp c) (const true)).of_eq fun n => ?_
    obtain ⟨b,w,l⟩ := a _ (h n).1
    rw [(h n).2,← l]
    exact ⟨fun r => Part.mem_unique w r,fun e => e ▸ w⟩
  refine (re_graph (p.comp c) (const false)).of_eq fun n => ?_
  obtain ⟨b,w,l⟩ := a _ (h n).1
  rw [(h n).2,← l]
  cases b
  · exact iff_of_true w (by decide)
  exact iff_of_false (fun r => Bool.false_ne_true (Part.mem_unique r w)) (by simp)

theorem undecidable (h : hard REPred D P) : ¬ decides D P := by
  obtain ⟨_,c,e⟩ := h _ re_halt
  exact fun d => no_complement (recovers c e d).2

end Hierarchy
end FeedbackProof
end
