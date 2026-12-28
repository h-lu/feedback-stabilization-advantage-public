module

public import FeedbackRates.Proofs.CubeTest
public import FeedbackRates.Proofs.Stages

/-!
# Two finite predicates enumerating strict rational upper cuts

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

theorem sup_eq [NeZero d] : (supNorm (d := d)) = fun x => ‖x‖ := by
  funext x
  apply le_antisymm
  · exact csSup_le (range_nonempty _) (by rintro _ ⟨i,rfl⟩; exact norm_le_pi_norm x i)
  exact (pi_norm_le_iff_of_nonempty _).mpr fun i =>
    le_csSup (Set.finite_range _).bddAbove (mem_range_self i)

theorem radius_iff (b : Bool) (z : Input) (h : valid z) (r : ℚ) :
    radius b (read z) < r ↔ (0 < r ∧ ∃ n, test b z r n) := by
  let : NeZero z.1 := ⟨h.1.ne'⟩
  let : NeZero z.2.1 := ⟨h.2.1.ne'⟩
  have p : 0 ≤ radius b (read z) := by
    cases b
    · exact L_nn _
    exact F_nn _
  by_cases pr : 0 < r
  · have t : (0:ℝ) < r := by exact_mod_cast pr
    rw [and_iff_right pr]
    cases b
    · change L (read z) < _ ↔ _
      rw [L_iff pi_norm t]
      simp only [common z pr]
      exact ⟨fun ⟨w,e,b⟩ => ⟨_,w,e,le_rfl,b⟩,fun ⟨_,w,e,_,b⟩ => ⟨w,e,b⟩⟩
    change F (read z) < _ ↔ _
    rw [F_iff pi_norm t]
    simp only [feedback z pr]
    constructor
    · intro cov
      obtain ⟨s,hs,k,_,hc⟩ := cover_small pi_norm t cov
      refine ⟨k,fun x hx => ?_⟩
      obtain ⟨w,ne,l,e⟩ := hc x hx
      exact ⟨w,ne,l,e.trans_le (pow_le_pow_left₀ hs.1.le hs.2.le _)⟩
    rintro ⟨k,hk⟩ x hx
    obtain ⟨w,ne,_,e⟩ := hk x hx
    exact ⟨w,ne,e⟩
  have l : (r:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt pr
  simp [pr,not_lt.mpr (l.trans p)]

theorem re_radius (b : Bool) :
    REPred (fun x : Input × ℕ => valid x.1 ∧ radius b (read x.1) < (rat x.2 : ℝ)) := by
  have t : ComputablePred fun x : (Input × ℕ) × ℕ =>
      test b x.1.1 (rat x.1.2) x.2 := ctest b (fst.comp fst) (comp_rat.comp (snd.comp fst)) snd
  have v := Eff.and (pull cvalid (fst (β := ℕ))) (qLt (const 0) (comp_rat.comp snd))
  refine (re_inter v.to_re (re_ex t)).of_eq fun x => ?_
  by_cases h : valid x.1
  · simp [radius_iff b _ h,h]
  simp [h]

theorem re_cut (b : Bool) {z : X → Input} {r : X → ℚ} (hz : Computable z) (hr : Computable r) :
    REPred fun x => valid (z x) ∧ radius b (read (z x)) < (r x:ℝ) :=
  (re_pull (re_radius b) (hz.pair (comp_pack.comp hr))).of_eq fun x => by simp [pack_spec]

theorem ccover : ComputablePred (fun x : Input × ℕ × ℕ =>
    valid x.1 ∧ 0 < rat x.2.1 ∧ covers (read x.1) supNorm (rat x.2.1) x.2.2) := by
  have h : ComputablePred fun x : Input × ℕ × ℕ =>
      test true x.1 (rat x.2.1) x.2.2 := ctest true fst (comp_rat.comp (fst.comp snd)) (snd.comp snd)
  refine (Eff.and (pull cvalid fst) (Eff.and (qLt (const 0) (comp_rat.comp (fst.comp snd))) h)).of_eq
    fun x => ?_
  refine and_congr_right fun v => and_congr_right fun p => ?_
  let : NeZero x.1.2.1 := ⟨v.2.1.ne'⟩
  rw [sup_eq]
  exact feedback x.1 p _


theorem equality (z : Input) (hz : valid z) :
    equal z ↔ ∀ r : ℚ, 0 < r → ∀ n ≥ 1, covers (read z) supNorm r n →
      ∃ w, w ≠ [] ∧ op supNorm (prod (read z) w) < (r : ℝ)^w.length := by
  let : NeZero z.1 := ⟨hz.1.ne'⟩
  let : NeZero z.2.1 := ⟨hz.2.1.ne'⟩
  rw [sup_eq]
  constructor
  · intro e r p n _ h
    have t : (0:ℝ) < r := by exact_mod_cast p
    rw [← L_iff pi_norm t,← show F (read z) = L (read z) from e,F_iff pi_norm t]
    intro x hx
    obtain ⟨w,v,_,b⟩ := h x hx
    exact ⟨_,v,b⟩
  intro a
  refine (F_le_L (read z)).eq_or_lt.elim id (fun lt => False.elim ?_)
  obtain ⟨r,l,u⟩ := exists_rat_btwn lt
  have t := (F_nn _).trans_lt l
  obtain ⟨s,hs,k,pk,hk⟩ := cover_small pi_norm t (F_contract pi_norm l)
  apply u.not_gt
  rw [L_iff pi_norm t]
  refine a r (by exact_mod_cast t) k pk (fun x hx => ?_)
  obtain ⟨w,ne,b,e⟩ := hk x hx
  exact ⟨w,ne,b,e.trans_le (pow_le_pow_left₀ hs.1.le hs.2.le _)⟩

theorem re_value {e n k : X → ℕ} (he : Computable e) (hn : Computable n) (hk : Computable k) :
    REPred fun x => k x ∈ run (e x) (n x) := by
  have c : ComputablePred fun x : X × ℕ => sim (e x.1) (n x.1) x.2 = some (k x.1) :=
    Eff.eq (sim_comp (he.comp fst) (hn.comp fst) snd) (optionSome (hk.comp fst))
  exact (re_ex c).of_eq fun x => (Nat.Partrec.Code.evaln_complete (c := Nat.Partrec.Code.ofNatCode
    (e x)) (n := n x) (x := k x)).symm

def checkName (x : (Input × ℕ) × ℕ) :=
  x.2.unpair.2 ∈ run x.1.2 x.2.unpair.1 ∧
  valid x.1.1 ∧ F (read x.1.1) < ((rat x.2.unpair.2 - (2:ℚ)⁻¹ ^ x.2.unpair.1 : ℚ):ℝ)

theorem re_checkName : REPred checkName := by
  have e : Computable fun x : (Input × ℕ) × ℕ => x.2.unpair := unpair.comp snd
  exact re_inter (re_value (snd.comp fst) (fst.comp e) (snd.comp e))
    (re_cut true (fst.comp fst) (qSub (comp_rat.comp (snd.comp e)) (qPow (const _) (fst.comp e))))

theorem named (x : Input × ℕ) (v : valid x.1) (n : namesL x.1 x.2) :
    (∃ i, checkName (x,i)) ↔ strict x.1 := by
  constructor
  · rintro ⟨i,h,_,b⟩
    obtain ⟨q,hq,le⟩ := n i.unpair.1
    have e : i.unpair.2 = q := Part.mem_unique h hq
    change F (read x.1) < ((rat i.unpair.2 - (2:ℚ)⁻¹ ^ i.unpair.1 : ℚ):ℝ) at b
    rw [e] at b
    push_cast at b
    unfold strict
    linarith [(abs_le.mp le).2]
  intro lt
  unfold strict at lt
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num : (2:ℝ)⁻¹ < 1)
  obtain ⟨k,hk⟩ := (t.eventually (gt_mem_nhds
    (show (0:ℝ) < (L (read x.1)-F (read x.1))/2 by linarith))).exists
  obtain ⟨q,hq,le⟩ := n k
  refine ⟨Nat.pair k q,?_⟩
  simp only [checkName,Nat.unpair_pair,hq,v,true_and]
  push_cast
  linarith [(abs_le.mp le).1]

end LinearTest
open LinearTest Eff Computable

theorem prove_rateSearches :
  (∀ feedback : Bool, REPred (fun x : Input × ℕ =>
    valid x.1 ∧ radius feedback (read x.1) < (rat x.2 : ℝ))) ∧
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ namesL x.1 x.2)
    (fun x => strict x.1) := by
  exact ⟨re_radius,_,re_exists re_checkName,fun x h => named x h.1 h.2⟩

theorem prove_separatedEquality :
  onDomain REPred (fun x : Input × ℕ => valid x.1 ∧ 0 < rat x.2 ∧ F (read x.1) = 1 ∧
    (L (read x.1) = 1 ∨ 1 + (rat x.2 : ℝ) ≤ L (read x.1))) (fun x => equal x.1) := by
  have h := re_cut false (fst (α := Input) (β := ℕ))
    (qAdd (const 1) (comp_rat.comp snd))
  refine ⟨_,h,?_⟩
  rintro x ⟨v,p,f,e⟩
  change (valid x.1 ∧ L (read x.1) < ((1+rat x.2:ℚ):ℝ)) ↔ F (read x.1) = L (read x.1)
  have t : (0:ℝ) < rat x.2 := by exact_mod_cast p
  rw [and_iff_right v,f]
  push_cast
  rcases e with e|e
  · rw [e]; simp [t]
  exact iff_of_false e.not_gt (by linarith)

end FeedbackProof
end
