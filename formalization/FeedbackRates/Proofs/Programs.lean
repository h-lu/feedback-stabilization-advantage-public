module

public import FeedbackRates.Proofs.Model

/-!
# Bounded simulation, compilation of parameters and program classes

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
variable {X Y Z W : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable W]
  {p q : X → Prop} {f : X → Y} {u v : X → ℕ}

open Nat.Partrec (Code)
open Nat.Partrec.Code

theorem pull {p : Y → Prop} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred fun x => p (f x) := by
  classical
  exact Computable.computablePred (hp.decide.comp hf)

theorem re_pull {p : Y → Prop} (hp : REPred p) (hf : Computable f) :
    REPred fun x => p (f x) := Partrec.comp hp hf

theorem of_bool {f : X → Bool} (h : Computable f) : ComputablePred fun x => f x = true :=
  ComputablePred.computable_iff.mpr ⟨f,h,rfl⟩

theorem and (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun x => p x ∧ q x := by
  classical
  exact (of_bool (Primrec.and.to_comp.comp hp.decide hq.decide)).of_eq (by simp)

theorem or (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred fun x => p x ∨ q x := by
  classical
  exact (of_bool (Primrec.or.to_comp.comp hp.decide hq.decide)).of_eq (by simp)

theorem choose [DecidablePred p] {g : X → Y} (hp : ComputablePred p) (hf : Computable f)
    (hg : Computable g) : Computable fun x => if p x then f x else g x := by
  simpa [Bool.cond_decide] using Computable.cond hp.decide hf hg

theorem ofNat_code : Computable ofNatCode := (Primrec.ofNat Code).to_comp

theorem run_code (c : Code) (n : ℕ) : run (encode c) n = eval c n := by
  rw [run,← ofNatCode_eq,Denumerable.ofNat_encode]

theorem run_part : Partrec₂ run := eval_part.comp (ofNat_code.comp fst) snd

def sim (e n t : ℕ) := evaln t (ofNatCode e) n

theorem sim_comp {t : X → ℕ} (hu : Computable u) (hv : Computable v) (ht : Computable t) :
    Computable fun x => sim (u x) (v x) (t x) :=
  primrec_evaln.to_comp.comp ((ht.pair (ofNat_code.comp hu)).pair hv)

theorem sim_dom (e n : ℕ) : (run e n).Dom ↔ ∃ t, (sim e n t).isSome = true := by
  simp only [Part.dom_iff_mem,run,evaln_complete,sim,Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

theorem compile {F : ℕ → ℕ →. ℕ} (h : Partrec₂ F) :
    ∃ f : ℕ → ℕ, Computable f ∧ ∀ x n, run (f x) n = F x n := by
  have a : Partrec (fun t => F (Nat.unpair t).1 (Nat.unpair t).2) :=
    h.comp (fst.comp unpair) (snd.comp unpair)
  obtain ⟨c,e⟩ := exists_code.mp (Partrec.nat_iff.mp a)
  refine ⟨_,Computable.encode.comp (primrec₂_curry.to_comp.comp (const c) Computable.id),?_⟩
  intro x n
  simp only [run_code,eval_curry,e,Nat.unpair_pair,id]

theorem re_function (hp : REPred p) : ∃ f : X →. ℕ, Partrec f ∧ ∀ x, p x ↔ (f x).Dom := by
  refine ⟨_,Partrec.map hp (const 0).to₂,?_⟩
  simp [Part.dom_iff_mem]

theorem search_dom (P : ℕ → Prop) [DecidablePred P] :
    (Nat.rfind (fun i => Part.some (decide (P i)))).Dom ↔ ∃ n, P n := by
  exact (Nat.rfind_dom (p := fun i => Part.some (decide (P i)))).trans (by simp)

theorem re_ex {R : X × ℕ → Prop} (h : ComputablePred R) :
    REPred fun x => ∃ n, R (x,n) := by
  classical
  have a : Partrec (fun x => Nat.rfind (fun i => Part.some (decide (R (x,i))))) :=
    Partrec.rfind h.decide.partrec
  exact a.dom_re.of_eq fun x => search_dom (fun i => R (x,i))

theorem halt_hard : hard REPred (fun _ => True) halt := by
  intro S h
  obtain ⟨g,hg,b⟩ := re_function h
  obtain ⟨f,hf,e⟩ := compile (F := fun x _ => g x) (hg.comp fst)
  exact ⟨f,hf,fun x => ⟨trivial,by rw [halt,e]; exact b x⟩⟩

theorem total_hard : hard piTwo (fun _ => True) total := by
  classical
  rintro S ⟨R,h,e⟩
  let f (x n : ℕ) := Nat.rfind (fun i => Part.some (decide (R (x,n,i))))
  have pc : Partrec₂ f :=
    Partrec.rfind (h.decide.comp ((fst.comp fst).pair ((snd.comp fst).pair snd))).partrec
  obtain ⟨g,hg,k⟩ := compile pc
  refine ⟨g,hg,fun x => ⟨trivial,?_⟩⟩
  rw [e,total]
  apply forall_congr'
  intro n
  rw [k]
  exact (search_dom (fun i => R (x,n,i))).symm

theorem re_halt : REPred halt :=
  (run_part.comp Computable.id (const 0)).dom_re

theorem no_halt : ¬ ComputablePred halt := by
  intro h
  exact ComputablePred.halting_problem 0 ((pull h Computable.encode).of_eq
    fun c => by rw [halt,run_code])

theorem no_complement : ¬ REPred (fun e => ¬ halt e) :=
  fun h => no_halt (ComputablePred.computable_iff_re_compl_re'.mpr ⟨re_halt,h⟩)

theorem pi_total : piTwo total := by
  refine ⟨fun x => (sim x.1 x.2.1 x.2.2).isSome = true,
    of_bool (Primrec.option_isSome.to_comp.comp (sim_comp fst (fst.comp snd) (snd.comp snd))),?_⟩
  intro e
  exact forall_congr' (sim_dom e)

end Eff

theorem prove_programClasses :
  complete REPred REPred (fun _ => True) halt ∧ ¬ ComputablePred halt ∧
    ¬ REPred (fun e => ¬ halt e) ∧ complete piTwo piTwo (fun _ => True) total := by
  exact ⟨⟨⟨halt,Eff.re_halt,fun _ _ => Iff.rfl⟩,Eff.halt_hard⟩,Eff.no_halt,
    Eff.no_complement,⟨total,Eff.pi_total,fun _ _ => Iff.rfl⟩,Eff.total_hard⟩

end FeedbackProof
end
