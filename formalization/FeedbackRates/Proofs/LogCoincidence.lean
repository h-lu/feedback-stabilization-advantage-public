module

public import FeedbackRates.Proofs.FourExponentialBridge
public import FeedbackRates.Proofs.PowerRelation

/-!
# An exact finite test for the equality of two logarithm ratios

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

def sync (a b c d : ℚ) :=
  ∃ p < cap a, ∃ q < cap b, 0 < p ∧ 0 < q ∧ a^q = b^p ∧ c^q = d^p

@[fun_prop] theorem csync {a b c d : X → ℚ} (ha : Computable a) (hb : Computable b)
    (hc : Computable c) (hd : Computable d) :
    ComputablePred fun x => sync (a x) (b x) (c x) (d x) := by
  apply ex_lt (ccap.comp ha)
  apply ex_lt ((ccap.comp hb).comp fst)
  fun_prop

theorem sync_iff {a b c d : ℚ} (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hd : 1 < d) :
    sync a b c d ↔ log a/log b = log c/log d ∧ ¬ Irrational (log a/log b) := by
  constructor
  · rintro ⟨p,_,q,_,_,hq,m,n⟩
    have e := (log_power ha hb).mpr m
    exact ⟨mul_left_cancel₀ (Nat.cast_ne_zero.mpr hq.ne')
      (e.trans ((log_power hc hd).mpr n).symm),Mech.negative_irr hq e⟩
  rintro ⟨e,l⟩
  obtain ⟨p,i,q,j,t,n,w⟩ := (related_iff ha hb).mpr l
  exact ⟨p,i,q,j,t,n,w,(log_power hc hd).mp (by rw [← e]; exact (log_power ha hb).mpr w)⟩

def coincident (q : Query) := log (rat q.2.2.1) / log (rat q.1) =
    log (rat q.2.2.2) / log (rat q.2.1)

def test (q : Query) :=
  sync (rat q.2.2.1) (rat q.1) (rat q.2.2.2) (rat q.2.1) ∨
  sync (rat q.1) (rat q.2.1) (rat q.2.2.1) (rat q.2.2.2)

theorem ctest : ComputablePred test := by
  unfold test
  apply Eff.or <;> fun_prop

theorem alternate {x y u v : ℚ} (hx : 1 < x) (hy : 1 < y) (hv : 1 < v) :
    log x / log y = log u / log v ↔ log u / log x = log v / log y := by
  have a := (Real.log_pos (show (1:ℝ) < x by exact_mod_cast hx)).ne'
  have b := (Real.log_pos (show (1:ℝ) < y by exact_mod_cast hy)).ne'
  have c := (Real.log_pos (show (1:ℝ) < v by exact_mod_cast hv)).ne'
  rw [div_eq_div_iff b c,div_eq_div_iff a b,mul_comm (log x),eq_comm]

theorem test_iff (rigid : Rigidity) (q : Query) (h : queryData q) :
    test q ↔ coincident q := by
  obtain ⟨x,y,u,v⟩ := h
  rw [test,coincident,sync_iff u x v y,sync_iff x y u v,alternate x y v]
  constructor
  · exact fun l => l.elim And.left And.left
  intro e
  by_cases g : Irrational (log (rat q.2.2.1) / log (rat q.1))
  · obtain ⟨t,f⟩ := rigid _ _ _ _ x y u v e g
    exact Or.inr ⟨e,fun n => n ⟨t,f.symm⟩⟩
  exact Or.inl ⟨e,g⟩

theorem equal_decision (rigid : Rigidity) : decides queryData coincident :=
  (decides.of_comp ctest).iff (test_iff rigid)

theorem ratio_cut {a b : X → ℚ} {D : X → Prop} (c : Computable a) (d : Computable b)
    (h : ∀ x, D x → 1 < a x) (k : ∀ x, D x → 1 < b x) :
    Both D fun x => log (a x) / log (b x) := by
  have p (x) (hx : D x) : (1:ℝ) < b x := by exact_mod_cast k x hx
  exact ((rational_both c).logarithm (fun x hx => by exact_mod_cast (one_pos.trans (h x hx)))).div
    ((rational_both d).logarithm (fun x hx => one_pos.trans (p x hx)))
    (fun x hx => Real.log_pos (p x hx))

theorem query_cuts : Semi queryData lessLog ∧
    Semi queryData (fun q => ¬ lessLog q ∧ ¬ coincident q) := by
  have l : Both queryData (fun q => log (rat q.2.2.1) / log (rat q.1)) :=
    ratio_cut (by fun_prop) (by fun_prop) (fun _ h => h.2.2.1) (fun _ h => h.1)
  have r : Both queryData (fun q => log (rat q.2.2.2) / log (rat q.2.1)) :=
    ratio_cut (by fun_prop) (by fun_prop) (fun _ h => h.2.2.2) (fun _ h => h.2.1)
  exact ⟨Eff.compare l.2 r.1,(Eff.compare r.2 l.1).iff fun _ _ => by
    unfold lessLog coincident; rw [not_lt,lt_iff_le_and_ne,ne_comm]⟩

theorem compare_decision (rigid : Rigidity) : decides queryData lessLog := by
  refine semi_both query_cuts.1 ((query_cuts.2.or (equal_decision rigid).sides.1).iff ?_)
  intro q _
  constructor
  · exact fun h => h.elim And.left (fun e => Eq.not_lt e)
  intro h
  by_cases e : coincident q
  · exact Or.inr e
  exact Or.inl ⟨h,e⟩

end LogTest
end FeedbackProof
end
