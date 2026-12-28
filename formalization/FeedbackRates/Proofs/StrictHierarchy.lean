module

public import FeedbackRates.Proofs.DiagonalGuess

/-!
# A diagonal set at each nonzero finite level

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Guess
open Eff Computable Encodable
variable {X Y : Type} [Primcodable X] [Primcodable Y]
  {n : ℕ} {g : ℕ → Bool} {S : ℕ → Prop}

def largest (k : ℕ) (t : (ℕ × ℕ) × ℕ → Bool) (e s : ℕ) :=
  Nat.findGreatest (fun j => t ((e,j),s) = true) k

def opp (n : ℕ) := decide (n % 2 = 0)

def disagree (k : ℕ) (t : (ℕ × ℕ) × ℕ → Bool) :=
  delayed (fun x => opp (largest k t x.1 x.2))

theorem clargest (k : ℕ) {t : (ℕ × ℕ) × ℕ → Bool} (ht : Computable t) :
    Computable fun x : ℕ × ℕ => largest k t x.1 x.2 := by
  let p (x : ℕ × ℕ) (j : ℕ) := t ((x.1,j),x.2) = true
  let d : DecidableRel p := fun x j => inferInstanceAs (Decidable (t ((x.1,j),x.2) = true))
  have a : ComputablePred fun x : (ℕ × ℕ) × ℕ => p x.1 x.2 :=
    of_bool (ht.comp (((fst.comp fst).pair snd).pair (snd.comp fst)))
  exact greatest (p := p) (const k) a

theorem cdisagree (k : ℕ) {t : (ℕ × ℕ) × ℕ → Bool} (ht : Computable t) :
    Computable (disagree k t) :=
  cdelayed (Eff.eq (natMod (clargest k ht) (const 2)) (const 0)).decide

theorem earlier (k : ℕ) {t : (ℕ × ℕ) × ℕ → Bool} (h : tracks t observed) (e : ℕ) :
    Monotone (largest k t e) := fun _ _ l => Nat.findGreatest_mono
      (fun j => h.2.1 (e,j) _ _ l) le_rfl

theorem disagree_step (k : ℕ) (t : (ℕ × ℕ) × ℕ → Bool) (e n : ℕ) :
    disagree k t (e,n+1) = opp (largest k t e n) := rfl

theorem diagonal (k : ℕ) : ∃ S, nCE (k+1) S ∧ ¬nCE k S := by
  obtain ⟨t,h⟩ := Eff.stages re_observed
  let V (e : ℕ) := ∀ᶠ s in atTop, disagree k t (e,s) = true
  have b (e s) : largest k t e s ≤ k := Nat.findGreatest_le _
  refine ⟨V,⟨disagree k t,cdisagree k h.1,fun e _ => ⟨rfl,?_,?_⟩⟩,?_⟩
  · rintro (_|s)
    · simp
    exact (budget (g := fun n => disagree k t (e,n)) (earlier k h e)
      opp (disagree_step k t e) s).trans (Nat.succ_le_succ (b e s))
  · obtain ⟨s,p⟩ := stable_count (earlier k h e) (b e)
    have eq (n) (hn : s+1 ≤ n) : disagree k t (e,n) = opp (largest k t e s) := by
      cases n with
      | zero => omega
      | succ n => rw [disagree_step,p n (by omega)]
    refine ⟨s+1,fun n hn => ⟨fun u => ?_,fun v => ?_⟩⟩
    · exact (eventually_ge_atTop (s+1)).mono fun i hi =>
        (eq i hi).trans ((eq n hn).symm.trans u)
    obtain ⟨i,hi,vi⟩ := ((eventually_ge_atTop (s+1)).and v).exists
    exact (eq n hn).trans ((eq i hi).symm.trans vi)
  rintro ⟨a,ca,ha⟩
  obtain ⟨e,ee⟩ := indexed ca
  obtain ⟨z,u,s,ps⟩ := ha e trivial
  let g i := a (e,i)
  obtain ⟨m,pm⟩ := stable_count (mono g) u
  let r := changes g m
  obtain ⟨l,hl⟩ := (h.2.2 (e,r)).mp ((observes ee r).mpr ⟨m,le_rfl⟩)
  have eq (j : ℕ) (hj : l ≤ j) : largest k t e j = r := by
    have c : r ≤ k := u m
    have v : t ((e,r),j) = true := h.2.1 (e,r) l j hj hl
    apply le_antisymm _ (Nat.le_findGreatest c v)
    have hv := Nat.findGreatest_spec (P := fun i => t ((e,i),j) = true) c v
    obtain ⟨i,hi⟩ := (observes ee (largest k t e j)).mp ((h.2.2 _).mpr ⟨j,hv⟩)
    unfold r
    rw [← pm (max i m) (le_max_right _ _)]
    exact hi.trans (mono g (le_max_left _ _))
  have diag : V e ↔ r%2 = 0 := by
    unfold V
    have p : ∀ᶠ n in atTop, disagree k t (e,n) = true ↔ r%2 = 0 := by
      filter_upwards [eventually_ge_atTop (l+1)] with n hn
      cases n with
      | zero => omega
      | succ n => rw [disagree_step,eq n (by omega),opp,decide_eq_true_iff]
    exact ⟨fun v => by obtain ⟨_,h',i⟩ := (p.and v).exists; exact h'.mp i,
      fun i => p.mono fun _ h' => h'.mpr i⟩
  have c : V e ↔ r%2 = 1 := by
    rw [← ps (max s m) (le_max_left _ _)]
    change g (max s m) = true ↔ _
    rw [parity (g := g) z,pm _ (le_max_right _ _)]
  have u' := diag.symm.trans c
  omega

end Guess

theorem prove_changeHierarchy :
  (∀ n : ℕ, 1 ≤ n → ∃ S, nCE n S ∧ ¬ nCE (n-1) S) ∧
  ∀ S : ℕ → Prop, nCE 2 S ↔ ∃ U V, REPred U ∧ REPred V ∧ (∀ x, S x ↔ U x ∧ ¬ V x) := by
  refine ⟨fun n hn => ?_,fun _ => Guess.two⟩
  obtain _|n := n
  · omega
  exact Guess.diagonal n

end FeedbackProof
end
