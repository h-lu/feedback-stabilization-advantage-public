module

public import FeedbackRates.Proofs.ChangeCount

/-!
# Two changes are exactly differences of two enumerable sets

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

theorem change_mono (h : ∀ i j, i ≤ j → g i = true → g j = true) (t : ℕ) :
    changes g t ≤ if g t then 1 else 0 := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [succ]
    have a := h n (n+1) (Nat.le_succ _)
    cases e : g n <;> cases f : g (n+1) <;> simp [e,f] at a ih ⊢ <;> omega

theorem combined {a b : ℕ → Bool} (f : Bool → Bool → Bool) (s : ℕ) :
    changes (fun i => f (a i) (b i)) s ≤ changes a s + changes b s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [succ,succ a,succ b]
    by_cases u : a s = a (s+1) <;> by_cases v : b s = b (s+1) <;>
      simp only [u,v,ne_eq,not_true_eq_false,ite_false,not_false_eq_true,ite_true] <;>
      (first | omega | split_ifs <;> omega)

def delayed (h : X × ℕ → Bool) (t : X × ℕ) :=
  if t.2 = 0 then false else h (t.1,t.2-1)

@[fun_prop] theorem cdelayed {h : X × ℕ → Bool} (ch : Computable h) :
    Computable (delayed h) :=
  Eff.choose (Eff.eq snd (const 0)) (const false) (ch.comp (fst.pair (natSub snd (const 1))))

theorem delayed_mono {p : X → Prop} {h : X × ℕ → Bool} (a : tracks h p) (x : X) :
    ∀ i j, i ≤ j → delayed h (x,i) = true → delayed h (x,j) = true := by
  intro i j l
  by_cases e : i = 0
  · simp [delayed,e]
  have f : j ≠ 0 := by omega
  simp only [delayed,e,f,ite_false]
  exact a.2.1 x _ _ (Nat.sub_le_sub_right l _)

theorem delayed_correct {p : X → Prop} {h : X × ℕ → Bool} (a : tracks h p) (x : X) :
    ∀ᶠ n in atTop, delayed h (x,n) = true ↔ p x := by
  by_cases e : p x
  · obtain ⟨s,b⟩ := (a.2.2 _).mp e
    exact (eventually_ge_atTop (s+1)).mono fun _ l =>
      iff_of_true (delayed_mono a x _ _ l (by simpa [delayed])) e
  refine Eventually.of_forall fun n => iff_of_false (fun u => ?_) e
  cases n
  · simp [delayed] at u
  exact e ((a.2.2 _).mpr ⟨_,by simpa [delayed] using u⟩)

theorem difference {U V : X → Prop} (u : REPred U) (v : REPred V) :
    guesses 2 (fun _ => True) (fun x => U x ∧ ¬ V x) := by
  obtain ⟨g,b⟩ := Eff.stages u
  obtain ⟨h,c⟩ := Eff.stages v
  refine ⟨fun t => delayed g t && !delayed h t,
    Primrec.and.to_comp.comp (cdelayed b.1) (Primrec.not.to_comp.comp (cdelayed c.1)),
    fun x _ => ⟨by simp [delayed],?_,?_⟩⟩
  · intro s
    apply (combined (a := fun i => delayed g (x,i)) (b := fun i => delayed h (x,i))
      (fun a b => a && !b) s).trans
    have y := change_mono (g := fun i => delayed g (x,i)) (delayed_mono b x) s
    have z := change_mono (g := fun i => delayed h (x,i)) (delayed_mono c x) s
    split_ifs at y z <;> omega
  apply eventually_atTop.mp
  filter_upwards [delayed_correct b x,delayed_correct c x] with n i j
  rw [← i,← j]
  simp

theorem two : nCE 2 S ↔ ∃ U V, REPred U ∧ REPred V ∧ (∀ x, S x ↔ U x ∧ ¬ V x) := by
  constructor
  · rintro ⟨g,c,h⟩
    refine ⟨_,_,re_changes c 1,re_changes c 2,fun x => ?_⟩
    obtain ⟨z,b,s,k⟩ := h x trivial
    let a i := g (x,i)
    obtain ⟨t,e⟩ := stable_count (mono a) b
    have st (n : ℕ) : (∃ i, n ≤ changes a i) ↔ n ≤ changes a t := by
      refine ⟨fun ⟨i,u⟩ => ?_,fun j => ⟨_,j⟩⟩
      rw [← e (max i t) (le_max_right _ _)]
      exact u.trans (mono a (le_max_left _ _))
    have j := k (max s t) (le_max_left _ _)
    have p := parity (g := a) z (max s t)
    rw [e _ (le_max_right _ _)] at p
    change S x ↔ (∃ i, 1 ≤ changes a i) ∧ ¬ (∃ i, 2 ≤ changes a i)
    rw [st,st,← j,p]
    have b' : changes a t ≤ 2 := b _
    omega
  rintro ⟨U,V,u,v,e⟩
  rw [show S = (fun x => U x ∧ ¬ V x) from funext fun x => propext (e x)]
  exact difference u v

end Guess
end FeedbackProof
end
