module

public import FeedbackRates.Proofs.PenaltyCertificate

/-!
# Uniform search for penalty witnesses and contracting covers

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable Plane
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

open LinearTest
variable {M : X → ℕ → Mat 2} {C : X → ℕ → ℝ} {q : X → ℝ} {n k' : X → ℕ}

variable {δ : X → ℚ} {N J : X → ℕ}

theorem semi_enough (cn : Computable n) (b : CostsOK D C)
    (a : Computable δ) (ck : Computable k') (cN : Computable N) :
    Semi D fun x => enough (n x) (C x) (δ x) (k' x) (N x) := by
  apply (semi_of_comp (natLt (const 0) cN)).and
  apply semi_all_lt cn
  have h : Both D (fun x => 4*(k' x:ℝ)) := by
    simpa using (rational_both (D := D) (const (4:ℚ))).mul (Both.nat ck)
  have g := (Both.nat (D := D) cN).mul (Both.one.sub (rational_both a))
  exact Eff.compare (((h.comp fst (fun _ s => s.1)).mul
    (Both.abs (Both.restrict b (fun _ s => s.1)))).2) (g.1.comp fst (fun _ s => s.1))

theorem semi_cheap (h : LettersOK D M) (b : CostsOK D C) (a : Both D q)
    (cN : Computable N) (p : ∀ x, D x → 0 < N x) :
    Semi (fun x : X × Letters => D x.1) fun x => cheap (M x.1) (C x.1) (q x.1) (N x.1) x.2 := by
  have u := (a.comp (R := fun t : X × Letters => D t.1) fst (fun _ => id)).mul (Both.nat (len snd))
  have v := (u.sub b.total).div (Both.nat (cN.comp fst))
    (fun _ k => by exact_mod_cast p _ k)
  exact Eff.compare h.products.upper v.exponential.1

def witness (m : ℕ) (M : ℕ → Mat 2) (C : ℕ → ℝ) (q : ℝ) :=
  ∃ δ k d, good m M δ k ∧ enough m C δ k d ∧
    ∃ j, ∃ w ∈ catalog m j, cheap M C q d w

theorem witness_iff {M : ℕ → Mat 2} {C : ℕ → ℝ} (hm : 0 < m)
    (g : unimod (letters m M)) (l : F (letters m M) < 1) (t : ℝ) :
    witness m M C t ↔ H (letters m M) (prices m C) < (t:EReal) := by
  constructor
  · rintro ⟨δ,k,d,u,b,e⟩
    exact (penalty_value hm g u b t).mpr e
  intro a
  obtain ⟨δ,k,u⟩ := (contracts_good hm M).mp l
  obtain ⟨d,b⟩ := enough_exists hm u C
  exact ⟨δ,k,d,u,b,(penalty_value hm g u b t).mp a⟩

theorem semi_last (cn : Computable n) (h : LettersOK D M) (b : CostsOK D C) (a : Both D q)
    (cδ : Computable δ) (ck : Computable k') (cN : Computable N) :
    Semi D fun x => good (n x) (M x) (δ x) (k' x) ∧ enough (n x) (C x) (δ x) (k' x) (N x) ∧
      ∃ j, ∃ w ∈ catalog (n x) j, cheap (M x) (C x) (q x) (N x) w := by
  apply (semi_good cn h cδ ck).and
  apply (semi_enough cn b cδ ck cN).guarded
  apply semi_exists
  apply semi_ex_mem (by fun_prop)
  exact (semi_cheap (h.comp Computable.id (fun _ hx => hx.1))
    (b.comp Computable.id (fun _ hx => hx.1)) (a.restrict (fun _ hx => hx.1)) cN (D := fun x => D x ∧ enough (n x) (C x) (δ x) (k' x) (N x))
    (fun _ hx => hx.2.1)).comp (f := fun x : (X × ℕ) × Letters => (x.1.1,x.2))
    (by fun_prop) (fun _ hx => hx.1)

theorem semi_H (cn : Computable n) (h : LettersOK D M) (b : CostsOK D C) (a : Both D q)
    (pn : ∀ x, D x → 0 < n x) (g : ∀ x, D x → unimod (letters (n x) (M x)))
    (l : ∀ x, D x → F (letters (n x) (M x)) < 1) :
    Semi D fun x => H (letters (n x) (M x)) (prices (n x) (C x)) < (q x:EReal) := by
  refine Semi.iff (p := fun x => witness (n x) (M x) (C x) (q x)) ?_
    (fun _ hx => witness_iff (pn _ hx) (g _ hx) (l _ hx) _)
  unfold witness
  apply semi_Q
  apply semi_exists
  apply semi_exists
  have f : Computable (fun x : ((X × ℚ) × ℕ) × ℕ => x.1.1.1) := by fun_prop
  exact semi_last (cn.comp f) (h.comp f (fun _ => id)) (b.comp f (fun _ => id))
    (a.comp f (fun _ => id)) (snd.comp (fst.comp fst)) (snd.comp fst) snd

theorem find_good (cn : Computable n) (h : LettersOK D M)
    (pn : ∀ x, D x → 0 < n x) (l : ∀ x, D x → F (letters (n x) (M x)) < 1) :
    ∃ f : X →. ℕ × ℕ, Partrec f ∧ ∀ x, D x → ∃ r ∈ f x,
      good (n x) (M x) (rat r.1) r.2 := by
  have test : Semi (fun x : X × ℕ => D x.1) (fun x =>
      good (n x.1) (M x.1) (rat x.2.unpair.1) x.2.unpair.2) :=
    semi_good (by fun_prop) (h.comp (f := Prod.fst) (by fun_prop) (fun _ => id))
      (by fun_prop) (by fun_prop)
  obtain ⟨s,c,e⟩ := test
  obtain ⟨f,k,u,b⟩ := search c
  refine ⟨_,k.map (unpair.comp snd).to₂,fun x hx => ?_⟩
  obtain ⟨δ,j,a⟩ := (contracts_good (pn _ hx) _).mp (l x hx)
  have d := (u x).mpr ⟨Nat.pair (pack δ) j,(e (x,Nat.pair (pack δ) j) hx).mpr (by simpa [pack_spec])⟩
  obtain ⟨i,v⟩ := Part.dom_iff_mem.mp d
  exact ⟨i.unpair,(Part.mem_map_iff _).mpr ⟨_,v,rfl⟩,(e (x,i) hx).mp (b x i v)⟩

end Cut
end FeedbackProof
end
