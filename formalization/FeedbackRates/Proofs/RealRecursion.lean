module

public import FeedbackRates.Proofs.Semi

/-!
# Uniform recursion for semidecisions and real cuts by the recursion theorem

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
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

open Nat.Partrec (Code)
open Nat.Partrec.Code

theorem fixed_re {r : ℕ × X → Prop} (h : REPred r) :
    ∃ e : ℕ, ∀ x : X, (run e (encode x)).Dom ↔ r (e,x) := by
  obtain ⟨a,h'⟩ := exists_code.mp (Partrec.bind_decode₂_iff.mp h)
  let f (c : Code) (i : ℕ) := eval a (Nat.pair (encode c) i)
  have hf : Partrec₂ f :=
    eval_part.comp (const a) (natPair (Computable.encode.comp fst) snd)
  obtain ⟨c,e⟩ := fixed_point₂ hf
  refine ⟨encode c,fun x => ?_⟩
  rw [run_code,e]
  change (eval a (encode (encode c,x))).Dom ↔ _
  rw [h']
  simp only [encodek₂]
  simp [Part.dom_iff_mem]

def Down (R : ℕ → ℕ → Prop) := ∀ e i j, i ≤ j → R e j → R e i

theorem Semi.induct (n : X → ℕ)
    (step : ∀ R : ℕ → ℕ → Prop, Down R →
      Semi (fun t : ℕ × X => D t.2 ∧ R t.1 (n t.2 + 1)) (fun t => p t.2) →
      Semi (fun t : ℕ × X => D t.2 ∧ R t.1 (n t.2)) (fun t => p t.2)) :
    Semi D p := by
  let Q (t : ℕ × X) := (run t.1 (encode t.2)).Dom
  let R (e i : ℕ) := ∀ x, D x → n x < i → (Q (e,x) ↔ p x)
  have b : REPred Q := (run_part.comp fst (Computable.encode.comp snd)).dom_re
  obtain ⟨s,c,h⟩ := step R
    (fun e _ _ l h x hx lt => h x hx (lt.trans_le l))
    ⟨Q,b,fun t ht => ht.2 t.2 ht.1 (Nat.lt_succ_self _)⟩
  obtain ⟨e,eq⟩ := fixed_re c
  have k (i) : R e i := by
    induction i with
    | zero => exact fun x _ lt => (Nat.not_lt_zero _ lt).elim
    | succ i ih =>
      intro x hx lt
      have u : R e (n x) := fun y hy ly => ih y hy (ly.trans_le (Nat.le_of_lt_succ lt))
      exact (eq x).trans (h _ ⟨hx,u⟩)
  exact ⟨_,re_pull b ((const e).pair Computable.id),fun x hx => k _ x hx (Nat.lt_succ_self _)⟩

def cutValue (v : X → ℝ) (x : X × Bool × ℚ) :=
  (x.2.1 = true ∧ (x.2.2:ℝ) < v x.1) ∨ (x.2.1 = false ∧ v x.1 < (x.2.2:ℝ))

theorem Both.induct (n : X → ℕ)
    (step : ∀ R : ℕ → ℕ → Prop, Down R →
      Both (fun t : ℕ × X => D t.2 ∧ R t.1 (n t.2 + 1)) (fun t => v t.2) →
      Both (fun t : ℕ × X => D t.2 ∧ R t.1 (n t.2)) (fun t => v t.2)) :
    Both D v := by
  suffices b : Semi (fun x : X × Bool × ℚ => D x.1) (cutValue v) by
    exact ⟨(b.comp (R := fun x : X × ℚ => D x.1)
      (fst.pair ((const true).pair snd)) (fun _ => id)).iff fun _ _ => by simp [cutValue],
      (b.comp (R := fun x : X × ℚ => D x.1)
      (fst.pair ((const false).pair snd)) (fun _ => id)).iff fun _ _ => by simp [cutValue]⟩
  apply Semi.induct (fun x => n x.1)
  intro R down a
  let U (t : (ℕ × X) × ℚ) := D t.1.2 ∧ R t.1.1 (n t.1.2+1)
  have h := step R down
    ⟨(a.comp (R := U) ((fst.comp fst).pair ((snd.comp fst).pair ((const true).pair snd)))
      (fun _ => id)).iff fun _ _ => by simp [cutValue],
    (a.comp (R := U) ((fst.comp fst).pair ((snd.comp fst).pair ((const false).pair snd)))
      (fun _ => id)).iff fun _ _ => by simp [cutValue]⟩
  have f : Computable fun t : ℕ × X × Bool × ℚ => (t.1,t.2.1) :=
    fst.pair (fst.comp snd)
  exact ((semi_of_comp (Eff.eq (fst.comp (snd.comp snd)) (const true))).and
    (h.1.atQ f (fun _ => id) (snd.comp (snd.comp snd)))).or
    ((semi_of_comp (Eff.eq (fst.comp (snd.comp snd)) (const false))).and
    (h.2.atQ f (fun _ => id) (snd.comp (snd.comp snd))))

end Eff
end FeedbackProof
end
