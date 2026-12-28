module

public import FeedbackRates.Proofs.GridThreshold
public import FeedbackRates.Proofs.StrictHierarchy
public import FeedbackRates.Proofs.RadiusTest

/-!
# Adding change budgets and searching both cuts at every grid threshold

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

open Eff Guess

variable {D D' P Q : Input → Prop} {a b γ : ℚ}

theorem transport (h : guesses n D P) (d : ∀ x, D' x → D x)
    (e : ∀ x, D' x → (P x ↔ Q x)) : guesses n D' Q := by
  obtain ⟨g,c,u⟩ := h
  refine ⟨g,c,fun x a => ?_⟩
  obtain ⟨z,l,s,f⟩ := u _ (d x a)
  exact ⟨z,l,s,fun t b => (f t b).trans (e x a)⟩

theorem disjunction (h : guesses n D P) (g : guesses k D Q) :
    guesses (n+k) D (fun z => P z ∨ Q z) := by
  obtain ⟨f,c,a⟩ := h
  obtain ⟨r,b,d⟩ := g
  refine ⟨fun t => f t || r t,Primrec.or.to_comp.comp c b,fun z e => ?_⟩
  obtain ⟨f₀,f₁,s,w⟩ := a z e
  obtain ⟨r₀,r₁,u,v⟩ := d z e
  exact ⟨by simp [f₀,r₀],fun t => (combined (a := fun i => f (z,i))
    (b := fun i => r (z,i)) Bool.or t).trans (Nat.add_le_add (f₁ t) (r₁ t)),
    max s u,fun t l => by rw [Bool.or_eq_true,w t (le_of_max_le_left l),v t (le_of_max_le_right l)]⟩

def cutGap (q : ℚ) (z : Input) : Prop := F (read z) < q ∧ (q:ℝ) ≤ L (read z)

theorem gap_guesses (q : ℚ) : guesses 2 valid (cutGap q) := by
  have e (b : Bool) : REPred (fun z => valid z ∧ radius b (read z) < q) :=
    LinearTest.re_cut b Computable.id (Computable.const q)
  apply transport (difference (e true) (e false)) (fun _ _ => trivial)
  intro z h
  simp [cutGap,radius,h]

theorem many_guesses (a γ : ℚ) (k : ℕ) :
    guesses (2*k) valid (fun z => ∃ j, 1 ≤ j ∧ j ≤ k ∧ cutGap (a*γ^j) z) := by
  induction k with
  | zero =>
    refine ⟨_,Computable.const false,fun z _ => ⟨rfl,fun s => ?_,0,fun t _ => ?_⟩⟩
    · simp [changes]
    simp
  | succ k ih =>
    rw [Nat.mul_succ]
    apply transport (disjunction ih (gap_guesses (a*γ^(k+1)))) (fun _ h => h)
    intro z _
    constructor
    · rintro (⟨j,p,b,l⟩|e)
      · exact ⟨j,p,by omega,l⟩
      exact ⟨k+1,by omega,le_rfl,e⟩
    rintro ⟨j,p,b,l⟩
    rcases b.eq_or_lt with rfl|u
    · exact Or.inr l
    exact Or.inl ⟨j,p,by omega,l⟩

theorem upper (hm : 2 ≤ m) (pa : 0 < a) (ab : a ≤ b) (g : 1 < γ) (c : levelCount a b γ k) :
    guesses (2*k) (separated m a b γ) strict :=
  transport (many_guesses a γ k) (fun _ h => h.1)
    (fun z h => (prove_thresholds m hm _ _ _ pa ab g k c z h).2.symm)

theorem completeness (hn : 1 ≤ n) (g : guesses n D P) (h : hard (nCE n) D P) :
    changeComplete n D P := by
  refine ⟨g,h,?_⟩
  rintro ⟨f,c,a⟩
  obtain ⟨S,s,b⟩ := prove_changeHierarchy.1 n hn
  obtain ⟨u,e,w⟩ := h S s
  apply b
  refine ⟨fun v => f (u v.1,v.2),c.comp ((e.comp Computable.fst).pair Computable.snd),?_⟩
  intro x _
  rw [(w x).2]
  exact a _ (w x).1

end Stack
end FeedbackProof
end
