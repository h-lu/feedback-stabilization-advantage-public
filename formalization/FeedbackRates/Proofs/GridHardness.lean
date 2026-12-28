module

public import FeedbackRates.Proofs.GridSimulation
public import FeedbackRates.Proofs.ThresholdGuesses

/-!
# Linear dimension independent of the source and completeness for bounded changes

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

open Bundle Guess

variable {D D' : Input → Prop} {a b γ : ℚ} {g : ℕ × ℕ → Bool}

theorem simulations (hm : 2 ≤ m) (p : 1 < γ) (l : γ < m) :
    ∃ C : ℕ, 0 < C ∧ ∀ {a b : ℚ}, 0 < a → ∀ k ≥ 1, levelCount a b γ k →
      ∃ D : ℕ, 0 < D ∧ D ≤ C*k ∧ ∀ d ≥ D, ∃ (A : Family m d) (i : Fin m),
        rational A ∧ Sim (gridSlice A i a b γ k) a γ k := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨h,K,rep⟩ := Hist.event_kit
  obtain ⟨B⟩ := exists_bundle hm h (by exact_mod_cast p : 1 < (γ:ℝ)) (by exact_mod_cast l)
  obtain ⟨U,r⟩ := B.reader hm
  have : Nonempty B.State := ⟨Prefix.start _ _⟩
  let R := Fintype.card B.State
  have pR : 0 < R := Fintype.card_pos
  refine ⟨R*18,by positivity,fun {a b} pa k pk e =>
    ⟨B.dim k,NeZero.pos _,?_,fun d hd => ?_⟩⟩
  · simp only [dim,size,Axis,Fintype.card_fin]
    exact (Nat.mul_le_mul_left R (show (2*k+1)*(3*2) ≤ 18*k by omega)).trans_eq
      (Nat.mul_assoc _ _ _).symm
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨A,u,f⟩ := B.simulate K U rep r pa p e v
  exact ⟨A,0,u,f⟩

theorem Sim.weaken (s : Sim D a γ k) (h : ∀ z, D z → D' z) : Sim D' a γ k := by
  intro E e
  obtain ⟨f,c,w⟩ := s E e
  exact ⟨f,c,fun x i b j => ⟨h _ (w x i b j).1,(w x i b j).2⟩⟩

theorem Sim.approximate (s : Sim D a γ k) (c : Computable g)
    (b : ∀ x n, changes (fun t => g (x,t)) n ≤ 2*k) :
    ∃ f : ℕ → Input, Computable f ∧ ∀ x, D (f x) ∧
      ∃ u, ∀ t ≥ u, respond a γ k (changes (fun n => g (x,n)) t) (f x) := by
  obtain ⟨f,h,e⟩ := s (fun j x => ∃ n, j.val+1 ≤ changes (fun t => g (x,t)) n)
    (fun j => re_changes c _)
  refine ⟨f,h,fun x => ?_⟩
  let a' n := changes (fun t => g (x,t)) n
  have w : Monotone a' := Guess.mono _
  obtain ⟨u,r⟩ := stable_count w (b x)
  have z := e x (a' u) (b x u) (fun j =>
    ⟨fun ⟨t,l⟩ => (l.trans (w (le_max_left t u))).trans_eq (r _ (le_max_right _ _)),
      fun l => ⟨u,l⟩⟩)
  exact ⟨z.1,u,fun t p => by change respond _ _ _ (a' t) _;rw [r t p];exact z.2⟩

theorem Sim.hardness (s : Sim D a γ k) (pa : 0 < a) (p : 1 < γ) :
    hard (nCE (2*k)) D strict := by
  rintro S ⟨g,c,h⟩
  obtain ⟨f,b,w⟩ := s.approximate c (fun x => (h x trivial).2.1)
  refine ⟨f,b,fun x => ⟨(w x).1,?_⟩⟩
  obtain ⟨l,t,u,e⟩ := h x trivial
  obtain ⟨i,j⟩ := (w x).2
  exact ((e _ (le_max_left u i)).symm.trans
    (parity (g := fun n => g (x,n)) l _)).trans
    (strict_response pa p (j _ (le_max_right _ _)) (t _)).symm

end Stack

open Stack

theorem prove_changeBound :
  ∀ m : ℕ, 2 ≤ m → ∀ γ : ℚ, 1 < γ → γ < m →
    ∃ C : ℕ, 0 < C ∧ ∀ a b : ℚ, 0 < a → a ≤ b → ∀ k : ℕ, levelCount a b γ k → 1 ≤ k →
      changeComplete (2*k) (separated m a b γ) strict ∧
      ∃ (d : ℕ) (A : Family m d) (i : Fin m), 0 < d ∧ d ≤ C*k ∧ rational A ∧
        changeComplete (2*k) (gridSlice A i a b γ k) strict ∧
        ∀ g : ℕ × ℕ → Bool, Computable g → (∀ x, g (x,0) = false) →
          (∀ x s, changes (fun n => g (x,n)) s ≤ 2*k) →
          ∃ f : ℕ → Input, Computable f ∧ ∀ x, gridSlice A i a b γ k (f x) ∧
            ∃ s, ∀ t ≥ s, respond a γ k (changes (fun n => g (x,n)) t) (f x) := by
  intro m hm γ p l
  obtain ⟨C,c,w⟩ := simulations hm p l
  refine ⟨C,c,fun a b pa ab k u pk => ?_⟩
  obtain ⟨d,v,t,g⟩ := w pa k pk u
  obtain ⟨A,i,r,s⟩ := g _ le_rfl
  have b₁ := Stack.upper hm pa ab p u
  have b₂ := transport b₁ (D' := gridSlice A i a b γ k) (Q := strict)
    (fun _ h => h.1) (fun _ _ => Iff.rfl)
  have n : 1 ≤ 2*k := by omega
  exact ⟨completeness n b₁ ((s.weaken (fun _ h => h.1)).hardness pa p),
    d,A,i,v,t,r,completeness n b₂ (s.hardness pa p),fun _ h _ => s.approximate h⟩

end FeedbackProof
end
