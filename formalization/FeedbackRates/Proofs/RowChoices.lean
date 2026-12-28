module

public import FeedbackRates.Proofs.Elimination

/-!
# Finite disjunctions of rows and exact solvability of a list of clauses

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

abbrev Formula := List System

def holds (d : ℕ) (C : Formula) (x : ℕ → ℝ) :=
  ∀ c ∈ C, ∃ r ∈ c, 0 ≤ val d r x

def solvable (d : ℕ) (C : Formula) := ∃ x, holds d C x

def selections (C : Formula) : List System :=
  C.foldr (fun c M => c.flatMap fun r => M.map (r :: ·)) [[]]

theorem holds_iff (d : ℕ) (C : Formula) (x : ℕ → ℝ) :
    holds d C x ↔ ∃ R ∈ selections C, ∀ r ∈ R, 0 ≤ val d r x := by
  induction C with
  | nil => simp [holds,selections]
  | cons c C ih =>
    rw [show holds d (c::C) x ↔ (∃ r ∈ c, 0 ≤ val d r x) ∧ holds d C x by simp [holds],ih]
    have eq : selections (c::C) = c.flatMap fun r => (selections C).map (r :: ·) := rfl
    rw [eq]
    constructor
    · rintro ⟨⟨r,hr,b⟩,R,hR,u⟩
      exact ⟨r::R,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨R,hR,rfl⟩⟩,by simpa [b] using u⟩
    rintro ⟨T,h,v⟩
    obtain ⟨r,hr,t⟩ := List.mem_flatMap.mp h
    obtain ⟨R,hR,rfl⟩ := List.mem_map.mp t
    exact ⟨⟨r,hr,v _ List.mem_cons_self⟩,R,hR,fun s hs => v _ (List.mem_cons_of_mem _ hs)⟩

theorem solvable_iff (d : ℕ) (C : Formula) :
    solvable d C ↔ ∃ R ∈ selections C, feasible d R := by
  simp only [solvable,holds_iff,feasible]
  exact ⟨fun ⟨x,R,h,b⟩ => ⟨R,h,x,b⟩,fun ⟨R,h,x,b⟩ => ⟨x,R,h,b⟩⟩

@[fun_prop] theorem cselections : Computable selections := by
  unfold selections
  apply Eff.foldr Computable.id (const [[]])
  apply Eff.flatMap (fst.comp snd)
  apply Eff.map ((snd.comp snd).comp fst)
  exact Eff.cons (snd.comp fst) snd

@[fun_prop] theorem csolvable {n : X → ℕ} {C : X → Formula}
    (hn : Computable n) (h : Computable C) : ComputablePred fun x => solvable (n x) (C x) := by
  simp only [solvable_iff]
  apply ex_mem (cselections.comp h)
  exact cfeasible (hn.comp fst) snd

theorem holds_join (d : ℕ) (C D : Formula) (x : ℕ → ℝ) :
    holds d (C ++ D) x ↔ holds d C x ∧ holds d D x := by simp only [holds,List.forall_mem_append]

theorem holds_map {α : Type} (d : ℕ) (s : List α) (f : α → System) (x : ℕ → ℝ) :
    holds d (s.map f) x ↔ ∀ i ∈ s, ∃ r ∈ f i, 0 ≤ val d r x := by simp [holds]

end LinearTest
end FeedbackProof
end
