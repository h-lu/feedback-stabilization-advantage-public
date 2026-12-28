module

public import FeedbackRates.Proofs.PowerWitness
public import FeedbackRates.Proofs.CoincidenceProblem

/-!
# A nonuniform decision when one logarithmic ratio is fixed

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

open Eff Computable LogTest

theorem witness_semi {ι : Type} [Primcodable ι] {D : ι → Prop} {f g : ι → ℚ}
    (hf : Computable f) (hg : Computable g) (X U Y V : ℚ) :
    Semi D fun x => witness X U Y V (f x) (g x) := by
  unfold witness
  iterate 5 apply semi_exists
  apply semi_of_comp
  unfold relation
  fun_prop

def fixed (α : ℝ) (q : Query) :=
  queryData q ∧ log (rat q.2.2.1) / log (rat q.1) = α

theorem row {Y V : ℚ} (y : 1 < Y) (v : 1 < V) :
    log V / log Y = α ↔ onLine α Y V := by
  rw [div_eq_iff (Real.log_pos (show (1:ℝ) < Y by exact_mod_cast y)).ne']
  exact ⟨fun k => ⟨y,v,k⟩,And.right ∘ And.right⟩

theorem fixed_equal (α : ℝ) : Semi (fixed α) coincident := by
  classical
  by_cases r : Irrational α
  · by_cases t : ∃ q, fixed α q
    · obtain ⟨p,h,g⟩ := t
      have z := (row h.1 h.2.2.1).mp g
      obtain ⟨Y,V,a,b⟩ := generators r z
      refine (witness_semi (D := fixed α) (f := fun q => rat q.2.1)
        (g := fun q => rat q.2.2.2) (by fun_prop) (by fun_prop) (rat p.1) (rat p.2.2.1) Y V).iff ?_
      intro q hq
      rw [coincident,hq.2,eq_comm,row hq.1.2.1 hq.1.2.2.2]
      exact ⟨valid z a hq.1.2.1 hq.1.2.2.2,fun l => complete z a l (b _ _ l)⟩
    exact (semi_of_comp ctest).iff fun q h => (t ⟨q,h⟩).elim
  refine (semi_of_comp ctest).iff ?_
  intro q h
  refine ⟨sound q h.1,fun g => Or.inl ?_⟩
  exact (sync_iff h.1.2.2.1 h.1.1 h.1.2.2.2 h.1.2.1).mpr ⟨g,by rwa [h.2]⟩

theorem fixed_decide (α : ℝ) :
    decides (fixed α) coincident ∧ decides (fixed α) lessLog := by
  have e := fixed_equal α
  have l : Semi (fixed α) lessLog := query_cuts.1.congr (fun _ h => h.1) fun _ _ => Iff.rfl
  have r : Semi (fixed α) (fun q => ¬lessLog q ∧ ¬coincident q) :=
    query_cuts.2.congr (fun _ h => h.1) fun _ _ => Iff.rfl
  refine ⟨semi_both e ((l.or r).iff ?_),semi_both l ((r.or e).iff ?_)⟩
  · exact fun _ _ => ⟨fun k => k.elim LT.lt.ne And.right,
      fun z => or_iff_not_imp_left.mpr (fun d => ⟨d,z⟩)⟩
  exact fun _ _ => ⟨fun h => h.elim And.left Eq.not_lt,
    fun h => or_iff_not_imp_right.mpr (And.intro h)⟩

end LogMatrix
end FeedbackProof
end
