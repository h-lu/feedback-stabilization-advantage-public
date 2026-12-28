module

public import FeedbackRates.Proofs.NumberedTiles

/-!
# Exact correspondence after reindexing the two strings

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

namespace Setup
open Mark
variable {Γ Q : Type} [Fintype Γ] [Fintype Q] [Inhabited Γ] [Inhabited Q] (U : Setup Γ Q)

theorem remap (e : ℕ) (w : Word (size Γ Q)) :
    w ∈ U.book.sol e ↔ U.matchWord e [start] (w.map enumTile) := by
  have p := (List.map_injective_iff.mpr (inj_digit (Γ := Γ) (Q := Q)))
  unfold matchWord
  rw [← p.eq_iff]
  change history 2 0 U.book.x (U.book.y e) w ↔ _
  simp [history,book,tape_flat,List.map_flatMap,List.flatMap_map,digit]

theorem transfers (e : ℕ) :
    BijOn (List.map enumTile) (U.book.sol e) {w | U.matchWord e [start] w} := by
  refine ⟨fun w h => (U.remap _ _).mp h,
    (List.map_injective_iff.mpr (Equiv.injective _)).injOn,fun v h => ?_⟩
  have a : (v.map enumTile.symm).map enumTile = v := by simp
  exact ⟨_,(U.remap _ _).mpr (a.symm ▸ h),a⟩

end Setup

theorem exists_kit (P : ℕ → ℕ → Prop) (re : REPred (fun x : ℕ × ℕ => P x.2 x.1)) :
    ∃ (k : ℕ) (K : Kit k), K.represents P := by
  obtain ⟨Γ,Q,ig,iq,fg,fq,M,z,a,b,h⟩ := finite_interpreter P re
  let U : Setup Γ Q := ⟨M,z,a,b⟩
  refine ⟨_,U.book,fun e => ⟨Setup.countMore ∘ List.map (Setup.enumTile (Γ := Γ) (Q := Q)),?_,?_⟩⟩
  · have g : {n | U.terminates n e} = {n | P e n} := Set.ext fun n => h e n
    rw [← g]
    exact (U.bijection e).comp (U.transfers e)
  intro w
  simpa using Setup.count_bound (w.map (Setup.enumTile (Γ := Γ) (Q := Q)))

theorem prefix_kit : ∃ (k : ℕ) (K : Kit k), K.represents accepts :=
  exists_kit accepts re_accepts

theorem event_kit : ∃ (k : ℕ) (K : Kit k), K.represents (fun e _ => halt e) :=
  exists_kit _ (Eff.re_pull Eff.re_halt Computable.snd)

end Hist
end FeedbackProof
end
