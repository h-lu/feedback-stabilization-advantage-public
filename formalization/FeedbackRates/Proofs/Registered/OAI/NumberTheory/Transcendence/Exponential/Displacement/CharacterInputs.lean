module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Exponential/Displacement/CharacterInputs.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Exponential.Displacement.Character
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.Group.Equations
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.Motion.Power
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.Group.Descent
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Groups.Group.Image
import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Arith.Scale.Light

/-! Algebraic groups and scale facts used for the character reduction. -/

namespace OAI.NumberTheory.Transcendence.Exponential.Displacement

open Groups

private theorem inputs (ι : Type) [Fintype ι] [DecidableEq ι] : CharacterGroupInputs ι where
  equations _ _ _ := mem_zClosureOver_iff_GLRelations.mpr
  powers G hg hc hd n hn := by
    have reg : Regular (fun x : Matrix.GeneralLinearGroup ι ℂ => x ^ n) := by fun_prop
    apply (hc.subset_zClosure_image_pow hn.ne').trans
    rw [← reg.zClosure_image_zClosure (s := {x | x ∈ G ∧ IsRationalPoint qbar x})]
    exact zClosure_mono (Set.image_mono (hg.zClosure_isRationalPoint hd).ge)
  closure_subgroup H := ⟨_,coe_zSubgroupClosure H⟩
  fst_closed _ h := h.map regular_monoidHom_fst
  descend H G f g hh hG hf hg hs hk := by
    have := hh.affine_subgroup
    have := hG.affine_subgroup
    obtain ⟨k,hreg,rfl⟩ := hf.exists_factor hs hg hk
    exact ⟨k,hreg,fun _ => rfl⟩

public theorem CharacterInputs.assemblyStep : CharacterInputs where
  groups := inputs
  uncountable σ := show ¬ Countable σ.S from not_countable

end OAI.NumberTheory.Transcendence.Exponential.Displacement
