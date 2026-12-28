module
/-
OpenAI, Apache-2.0. Lean 4.35 port by Evan Sinclair Smith and predecessors.
Source: ad-he-nx/sharp-shifts-lean@aaeb5249852f182a131920b19d3b046982870a63
OAI/NumberTheory/Transcendence/Tensor/Diagonal/Final.lean
Modified for feedback stabilization, Lean 4.36.0 (2026-12-28).
Local module paths and compatibility edits. See Registered/License.lean for credits and terms.
-/

public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
public import FeedbackRates.Proofs.Registered.OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSpec
import Mathlib.Tactic.NormNum

/-!
# Modular tensor diagonal: final step

The contradiction needs no optimization of parameters: both phases work
pointwise at every sufficiently large scale and preserve dependence on the
entire input (compression itself may be nonconstructive). Thus after doing
both phases we can set the input by diagonalization.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

def PhaseA : Prop :=
  ∃ T : ℕ, ∀ s : Scale, T ≤ s.T →
    ∀ F : Host s, F.Fast →
      ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, Near (1/4) (F.val x) (A.val x)

def CompressionImpliesPhaseA : Prop := HasCompression → PhaseA

def CompressionImpliesPhaseB : Prop := HasCompression → PhaseB

theorem diagonal_impossible (diag : HostDiagonal) (a : PhaseA) (b : PhaseB) : False := by
  obtain ⟨ta,a⟩ := a
  obtain ⟨tb,b⟩ := b
  obtain ⟨s,hs⟩ := Scale.exists_large (max ta tb)
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  obtain ⟨F,hF,hdiag⟩ := diag s
  obtain ⟨A,As,Af,f⟩ := a s ha F hF
  obtain ⟨B,Bs,Bf,g⟩ := b s hb A As Af
  obtain ⟨x,hx⟩ := hdiag B Bs Bf
  have := ((f x).trans (g x)).diag hx
  norm_num at this

theorem NoCrossing.assemblyStep
    (diag : HostDiagonal) (patch : CrossingImpliesPatch)
    (compress : PatchImpliesCompression)
    (a : CompressionImpliesPhaseA)
    (b : CompressionImpliesPhaseB) :
    NoCrossing := by
  constructor
  intro crossing
  have h := compress (patch crossing)
  exact diagonal_impossible diag (a h) (b h)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
