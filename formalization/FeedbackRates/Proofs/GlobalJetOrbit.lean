module

public import FeedbackRates.Proofs.GlobalJetAsymptotic
public import FeedbackRates.Proofs.FacingOrbits

/-!
# Enumerating primitive orientations together with all independent radial shifts

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

open Kummer (G Shape marked primitive)
open Kummer.Estimate (included conjugate pairing)
open Kummer.Sheets (permits transform substitute productAt)
open Patch (linear Cell coordinate cone)
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] [NeZero b] {f : ρ → ℝ}
  {r : ρ → Kummer.A} {z : Kummer.A} {g : G}
  {w : ι → Cell} {v : ι → ρ → ℕ} {l : ι → Fin b} {Q : Shape ρ}

abbrev Turn (b : ℕ) := {a : Fin b // a.val.Coprime b}

abbrev Label (ρ : Type) (b : ℕ) := Turn b × (ρ → Fin b)

def reads (z : Kummer.A) (r : ρ → Kummer.A) (g : G) (a : Label ρ b) :=
  g z = z^a.1.val.val ∧ Kummer.Clock.Sieve.tag r g a.2

omit [Fintype ρ] [DecidableEq ρ] in
theorem request (u : IsPrimitiveRoot z b) (g : G) :
    ∃ a : Turn b, g z = z^a.val.val := by
  have p := u.map_of_injective g.injective
  obtain ⟨i,y,e⟩ := u.eq_pow_of_pow_eq_one p.pow_eq_one
  exact ⟨⟨⟨i,y⟩,(u.pow_iff_coprime (NeZero.pos b) i).mp (by rwa [e])⟩,e.symm⟩

variable {s : (ρ → Fin b) → G}

omit [DecidableEq ρ] in
theorem orbit (u : IsPrimitiveRoot z b) (w : Kummer.Transfer.Batch b r s) :
    ∃ φ : Label ρ b → G, ∀ g : G, ∃ e : Equiv.Perm (Label ρ b),
      ∀ a, reads z r (g * φ a) (e a) := by
  choose t ht using fun i : Turn b =>
    Kummer.Facing.turn (NeZero.pos b) u (u.pow_of_coprime _ i.property)
  refine ⟨fun a => t a.1 * s a.2,fun g => ?_⟩
  choose f hf using fun i => request u (g*t i)
  choose e he using fun i => w.read (g*t i)
  let y : Label ρ b → Label ρ b := fun i => (f i.1,e i.1 i.2)
  have fa : Function.Injective f := by
    intro i j q
    have eq : (g*t i) z = (g*t j) z := by rw [hf,hf,q]
    rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,g.injective.eq_iff,ht,ht] at eq
    exact Subtype.ext <| Fin.ext (u.pow_inj i.val.isLt j.val.isLt eq)
  have ya : Function.Injective y := by
    rintro ⟨i,a⟩ ⟨j,c⟩ h
    obtain ⟨q,k⟩ := Prod.mk.inj h
    dsimp only at q k
    obtain rfl := fa q
    rw [(e _).injective k]
  refine ⟨Equiv.ofBijective y (Finite.injective_iff_bijective.mp ya),fun a => ?_⟩
  change reads z r (g * (t a.1 * s a.2)) (y a)
  rw [← mul_assoc]
  exact ⟨by rw [AlgEquiv.mul_apply,w.closed _ _ u.pow_eq_one,hf],he _ _⟩

end LogMatrix.GlobalJet
end FeedbackProof
end
