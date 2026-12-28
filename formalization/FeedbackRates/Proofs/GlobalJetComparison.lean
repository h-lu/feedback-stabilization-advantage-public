module

public import FeedbackRates.Proofs.GlobalJetRead

/-!
# Summing the gains over the entire finite set of conjugates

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
open Patch (Cell)
variable {ρ : Type} [Fintype ρ] [DecidableEq ρ] [NeZero b] {f : ρ → ℝ}
  {r : ρ → Kummer.A} {z : Kummer.A} {g : G}
  {w : ι → Cell} {v : ι → ρ → ℕ} {l : ι → Fin b} {Q : Shape ρ}
  {V : Matrix κ ι Kummer.A} {o : κ → ℕ} {s U C : ℕ}
variable [Fintype κ]

variable {E : Fin 4 → ρ → ℕ} {a : Choice ι} {t : Label ρ b}

variable {F : Label ρ b → Choice ι}

theorem compare (j : 0 < J) (k : 0 < K) (js : J ≤ 2^s*K)
    (x : Kummer.Estimate.cost f C) (pos : ∀ i, 0 < f i) (q : Q.quad f = 0)
    (perm : permits Q E) (li : LinearIndependent ℚ f)
    (m : marked b f r)
    {τ : (ρ → Fin b) → G} (batch : Kummer.Transfer.Batch b r τ)
    (size : ∀ i j, Kummer.Sheets.powers E (w i) j ≤ d*b)
    (inj : Function.Injective (fun i => (Kummer.Sheets.powers E (w i),l i)))
    (v : ∀ a i, IsIntegral ℤ (V a i)) (h : ∀ a, o a ≤ J) (w0 : ample (conjugate V 1) o K)
    (u : ∀ t, allowed w (Kummer.Sheets.powers E ∘ w) l t (conjugate V 1) o J (F t)) :
    limit F K (d*C) s := by
  obtain ⟨z,e,_⟩ := Kummer.primitive_lift (NeZero.pos b)
  have p := Kummer.Facing.primitive_at (NeZero.pos b) e
  obtain ⟨φ,rφ⟩ := orbit p batch
  let v' := Kummer.Sheets.powers E ∘ w
  obtain ⟨D,y,lD,tD⟩ := common (v:=v') m p x size l
  obtain ⟨i,n⟩ := distinct (v:=v') m p li inj
  rw [← Nat.cast_mul] at lD
  obtain ⟨g,zg⟩ := asymptotic j k y lD (Nat.cast_nonneg _) h tD v i n w0 φ
  obtain ⟨e',he⟩ := rφ g
  apply from_plans e' (pairing b f ∘ v') js
  apply zg _ _ _ (Nat.cast_nonneg _)
  intro i
  exact usable e m (he i) x pos q perm size h (u _)

end LogMatrix.GlobalJet
end FeedbackProof
end
