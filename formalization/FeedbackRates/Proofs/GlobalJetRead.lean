module

public import FeedbackRates.Proofs.GlobalJetBudget

/-!
# Validity of each finite choice for the conjugated samples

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

def allowed (w : ι → Cell) (v : ι → ρ → ℕ) (l : ι → Fin b) (t : Label ρ b)
    (W : Matrix κ ι ℂ) (o : κ → ℕ) (J : ℕ) (a : Choice ι) :=
  0 < a.order ∧ lifts v l t a.lift a.height ∧ limits w a.lift W o J a.bound

theorem usable (e : (z:ℂ) = primitive b) (m : marked b f r) (y : reads z r g t)
    (x : Kummer.Estimate.cost f C) (pos : ∀ i, 0 < f i) (q : Q.quad f = 0)
    (perm : permits Q E) (size : ∀ i j, Kummer.Sheets.powers E (w i) j ≤ d*b)
    (h : ∀ j, o j ≤ J)
    (u : allowed w (Kummer.Sheets.powers E ∘ w) l t (conjugate V 1) o J a) :
    (a.plan b K (d*C) (pairing b f ∘ Kummer.Sheets.powers E ∘ w)).valid (d*C:ℕ)
      (included g ∘ nodes z r (Kummer.Sheets.powers E ∘ w) l) (conjugate V g) o K := by
  obtain ⟨a0,j,v⟩ := u
  have c (i) : |pairing b f (Kummer.Sheets.powers E (w i))| ≤ (↑(d*C):ℝ) := by
    rw [Nat.cast_mul]
    exact Kummer.Estimate.pair_bound (NeZero.pos b) x (size i)
  refine ⟨a0,Nat.cast_nonneg _,?_,?_,?_,rank_budget (rank_bound perm pos q h v g)⟩
  · funext i
    rw [Function.comp_apply,read_node e m y,powers,Choice.plan]
    exact branch_exp _ (j i).2
  · intro i
    rw [Choice.plan,branch_re]
    exact (le_abs_self _).trans (c i)
  intro i
  exact branch_size (c i) (j i).1

variable {F : Label ρ b → Choice ι}

def limit (F : Label ρ b → Choice ι) (K U s : ℕ) :=
  (∑ a, (F a).reward K U) ≤
    Fintype.card (Label ρ b) * Fintype.card ι * K * (2*U + (9+s)*K)

omit [NeZero b] in
theorem from_plans (e : Equiv.Perm (Label ρ b))
    (x : ι → ℝ) (j : J ≤ 2^s*K)
    (u : (∑ i, ((F (e i)).plan b K U x).value U) ≤
      Fintype.card (Label ρ b) * (Fintype.card ι:ℝ) * K * Casoratian.slope K J U s) :
    limit F K U s := by
  have r := u.trans (mul_le_mul_of_nonneg_left (Casoratian.slope_bound j U) (by positivity))
  unfold limit
  rw [← Equiv.sum_comp e (fun a => (F a).reward K U)]
  rw [← Nat.cast_le (α:=ℝ),Nat.cast_sum]
  refine (Finset.sum_le_sum fun i _ => benefit (b:=b) (F (e i)) K U x).trans (r.trans_eq ?_)
  push_cast
  rfl

end LogMatrix.GlobalJet
end FeedbackProof
end
