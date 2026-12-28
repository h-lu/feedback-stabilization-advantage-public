module

public import FeedbackRates.Proofs.RotorLayout

/-!
# Uniform bounds for all the shifted one-variable factors

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.Clock.Rotor
open Matrix Estimate Window Window.Fourier Sieve
open Real (exp log)
open Polynomial LogMatrix
open scoped BigOperators
variable {ι κ : Type} {N n k m L b p d a : ℕ} {B K Y R δ σ ρ ε E : ℝ}
variable {z : A} {r : ι → A} {t : ι → ℝ} {g : G} {c : Fin N}

variable {x : ℝ} {P : ℤ[X]}

structure Ready (b : ℕ) (x E : ℝ) (L : ℕ) (P : ℤ[X]) : Prop where
  deg : P.natDegree ≤ L
  deg' : (lift P).natDegree ≤ L
  on_disk : ∀ w : ℂ, ‖w‖ ≤ b → ‖(lift P).eval w‖ ≤ E
  shifted : ∀ j ∈ interval b, ‖(lift P).eval (center x j)‖ ≤ E
  quotient : ∀ j ∈ interval b, ∀ w : ℂ, ‖w‖ ≤ b →
    ‖(divided (lift P) (center x j)).eval w‖ ≤ E

theorem ready_at (h : 0 < Y) (b : ℕ) (x : ℝ) (v : totalDegree P ≤ L) :
    ∀ᶠ n : ℕ in atTop, Ready b x (allowanceE Y n) L P := by
  obtain ⟨B,_,w⟩ := fixed_bound (lift P) b
  have a : ∀ᶠ n : ℕ in atTop, ∀ j : ↥(interval b),
      ‖(lift P).eval (center x j.val)‖ ≤ allowanceE Y n ∧
      ∀ u : ℂ, ‖u‖ ≤ b →
        ‖(divided (lift P) (center x j.val)).eval u‖ ≤ allowanceE Y n := by
    apply eventually_all.mpr
    intro j
    obtain ⟨C,_,m⟩ := fixed_bound (divided (lift P) (center x j.val)) b
    filter_upwards [more h ‖(lift P).eval (center x j.val)‖,more h C] with n e g
    exact ⟨e,fun u p => (m u p).trans g⟩
  filter_upwards [more h B,a] with n e g
  exact ⟨(max_le_iff.mp v).1,(max_le_iff.mp v).2,fun u p => (w u p).trans e,
    fun j y => (g ⟨j,y⟩).1,fun j y => (g ⟨j,y⟩).2⟩

theorem ready_all [Fintype κ] (h : 0 < Y) (b : ℕ) (x : Four ℝ)
    (P : κ → Four ℤ[X]) :
    ∃ L, ∀ᶠ n : ℕ in atTop, ∀ i s, Ready b (x s) (allowanceE Y n) L (P i s) := by
  obtain ⟨L,w⟩ := Finite.exists_le fun i : κ × Fin 4 => totalDegree (P i.1 i.2)
  exact ⟨L,eventually_all.mpr fun i =>
    eventually_all.mpr fun s => ready_at h b (x s) (w (i,s))⟩

def raw (n : ℕ) (i j : Fin N) := arg n i.val j.val

theorem raw_le (pn : 0 < n) (v : N = n*b) (i j : Fin N) : ‖raw n i j‖ ≤ b := by
  let : NeZero N := ⟨Nat.ne_zero_of_lt i.isLt⟩
  simpa only [digit,one_mul,raw] using arguments pn v 1 i j

namespace Layout

def entry (F : Layout N n b d) (x : ℝ) (i j : Fin N) :=
  carrier N (n*x) (F.row i) (F.col j)

def sample (F : Layout N n b d) (x : ℝ) (i j : Fin N) :=
  center x (F.offset i j)

def term (F : Layout N n b d) (x : ℝ) (P : ℤ[X]) (shifted : Prop) [Decidable shifted]
    (i j : Fin N) :=
  (lift P).eval (if shifted then F.sample x i j else raw n i j) * F.entry x i j

theorem entry_le (F : Layout N n b d) (p : 0 < N) (g : good n b x E δ)
    (i j : Fin N) : ‖F.entry x i j‖ ≤ E :=
  (carrier_bound p ((n:ℝ)*x) _ _).trans g.1

theorem term_le (F : Layout N n b d) (pn : 0 < n) (p : 0 < N) (v : N = n*b)
    (g : good n b x E δ) (h : Ready b x E L P) (s : Prop) [Decidable s] (i j : Fin N) :
    ‖F.term x P s i j‖ ≤ E^2 := by
  have u := F.entry_le p g i j
  rw [term,norm_mul,sq]
  refine mul_le_mul ?_ u (norm_nonneg _) ((norm_nonneg _).trans u)
  split
  · exact h.shifted _ (F.mem _ _)
  exact h.on_disk _ (raw_le pn v _ _)

end Layout

end Kummer.Clock.Rotor
end FeedbackProof
end
