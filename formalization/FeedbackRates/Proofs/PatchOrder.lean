module

public import FeedbackRates.Proofs.PatchFibers

/-!
# The order in a simultaneous separation test must be fixed before taking the limit

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Patch
open Real (exp log)
variable {ι : Type} [Fintype ι] {n K T R : ℕ} {H B U : ℝ} {c : ι → ℝ}

variable {w : ι → Cell} {t : Fin 4 → ℝ}

open LogTest
variable {q : Query} {u : ι → ℤ}

theorem uniqueness {a : Cube n → ℝ} (h : moments (sites n) a (2*n^12)) : a = 0 := by
  let f (i : Cube n) := finProdFinEquiv (i 1,i 0)
  let g (i : Cube n) := finProdFinEquiv (i 3,i 2)
  have b : Function.Injective (fun i => (f i,g i)) := by
    intro i j e
    have l : (i 1,i 0) = (j 1,j 0) := finProdFinEquiv.injective (congrArg Prod.fst e)
    have r : (i 3,i 2) = (j 3,j 2) := finProdFinEquiv.injective (congrArg Prod.snd e)
    simp only [Prod.mk.injEq] at l r
    funext k
    fin_cases k
    exact l.2
    exact l.1
    exact r.2
    exact r.1
  apply two_fibers b
  intro j e k y
  apply components
  intro x
  have p : j+k < 2*n^12 := by
    rw [show n^12 = n^6 * n^6 by ring]
    omega
  refine Eq.trans ?_ (h.real p ((n:ℝ)^6) x)
  apply Finset.sum_congr rfl
  intro i _
  simp only [linear,sites,f,g,finProdFinEquiv_apply_val]
  push_cast
  ring

theorem fails_high (h : queryData q) {d : Cube n → ℤ} (b : allowed n d) :
    ¬ reads q (sites n) d (2*n^12) := by
  intro e
  have r := uniqueness (a:=fun i => (d i:ℝ) * power q (sites n i)) (reads.real.mp e)
  apply b.1
  funext i
  have w : (d i:ℝ) * power q (sites n i) = 0 := congrFun r i
  rw [← table.eval h] at w
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp w).resolve_right (Real.exp_pos _).ne')

theorem two_orders (h : queryData q) (e : exceptionAt q) (R : ℕ) :
    ∀ᶠ n : ℕ in atTop, (∃ d, allowed n d) ∧ passes q R n ∧ ¬ passes q (2*n^12) n := by
  filter_upwards [integer_supply,eventually_passes h e R] with n v u
  obtain ⟨d,r⟩ := v
  exact ⟨⟨d,r⟩,u,fun p => fails_high h r (p d r)⟩

end LogMatrix.Patch
end FeedbackProof
end
