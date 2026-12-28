module

public import FeedbackRates.Proofs.KnotTail

/-!
# A uniform algorithm for approximating the endpoint with arbitrary accuracy

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Endpoint
open Real (log exp)
open Mech Eff Computable
variable {X : Type} [Primcodable X] {D : X → Prop}

theorem approx_freq : Both seriesPromise freq :=
  ((Both.one.div (rational_both cb) (fun _ hx => (data hx).pb)).logarithm
    (fun _ hx => one_div_pos.mpr (data hx).pb)).div
      ((rational_both ca).logarithm (fun _ hx => (data hx).pa))
      (fun _ hx => Real.log_pos (data hx).a1)

theorem approx_cost : Both seriesPromise costX := by
  have w := rational_both (D := seriesPromise) cr
  exact (((w.add (Both.one.div w (fun _ h => (data h).pr))).add approx_freq).add
    Both.one).div (rational_both cs) (fun _ h => (data h).ps)

theorem approx_t : Both seriesPromise tX := by
  have t := (((rational_both cr).logarithm (fun _ h => (data h).pr)).mul approx_freq).exponential
  apply ((rational_both cs).mul t).congr (fun _ => id)
  intro x h
  rw [tX,Real.rpow_def_of_pos (data h).pr]

theorem approx_rest {c t : X → ℝ} {n : X → ℕ} (hc : Both D c) (ht : Both D t)
    (hn : Computable n) (p : ∀ x, D x → 0 < t x) (s : ∀ x, D x → t x < 1) :
    Both D (fun x => rest (c x) (t x) (n x)) := by
  have z : Both D (fun x => t x ^ n x) := by
    apply ((Both.nat hn).mul (ht.logarithm p)).exponential.congr (fun _ => id)
    intro x hx
    rw [Real.exp_nat_mul,Real.exp_log (p x hx)]
  have f := Both.one.sub ht
  have g := Both.one.div f (fun x hx => sub_pos.mpr (s x hx))
  have j := ht.div f.square (fun x hx => pow_pos (sub_pos.mpr (s x hx)) _)
  exact z.mul ((hc.mul (j.add g)).add ((hc.mul (Both.nat hn)).mul g))

theorem approx_bound : Both (fun x : SeriesInput × ℕ => seriesPromise x.1)
    (fun x => bound x.1 x.2) := by
  exact (rational_both (cpart fst snd)).add (approx_rest
    (approx_cost.comp fst (fun _ => id)) (approx_t.comp fst (fun _ => id)) snd
    (fun _ hx => (data hx).prod_pos) (fun _ hx => (data hx).decay))

theorem compute : Both seriesPromise finiteEnd := by
  constructor
  · have h : Semi (fun x : SeriesInput × ℚ => seriesPromise x.1)
        (fun x => ∃ n, x.2 < part x.1 n) :=
      semi_exists (semi_of_comp (qLt (snd.comp fst) (cpart (fst.comp fst) snd)))
    exact h.iff fun x hx => by
      constructor
      · rintro ⟨n,hn⟩
        exact (Rat.cast_lt.mpr hn).trans_le (sandwich hx n).1
      intro l
      obtain ⟨n,g⟩ := ((partial_lim hx).eventually (lt_mem_nhds l)).exists
      exact ⟨n,Rat.cast_lt.mp g⟩
  have h : Semi (fun x : SeriesInput × ℚ => seriesPromise x.1)
      (fun x => ∃ n, bound x.1 n < (x.2:ℝ)) :=
    semi_exists (approx_bound.2.atQ
      (f := fun t : (SeriesInput × ℚ) × ℕ => (t.1.1,t.2))
      (R := fun t => seriesPromise t.1.1) (a := fun t => t.1.2)
      ((fst.comp fst).pair snd) (fun _ h => h) (snd.comp fst))
  exact h.iff fun x hx => by
    constructor
    · rintro ⟨n,hn⟩
      exact (sandwich hx n).2.trans_lt hn
    intro l
    exact ((bound_lim hx).eventually (gt_mem_nhds l)).exists

theorem approximate : approximable seriesPromise finiteEnd := compute.approx

end Endpoint
end FeedbackProof
end
