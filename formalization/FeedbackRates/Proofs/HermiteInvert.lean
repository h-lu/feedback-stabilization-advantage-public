module

public import FeedbackRates.Proofs.HermiteEliminate

/-!
# Recovering the coefficients of a confluent exponential polynomial

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

variable {I : Finset (ι × ℕ)} {u : ι → ℝ} {c : ι × ℕ → ℝ} {S T : Finset ℝ}
variable {p : ι × ℕ}

theorem kill_other (d : Function.Injective u) (z : support I c)
    (w : ∀ q, step u c p q = 0) (q : ι × ℕ) (e : q.1 ≠ p.1) : c q = 0 := by
  classical
  by_contra g
  let T := I.filter (fun v => v.1 ≠ p.1 ∧ c v ≠ 0)
  have m (q : ι × ℕ) (e : q.1 ≠ p.1) (g : c q ≠ 0) : q ∈ T :=
    Finset.mem_filter.mpr ⟨by_contra fun l => g (z _ l),e,g⟩
  obtain ⟨v,k,f⟩ := Finset.exists_max_image T Prod.snd ⟨q,m q e g⟩
  have a := (Finset.mem_filter.mp k).2
  have j : c (up v) = 0 := by
    by_contra r
    exact (Nat.not_succ_le_self _) (f _ (m (up v) a.1 r))
  have b := w v
  rw [step,j,mul_zero,add_zero] at b
  exact (mul_ne_zero (sub_ne_zero.mpr (d.ne a.1)) a.2) b

theorem step_inverse (d : Function.Injective u) (z : support I c)
    (w : ∀ q, step u c p q = 0) (e : total I u c 0 x = 0) :
    ∀ q, c q = 0 := by
  classical
  have b (q) (h : q ≠ (p.1,0)) : c q = 0 := by
    by_cases t : q.1 = p.1
    · obtain ⟨r,i⟩ := q
      change r = p.1 at t
      subst r
      cases i with
      | zero => exact (h rfl).elim
      | succ i =>
        have a := w (p.1,i)
        simp only [step,up,sub_self,zero_mul,zero_add] at a
        exact (mul_eq_zero.mp a).resolve_left (by positivity)
    exact kill_other d z w q t
  intro q
  by_cases a : q = (p.1,0)
  · subst q
    by_cases h : (p.1,0) ∈ I
    · rw [total,Finset.sum_eq_single_of_mem _ h (fun v _ l => by rw [b v l,zero_mul]),
        start,pow_zero,one_mul] at e
      exact (mul_eq_zero.mp e).resolve_right (Real.exp_pos _).ne'
    exact z _ h
  exact b q a

theorem extra_zero [DecidableEq ι] (h : lowers I) (t : topAt p I) (z : support I c)
    (a : x < y) (e : total I u c 0 x = 0) (f : total I u c 0 y = 0) :
    ∃ s ∈ Ioo x y, total (I.erase p) u (step u c p) 0 s = 0 := by
  have d (s : ℝ) : HasDerivAt (fun y => total I u c 0 y * exp (-u p.1 * y))
      (total (I.erase p) u (step u c p) 0 s * exp (-u p.1 * s)) s := by
    convert (derivative I u c s).mul ((hasDerivAt_id' s).const_mul (-u p.1)).exp using 1
    rw [step_total h t z]
    ring
  obtain ⟨v,k,m⟩ := exists_hasDerivAt_eq_zero a
    (continuous_iff_continuousAt.mpr (fun v => (d v).continuousAt)).continuousOn
    (by simp only [e,f,zero_mul]) (fun v _ => d v)
  exact ⟨v,k,(mul_eq_zero.mp m).resolve_right (Real.exp_pos _).ne'⟩
end Hermite
end LogMatrix
end FeedbackProof
end
