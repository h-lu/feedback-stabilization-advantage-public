module

public import FeedbackRates.Proofs.DividedCongruence

/-!
# Removing prime powers under lower-degree cancellations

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

namespace Contact
open Polynomial
variable {L J e j k r u y : ℕ} {α M σ W V ρ A E : ℝ} {a : ι → ℤ}

namespace Divided
variable {p G D : ℕ}

variable {S : Type} [CommRing S]

theorem remove_blocks (f x z : ι → S)
    (h : ∀ a b : ℕ, 0 < b → a + p*b = j + p*K →
      ∑ i, f i * z i^b * x i^a = 0) :
    ∑ i, f i * x i^j * (x i^p-z i)^K =
      ∑ i, f i * x i^(j+p*K) := by
  induction K generalizing f j with
  | zero => simp
  | succ K ih =>
    have a := ih (j:=j+p) f (fun u v l d => h u v l (by rw [Nat.mul_succ]; omega))
    have g := ih (j:=j) (fun i => f i * z i) (by
      intro u v l d
      simpa only [mul_assoc,pow_succ',← mul_assoc] using
        h u (v+1) (Nat.succ_pos _) (by rw [Nat.mul_succ,Nat.mul_succ]; omega))
    rw [show j+p+p*K = j+p*(K+1) by ring] at a
    have e : ∑ i, f i * z i * x i^(j+p*K) = 0 := by
      simpa only [pow_one] using h (j+p*K) 1 (by omega) (by ring)
    rw [e] at g
    rw [← a,← sub_zero (∑ i, f i * x i^(j+p) * (x i^p-z i)^K),← g,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ,pow_add]
    ring

theorem remove_both (f x z y : ι → S)
    (h : ∀ a b d u : ℕ, 0 < b + u → a + p*b = j + p*K → d + p*u = e + p*L →
      ∑ i, f i * z i^b * x i^a * y i^(d+u) = 0) :
    ∑ i, f i * x i^j * (x i^p-z i)^K * y i^e * (y i^p-y i)^L =
      ∑ i, f i * x i^(j+p*K) * y i^(e+p*L) := by
  have a (d : ℕ) (q : ∀ v b : ℕ, 0 < b → v + p*b = j+p*K →
      ∑ i, f i * z i^b * x i^v * y i^d = 0) :
      ∑ i, f i * x i^j * (x i^p-z i)^K * y i^d =
        ∑ i, f i * x i^(j+p*K) * y i^d := by
    have k := remove_blocks (p:=p) (j:=j) (K:=K) (fun i => f i*y i^d) x z (by
      intro u b m s
      refine Eq.trans ?_ (q u b m s)
      exact Finset.sum_congr rfl fun i _ => by ring)
    convert k using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
  have r := remove_blocks (p:=p) (j:=e) (K:=L)
    (fun i => f i * x i^j * (x i^p-z i)^K) y y (by
      intro d u m s
      refine Eq.trans ?_ ((a (d+u) (fun v b _ w => h v b d u (by omega) w s)).trans ?_)
      · exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
      simpa only [pow_zero,mul_one] using h (j+p*K) 0 d u (by omega) (by simp) s)
  exact r.trans (a _ (fun u b m s => h u b (e+p*L) 0 (by omega) s (by simp)))
end Divided
end Contact
end LogMatrix.Patch
end FeedbackProof
end
