module

public import FeedbackRates.Proofs.ContactPrice

/-!
# Simultaneous growth of the tangential order on translation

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


open Spectrum
variable {l : Level}

theorem shifted (h : depth w c L (2*R)) (u0 : t 0 ≠ 0) (g : cone t)
    (v : K+J ≤ L) (num : (Fintype.card ι:ℝ) ≤ exp H) (x : ∀ i, |c i| ≤ exp V)
    (whole : ∀ i, Zval (c i)) (size : ∀ e < R, exp V * (T:ℝ)^e ≤ exp H)
    (costs : cost B t) (b : ∀ i, box T (w i))
    (p : ∀ d < J, length T J (t 1/t 0) ^ d ≤ exp U)
    (s : 0 ≤ σ) (ok : Level.good 128 l (t 1/t 0)) (pos : 0 < l.degree)
    (q : E ≤ R*Cluster.radius l) (p' : E ≤ σ*K)
    (small : charge l J H U (T*B) σ < E) :
    depth w (shift w c t) J R := by
  intro e g' j y u
  have d : depth w (weight w c e) L R := by
    intro r m k a b'
    refine Eq.trans ?_ (h (e+r) (by omega) k a b')
    apply Finset.sum_congr rfl
    intro i _
    simp only [weight,pow_add,mul_assoc]
  have z (i : ι) : Zval (weight w c e i) :=
    (whole i).mul (Zval.pow (Zval.nat _) _)
  have l' (i : ι) : |weight w c e i| ≤ exp H := by
    rw [weight,abs_mul,abs_pow,Nat.abs_cast]
    exact (mul_le_mul (x i)
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast b i 3) e) (by positivity)
      (by positivity)).trans (size e g')
  obtain ⟨a,pa⟩ := include_cost costs b z
  have r := vanish d u0 g v num l' costs b p pa s ok pos q p' small u j.isLt
  refine Eq.trans ?_ (pa.decode r y.val)
  apply Finset.sum_congr rfl
  intro i _
  simp only [weight,shift]
  ring

end Contact
end LogMatrix.Patch
end FeedbackProof
end
