module

public import FeedbackRates.Proofs.ClusterCriterion
public import FeedbackRates.Proofs.FacingCriterion
public import FeedbackRates.Proofs.GlobalJetMinor

/-!
# Algebraic-integer coefficients and the integral polynomial of a Galois orbit

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}

def entire (p : A[X]) : Prop := ∀ i, IsIntegral ℤ (p.coeff i)

def act (g : G) : A[X] →+* A[X] := mapRingHom g.toRingEquiv.toRingHom

theorem coeff_act (g : G) (p : A[X]) (i : ℕ) :
    (act g p).coeff i = g (p.coeff i) :=
  coeff_map g.toRingEquiv.toRingHom i

theorem act_comp (g h : G) (p : A[X]) :
    act g (act h p) = act (g*h) p := by
  ext
  simp only [coeff_act]
  rfl

theorem act_ne_zero (g : G) (a : p ≠ 0) : act g p ≠ 0 := Polynomial.map_ne_zero a

theorem entire.act (a : entire p) (g : G) : entire (OrbitDisk.act g p) := by
  intro i
  rw [coeff_act]
  exact (a i).map g

def whole : Subsemiring A[X] :=
  Polynomial.lifts (integralClosure ℤ A).val.toRingHom

theorem integral_iff : entire p ↔ p ∈ whole := by
  rw [whole,lifts_iff_coeff_lifts]
  refine forall_congr' fun i => ⟨fun a => ?_, ?_⟩
  · exact ⟨⟨p.coeff i,a⟩,rfl⟩
  · rintro ⟨a,e⟩
    rw [← e]
    exact a.property

theorem entire.prod {u : ι → A[X]} {s : Finset ι} (a : ∀ i ∈ s, entire (u i)) :
    entire (∏ i ∈ s, u i) :=
  integral_iff.mpr (whole.prod_mem fun i h => integral_iff.mp (a i h))

theorem entire.descend (a : entire p) (e : ∀ g, OrbitDisk.act g p = p) :
    ∃ f : ℤ[X], f.map (algebraMap ℤ A) = p := by
  change p ∈ Polynomial.lifts (algebraMap ℤ A)
  refine (lifts_iff_coeff_lifts p).mpr fun i => ?_
  obtain ⟨m,h⟩ := fixed_int (a i) fun g => by rw [← coeff_act, e]
  exact ⟨m, by simpa using h.symm⟩

end Kummer.OrbitDisk
end FeedbackProof
end
