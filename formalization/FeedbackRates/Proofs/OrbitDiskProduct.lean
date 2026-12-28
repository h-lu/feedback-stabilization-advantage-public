module

public import FeedbackRates.Proofs.OrbitDiskOrbit

/-!
# Evaluation of a polynomial orbit at one common complex point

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

def read (g : G) (w : ℂ) : A[X] →+* ℂ :=
  eval₂RingHom (included g).toRingHom w

theorem read_as (g : G) (w : ℂ) (p : A[X]) :
    read g w p = (p.map (included g).toRingHom).eval w :=
  (eval_map _ _).symm

theorem read_act (g f : G) (w : ℂ) (p : A[X]) :
    read g w (act f p) = read (g*f) w p := by
  rw [read_as,read_as]
  change ((p.map f.toRingEquiv.toRingHom).map _).eval w = _
  rw [Polynomial.map_map]
  rfl

theorem read_int (g : G) (w : ℂ) (f : ℤ[X]) :
    read g w (f.map (algebraMap ℤ A)) = (overC f).eval w := by
  rw [read_as,Polynomial.map_map,RingHom.ext_int ((included g).toRingHom.comp (algebraMap ℤ A)) (algebraMap ℤ ℂ)]

theorem read_orbit [Fintype (G ⧸ L)] {f : ℤ[X]}
    (e : f.map (algebraMap ℤ A) = orbit L p) (w : ℂ) :
    ‖(overC f).eval w‖ = ∏ i : G ⧸ L, ‖read i.out w p‖ := by
  rw [← read_int (1:G),e,orbit,map_prod,norm_prod]
  simp only [read_act,one_mul]

theorem prod_bound [Fintype ι] (v : ι → ℝ)
    (a : ∀ i, 0 ≤ v i) (b : ∀ i, v i ≤ exp B) :
    ∏ i, v i ≤ exp (B * Fintype.card ι) := by
  rw [mul_comm,Real.exp_nat_mul]
  simpa using (Finset.prod_le_prod₀ (s:=Finset.univ) (fun i _ => a i) (fun i _ => b i))

end Kummer.OrbitDisk
end FeedbackProof
end
