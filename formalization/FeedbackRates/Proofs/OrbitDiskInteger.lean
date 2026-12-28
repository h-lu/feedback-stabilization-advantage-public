module

public import FeedbackRates.Proofs.OrbitDiskLine

/-!
# Removing the embedding from the rank of an integer specialization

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


open LogMatrix.GlobalJet (trunc trunc_tail)
variable {μ : Type} [Fintype μ] {U V σ R : ℝ} {j b : ℕ}
variable {F : μ → Matrix ι κ A[X]} {c : μ → A} {t : μ → ℂ}
open Patch (Cell)
variable [Fintype ι] [Fintype κ]
variable {a : μ → Cell} {u : μ → ℤ} {W : ℕ}

def linear (a : μ → Cell) (u : μ → ℤ) (x y z v : ℂ) (i : μ) :=
  (a i 0 + a i 1*x)*y + (a i 2 + a i 3*x)*z + u i*v

def integer (a : μ → Cell) (u : μ → ℤ) (x y z v : ℕ) (i : μ) : ℤ :=
  (a i 0 + a i 1*(x:ℤ))*y + (a i 2 + a i 3*(x:ℤ))*z + u i*v

theorem read_nat (g : G) (p : A[X]) (x : ℕ) :
    read g x p = included g (p.eval x) := by
  rw [read_as,eval_map]
  have e := eval₂_at_apply (p:=p) (included g).toRingHom (x:A)
  rw [map_natCast] at e
  exact e

theorem trunc_int (g : G) (i : ℤ) (n : ℕ) :
    included g (∑ k ∈ Finset.range n, (i:A)^k / k.factorial) =
      GlobalJet.trunc n i := by
  simp [GlobalJet.trunc]

def sampled (F : μ → Matrix ι κ A[X]) (n x : ℕ) (t : μ → ℤ) :=
  Matrix.of fun i j =>
    ∑ s, (∑ k ∈ Finset.range n, (t s:A)^k / k.factorial) * (F s i j).eval (x:A)

omit [Fintype ι] [Fintype κ] in
theorem sampled_eq (F : μ → Matrix ι κ A[X]) (g : G) (n x y z v : ℕ) :
    approx F g x n (linear a u x y z v) =
      conjugate (sampled F n x (integer a u x y z v)) g := by
  have eq (i) : (integer a u x y z v i:ℂ) = linear a u x y z v i := by
    unfold integer linear
    push_cast
    rfl
  ext i j
  simp only [approx,combine,view,conjugate,sampled,of_apply,map_apply,read_nat,Function.comp_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,trunc_int,eq]

def limits (F : μ → Matrix ι κ A[X]) (a : μ → Cell) (u : μ → ℤ) (D n W : ℕ) :=
  let R := Fintype.card κ * (n+D)
  ∀ x y z v : ℕ, x ≤ R → y ≤ R → z ≤ R → v ≤ R →
    (conjugate (sampled F n x (integer a u x y z v)) 1).rank ≤ W

theorem all_samples (e : limits F a u D n W) (g : G) {x y z v : ℕ}
    (hx : x ≤ Fintype.card κ * (n+D)) (hy : y ≤ Fintype.card κ * (n+D))
    (hz : z ≤ Fintype.card κ * (n+D)) (hv : v ≤ Fintype.card κ * (n+D)) :
    (approx F g x n (linear a u x y z v)).rank ≤ W := by
  rw [sampled_eq]
  exact (GlobalJet.minor_transport _ _ _).trans (e x y z v hx hy hz hv)
end Kummer.OrbitDisk
end FeedbackProof
end
