module

public import FeedbackRates.Proofs.OrbitDiskFamily

/-!
# A nonzero minor over the ring of algebraic integers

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

def view (T : Matrix ι κ A[X]) (g : G) (z : ℂ) : Matrix ι κ ℂ :=
  T.map (read g z)

variable [Fintype ι] [Fintype κ] {T : Matrix ι κ A[X]}
variable {Z : Matrix ι ι A[X]}

section Square
variable [DecidableEq ι]

theorem entire_det (a : ∀ i j, entire (Z i j)) : entire Z.det := by
  rw [det_apply']
  apply integral_iff.mpr
  refine whole.sum_mem fun σ _ => whole.mul_mem ?_ (whole.prod_mem
    fun i _ => integral_iff.mp (a _ _))
  exact ⟨(↑(Equiv.Perm.sign σ) : (integralClosure ℤ A)[X]),
    by rw [map_intCast]⟩

theorem view_det (Z : Matrix ι ι A[X]) (g : G) (z : ℂ) :
    read g z Z.det = (view Z g z).det :=
  RingHom.map_det _ _

theorem degree_det (a : ∀ i j, (Z i j).natDegree ≤ D) :
    Z.det.natDegree ≤ Fintype.card ι * D := by
  rw [det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => (natDegree_mul_le).trans ?_
  rw [natDegree_intCast,zero_add]
  exact degree_bound (fun _ => a _ _)

end Square

theorem witness (T : Matrix ι κ A[X]) (g : G) (z : ℂ)
    (e : ∀ i j, entire (T i j))
    (a : ∀ i j, (T i j).natDegree ≤ D)
    (b : ∀ g w, ‖w‖ ≤ 1 → Estimate.bounded (view T g w) B) :
    let R := (view T g z).rank
    ∃ (p : A[X]) (u : Fin R → ι) (v : Fin R → κ),
      entire p ∧ p ≠ 0 ∧ p.natDegree ≤ R*D ∧
      (∀ f w, ‖w‖ ≤ 1 → ‖read f w p‖ ≤ exp (expense R B)) ∧
      (∀ f w, read f w p = ((view T f w).submatrix u v).det) := by
  let R := (view T g z).rank
  obtain ⟨u,v,n⟩ := Cluster.square (view T g z)
  let p := (T.submatrix u v).det
  have y (f w) : read f w p = ((view T f w).submatrix u v).det :=
    view_det _ _ _
  refine ⟨p,u,v,entire_det (Z:=T.submatrix u v) (fun _ _ => e _ _),?_,?_,?_,y⟩
  · intro t
    exact n (by rw [← y,t,map_zero])
  · simpa only [Fintype.card_fin] using
      degree_det (Z:=T.submatrix u v) (D:=D) (fun _ _ => a _ _)
  · intro f w k
    rw [y]
    refine (det_coarse (B:=B) (fun _ _ => b _ _ k _ _)).trans_eq ?_
    rw [Fintype.card_fin]
end Kummer.OrbitDisk
end FeedbackProof
end
