module

public import FeedbackRates.Proofs.OrbitDiskIntegral

/-!
# An integer polynomial carrying every conjugate of one auxiliary polynomial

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

theorem finite_orbit (p : A[X]) : ∃ L : Subgroup G, L.FiniteIndex ∧
    ∀ g ∈ L, act g p = p := by
  let F (i : Fin (p.natDegree+1)) := MulAction.stabilizer G (p.coeff i)
  refine ⟨⨅ i, F i, Subgroup.finiteIndex_iInf fun _ => finite_stabilizer_index _, ?_⟩
  intro g h
  ext i : 2
  rw [coeff_act]
  by_cases k : i < p.natDegree+1
  · exact (Subgroup.mem_iInf.mp h) ⟨i,k⟩
  · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i),map_zero]

theorem same_orbit (h : ∀ g ∈ L, act g p = p) {a b : G}
    (e : (a : G ⧸ L) = (b : G ⧸ L)) : act a p = act b p := by
  ext i : 2
  rw [coeff_act,coeff_act]
  exact fixed_on (L:=L) (fun g hg => by rw [← coeff_act,h g hg]) e

variable [Fintype (G ⧸ L)]

def orbit (L : Subgroup G) [Fintype (G ⧸ L)] (p : A[X]) : A[X] :=
  ∏ i : G ⧸ L, act i.out p

theorem invariant (h : ∀ g ∈ L, act g p = p) (g : G) :
    act g (orbit L p) = orbit L p := by
  rw [orbit,map_prod]
  apply Fintype.prod_equiv (MulAction.toPerm g)
  intro i
  rw [act_comp]
  apply same_orbit h
  change ((g*i.out : G) : G ⧸ L) = (g • i : G ⧸ L).out
  rw [QuotientGroup.out_eq']
  change g • (i.out : G ⧸ L) = g • i
  rw [QuotientGroup.out_eq']

theorem degree_bound {v : ι → A[X]} [Fintype ι]
    (h : ∀ i, (v i).natDegree ≤ D) :
    (∏ i, v i).natDegree ≤ Fintype.card ι * D := by
  refine (natDegree_prod_le _ _).trans ?_
  simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset ι)
    (fun i => (v i).natDegree) D (fun i _ => h i)

theorem descend (a : entire p) (b : p ≠ 0) (h : ∀ g ∈ L, act g p = p) :
    ∃ f : ℤ[X], f ≠ 0 ∧ f.natDegree ≤ Fintype.card (G ⧸ L) * p.natDegree ∧
      f.map (algebraMap ℤ A) = orbit L p := by
  have m : entire (orbit L p) := entire.prod fun i _ => a.act _
  obtain ⟨f,r⟩ := m.descend (invariant h)
  refine ⟨f,?_,?_,r⟩
  · intro e
    have j : orbit L p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => act_ne_zero _ b
    exact j (by rw [← r,e,Polynomial.map_zero])
  · rw [← natDegree_map_eq_of_injective (algebraMap ℤ A).injective_int f,r]
    exact degree_bound (fun _ => natDegree_map_le)

end Kummer.OrbitDisk
end FeedbackProof
end
