module

public import FeedbackRates.Proofs.ConeBounds

/-!
# A five-variable auxiliary polynomial cancelling a large rectangle of coefficients

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

abbrev Unknowns (D : ℕ) := Slot D × Box D → ℚ
abbrev Constraints (D N : ℕ) := Box N × Box (N+D) → ℚ

def build (c : Unknowns D) (t : Slot D) : Coef :=
  ∑ j : Box D, single (xy j) (c (t,j))

theorem build_coeff (c : Unknowns D) (t : Slot D) (i : Box D) :
    (build c t).coeff (xy i) = c (t,i) := by
  rw [build,coeff_sum_at,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  intro j _ h
  rw [coeff_single,Finsupp.single_apply,ite_eq_right (xy_inj.ne h)]

theorem build_small (c : Unknowns D) : small (build c) := by
  intro t i h
  obtain ⟨j,_,g⟩ := sum_support h
  rw [← atom_support g]
  exact inside j

theorem build_ne {c : Unknowns D} (h : c ≠ 0) : build c ≠ 0 := by
  intro g
  apply h
  ext ⟨t,i⟩
  rw [← build_coeff c t i,g]
  rfl

def system (D N : ℕ) (F : Poly) : Unknowns D →ₗ[ℚ] Constraints D N where
  toFun c t := ((expand (build c) F).coeff (xy t.1)).coeff (xy t.2)
  map_add' c d := by
    funext t
    simp only [build,Pi.add_apply,single_add,Finset.sum_add_distrib,expand,add_mul,
      coeff_add,Finsupp.add_apply]
  map_smul' a c := by
    funext t
    simp only [build,Pi.smul_apply,← smul_single,← Finset.smul_sum,expand,smul_mul_assoc,
      coeff_smul,Finsupp.smul_apply,RingHom.id_apply]

theorem large_kernel {L : ℕ} (h : (L+1)^4 < D+1) :
    Module.finrank ℚ (Constraints D (L*D)) < Module.finrank ℚ (Unknowns D) := by
  have a : L*D+1 ≤ (L+1)*(D+1) := by nlinarith
  have b : L*D+D+1 ≤ (L+1)*(D+1) := by nlinarith
  simp only [Constraints,Unknowns,Box,Slot,Side,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin]
  refine lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul a a) (Nat.mul_le_mul b b)) ?_
  have g := Nat.mul_lt_mul_of_pos_right h (show 0 < (D+1)^4 by positivity)
  convert g using 1 <;> ring

theorem auxiliary {L : ℕ} (h : (L+1)^4 < D+1) (F : Poly) (t : excess 0 F) :
    ∃ P : Pattern D, P ≠ 0 ∧ small P ∧ low (expand P F) (L*D) := by
  obtain ⟨c,u,v⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := system D (L*D) F) (large_kernel h))
  have g := LinearMap.mem_ker.mp u
  exact ⟨build c,build_ne v,build_small c,low_of_rect (excess_expand (build_small c) t)
    (fun i j => congrFun g (i,j))⟩

end Cone
end FeedbackProof
end
