module

public import FeedbackRates.Proofs.Scalar

/-!
# Prefix copies and the two bit transitions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Bits
variable {A : Family (k+2) d} {q : Fin (k+1)}

def place (p : Fin (k+1)) (x : Vec d) : Vec ((k+1)*d) :=
  fun i => let a := finProdFinEquiv.symm i
           if a.1 = p then x a.2 else 0

@[simp] theorem place_at (p q : Fin (k+1)) (x : Vec d) (j : Fin d) :
    place q x (finProdFinEquiv (p,j)) = if p = q then x j else 0 := by simp [place]

@[simp] theorem place_norm (q : Fin (k+1)) (x : Vec d) : ‖place q x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    by_cases h : a = q
    · simpa [h] using norm_le_pi_norm x b
    simp [h]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  simpa using norm_le_pi_norm (place q x) (finProdFinEquiv (q,i))

theorem mul_place (M : Mat ((k+1)*d)) (p q : Fin (k+1)) (x : Vec d) (j : Fin d) :
    M.mulVec (place q x) (finProdFinEquiv (p,j)) =
      ∑ i, M (finProdFinEquiv (p,j)) (finProdFinEquiv (q,i)) * x i := by
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [mul_ite]

theorem coeff (A : Family (k+2) d) (b : Fin 2) (p q : Fin (k+1)) (j l : Fin d) :
    prefixPair A b (finProdFinEquiv (p,j)) (finProdFinEquiv (q,l)) =
    if b = 0 then
      if p = 0 then A q.castSucc j l else 0
    else if q = Fin.last k then
      if p = 0 then A (Fin.last (k+1)) j l else 0
    else if p.val = q.val + 1 ∧ j = l then 1 else 0 := by
  simp [prefixPair]

theorem zero_place (A : Family (k+2) d) (q : Fin (k+1)) (x : Vec d) :
    (prefixPair A 0).mulVec (place q x) = place 0 ((A q.castSucc).mulVec x) := by
  funext i
  obtain ⟨⟨p,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [mul_place]
  by_cases h : p = 0 <;> simp [coeff,h,Matrix.mulVec,dotProduct]

theorem one_next (A : Family (k+2) d) {p q : Fin (k+1)} (e : p.val = q.val + 1) (x : Vec d) :
    (prefixPair A 1).mulVec (place q x) = place p x := by
  funext i
  obtain ⟨⟨r,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  have n : q ≠ Fin.last k := by rintro rfl; simp at e; omega
  rw [mul_place]
  simp [coeff,n,← e,← Fin.ext_iff,ite_mul,ite_and]

theorem one_last (A : Family (k+2) d) (x : Vec d) :
    (prefixPair A 1).mulVec (place (Fin.last k) x) = place 0 ((A (Fin.last (k+1))).mulVec x) := by
  funext i
  obtain ⟨⟨p,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [mul_place]
  by_cases h : p = 0 <;> simp [coeff,h,Matrix.mulVec,dotProduct]

theorem to_root (A : Family (k+2) d) (x : Vec ((k+1)*d)) :
    ∃ y, (prefixPair A 0).mulVec x = place 0 y := by
  refine ⟨fun j => (prefixPair A 0).mulVec x (finProdFinEquiv (0,j)), ?_⟩
  funext i
  obtain ⟨⟨p,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  by_cases h : p = 0
  · simp [h]
  rw [place_at,ite_eq_right h]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp [coeff,h]


theorem inject (hk : 0 < k) (hd : 0 < d) (A : Family (k+2) d) :
    Function.Injective (prefixPair A) := by
  let p : Fin (k+1) := ⟨1,by omega⟩
  let j : Fin d := ⟨0,hd⟩
  have hn : p ≠ 0 := by simp [p,Fin.ext_iff]
  have hq : (0 : Fin (k+1)) ≠ Fin.last k := by simp [Fin.ext_iff,hk.ne]
  have e : prefixPair A 0 ≠ prefixPair A 1 := by
    intro h
    have a := congrArg (fun M : Mat ((k+1)*d) => M (finProdFinEquiv (p,j))
      (finProdFinEquiv (0,j))) h
    simp [coeff,hn,hq,show p.val = 1 from rfl] at a
  intro i l
  fin_cases i <;> fin_cases l <;> simp [e,e.symm]

theorem integral_pair (h : integral A) : integral (prefixPair A) := by
  intro i j l
  obtain ⟨⟨p,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨r,c⟩,rfl⟩ := finProdFinEquiv.surjective l
  rw [coeff]
  split_ifs <;> first | exact h _ _ _ | exact ⟨0,(Int.cast_zero (R := ℝ)).symm⟩ | exact ⟨1,(Int.cast_one (R := ℝ)).symm⟩

theorem leaf (A : Family (k+2) d) (q : Fin (k+1)) (j l : Fin d) (t : ℝ) :
    prefixPair (put A (q.castSucc,j,l) t) = put (prefixPair A) (leafSlot q j l) t := by
  funext i
  ext a b
  obtain ⟨⟨p,u⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨r,v⟩,rfl⟩ := finProdFinEquiv.surjective b
  have n := (Fin.castSucc_lt_last q).ne'
  simp [coeff,put,leafSlot,n]
  split_ifs <;> grind

end Bits
end FeedbackProof
end
