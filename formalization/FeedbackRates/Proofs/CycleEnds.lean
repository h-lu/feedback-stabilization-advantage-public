module

public import FeedbackRates.Proofs.CycleBounds

/-!
# Balanced periods and the two extremal window patterns

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

theorem Spin.mem (z : Spin a b r s p q Z) : value a b r s p q Z ∈ interval a b r s := by
  have t := z.toward
  simp only [interval,Set.mem_ofPred_eq,min_le_iff,le_max_iff,EReal.coe_le_coe_iff]
  by_cases g : r < 1 ∨ a < r
  · simp only [bend,ite_eq_left g,one_mul] at t
    refine ⟨Or.inl t,Or.inr ?_⟩
    rw [otherEnd,ite_eq_right (show r ≠ 1 by have := z.ok.a1; grind)]
    split
    · rename_i h
      exact EReal.coe_le_coe (z.finite_upper (g.resolve_right (not_lt.mpr h.1.le)) h.2)
    exact le_top
  simp only [bend,ite_eq_right g,neg_mul,one_mul,neg_le_neg_iff] at t
  refine ⟨Or.inr ?_,Or.inl t⟩
  push Not at g
  have gr : 1 ≤ r := g.1
  rw [otherEnd]
  split
  · exact_mod_cast z.value_nn
  rename_i e
  rw [ite_eq_left (show r < a ∧ s < 1 from
    ⟨lt_of_le_of_ne g.2 z.ok.ra,z.ok.small gr⟩)]
  exact EReal.coe_le_coe (z.finite_lower (lt_of_le_of_ne gr (Ne.symm e)))

def even (a b : ℝ) (i : ℕ) := ⌊(i:ℝ)*nu a b⌋₊

theorem even_spin (h : seriesData a b r s) (g : (q:ℝ)*nu a b = p) (m : 0 < q) :
    Spin a b r s p q (even a b) := by
  refine ⟨h,⟨m,by simp [even],?_,?_⟩,g⟩
  · exact fun i j e => Nat.floor_mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) h.freq.le)
  intro i
  rw [even,Nat.cast_add,add_mul,g,Nat.floor_add_natCast
    (mul_nonneg (Nat.cast_nonneg i) h.freq.le),even]

theorem even_window (h : seriesData a b r s) (i j : ℕ) :
    count (even a b) i j = even a b j ∨ count (even a b) i j = even a b j + 1 := by
  have e (i : ℕ) : (even a b i:ℝ) ≤ i*nu a b ∧ (i:ℝ)*nu a b < even a b i + 1 :=
    ⟨Nat.floor_le (mul_nonneg (Nat.cast_nonneg i) h.freq.le),Nat.lt_floor_add_one _⟩
  have t := e (i+j)
  rw [Nat.cast_add] at t
  have a' : even a b i + even a b j < even a b (i+j)+1 := by
    exact_mod_cast (show (even a b i:ℝ)+even a b j < even a b (i+j)+1 by linarith [e i,e j])
  have b' : even a b (i+j) < even a b i + even a b j + 2 := by
    exact_mod_cast (show (even a b (i+j):ℝ) < even a b i + (even a b j:ℝ) + 2 by
      linarith [e i,e j])
  unfold count
  omega

theorem even_value (h : seriesData a b r s) (g : (q:ℝ)*nu a b = p) (m : 0 < q) :
    value a b r s p q (even a b) = star a b r s := by
  have z := even_spin h g m
  have t (j : ℕ) : mean a b r s q (even a b) j = atKnot a b r s j := by
    rw [mean,at_piece h,← z.piece_avg,avg,avg]
    apply Finset.sum_congr rfl
    intro i _
    rcases even_window h i j with e|e <;> rw [e] <;> unfold even
    · rw [left]
    rw [right h]
  rw [formula h g m,value]
  simp only [t,summand]

def singleRun (p q : ℕ) (i : ℕ) := ((i+(q-1))/q)*p

theorem single_cycle (p : ℕ) (m : 0 < q) : Cycle p q (singleRun p q) := by
  refine ⟨m,?_,fun i j e => Nat.mul_le_mul_right _ (Nat.div_le_div_right
    (Nat.add_le_add_right e _)),?_⟩
  · rw [singleRun,Nat.div_eq_of_lt (by omega),zero_mul]
  intro i
  rw [singleRun,show i+q+(q-1)=i+(q-1)+q by omega,Nat.add_div_right _ m,add_mul,one_mul,singleRun]

theorem single_window (m : 0 < q) (j' : j ≤ q) (i p : ℕ) :
    count (singleRun p q) i j = 0 ∨ count (singleRun p q) i j = p := by
  have l : (i+(q-1))/q ≤ (i+j+(q-1))/q := Nat.div_le_div_right (by omega)
  have u : (i+j+(q-1))/q ≤ (i+(q-1))/q+1 := by
    rw [← Nat.add_div_right _ m]
    exact Nat.div_le_div_right (by omega)
  rcases l.eq_or_lt with e|e
  · left; simp [count,singleRun,e]
  right
  have t : (i+j+(q-1))/q = (i+(q-1))/q+1 := by omega
  simp [count,singleRun,t,add_mul]

end Mech
end FeedbackProof
end
