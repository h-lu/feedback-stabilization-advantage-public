module

public import FeedbackRates.Proofs.LayerEntries
public import FeedbackRates.Proofs.Diophantine

/-!
# From integral word polynomials to strict feedback gain

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Binary
open Subseq Pivot
variable (P : Counter d) (l : Vec d) (w u : Word 2)

def row (i j k : Fin d) (e : ℕ) :=
  (1/2:ℝ) • axis i + (e:ℝ) • ((-2:ℝ) • axis j) + ((e:ℝ)^2) • axis k

theorem halt_counter : ∃ d, ∃ P : Counter d, ∃ i j k : Fin d,
    i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
    ∀ e : ℕ, halt e ↔ F (B P (row i j k e)) < L (B P (row i j k e)) := by
  obtain ⟨k,p,_,he⟩ := halt_poly
  obtain ⟨d,P,i,j,r,a,b,c,z⟩ := match_test p
  refine ⟨d,P,i,j,r,a,b,c,fun e => ?_⟩
  have g : wordTest p e = f P (row i j r e) := funext (z e)
  have h : invariant P (row i j r e) := by
    intro w n m
    rw [← g,test_pad]
  have v := test_positive p e
  rw [g] at v
  rw [detects _ _ h v,he,test_iff,g]

theorem cut_counter {α : ℝ} (a : fromBelow α) :
    ∃ d, ∃ P : Counter d, ∃ i j : Fin d, i ≠ j ∧
    ∀ t : ℝ, 0 ≤ t → (F (B P (axis i + t • axis j)) < L (B P (axis i + t • axis j)) ↔ t < α) := by
  obtain ⟨k,p,he⟩ := cut_poly a
  obtain ⟨d,P,i,j,b,z⟩ := match_cut p
  refine ⟨d,P,i,j,b,fun t ht => ?_⟩
  have g : cutTest p t = f P (axis i + t • axis j) := funext (z t)
  have h : invariant P (axis i + t • axis j) := by
    intro w n m
    rw [← g,cut_pad]
  have v := cut_positive p ht
  rw [g] at v
  rw [detects _ _ h v,← g,cut_iff _ he ht]

end Binary
open Binary Subseq

theorem prove_subsequenceReduction :
  ∃ (k d : ℕ) (p : MvPolynomial (Fin (k+1)) ℤ) (U : Family 2 d)
      (v l x y : Vec d), 1 ≤ k ∧ 0 < d ∧ integral U ∧ upper U ∧ (∀ i j, U i j j = 1) ∧
    (∀ i, ∃ n : ℤ, v i = n) ∧ (∀ i, ∃ a b c : ℚ, l i = a ∧ x i = b ∧ y i = c) ∧
    ∀ e : ℕ,
      let r := l + (e : ℝ) • x + ((e : ℝ)^2) • y
      let A := bitPair U v r
      let T := normalizedBlock A 0 (Fin.last (d+1))
      let s := fun w => prod T w 0 (Fin.last (d+1))
      (halt e ↔ ∃ z : Fin (k+1) → ℕ, z 0 = e ∧ MvPolynomial.eval (fun i => (z i : ℤ)) p = 0) ∧
      (∀ w, wordTest p e w = dotProduct r ((prod U w).mulVec v)) ∧
      (∀ w n j, wordTest p e (pad n w j) = wordTest p e w) ∧
      (∃ w, 0 < wordTest p e w) ∧ (halt e ↔ ∃ w, wordTest p e w < 0) ∧
      (∀ w, Tendsto (fun n => s (pad n w n) / ((2 : ℝ)^n * (1/4)^n)) atTop
        (𝓝 (16/3 * midWeight w * wordTest p e w))) ∧
      L A = 1 ∧ (halt e ↔ F A < L A) := by
  obtain ⟨k,p,hk,he⟩ := halt_poly
  obtain ⟨d,P,i,j,r,_,_,_,z⟩ := match_test p
  refine ⟨k,d,p,P.A,P.v,(1/2:ℝ) • axis i,(-2:ℝ) • axis j,axis r,hk,
    Nat.zero_lt_of_lt i.isLt,P.int,P.tri,P.diag,P.init,?_,fun e => ?_⟩
  · intro l
    obtain ⟨a,h⟩ := show Qval (((1/2:ℝ) • axis i) l) by simp
    obtain ⟨b,g⟩ := show Qval (((-2:ℝ) • axis j) l) by simp
    obtain ⟨c,t⟩ := Qval.unit r l
    exact ⟨a,b,c,h,g,t⟩
  have g : wordTest p e = f P (Binary.row i j r e) := funext (z e)
  have h : invariant P (Binary.row i j r e) := by
    intro w n m
    rw [← g,test_pad]
  have p' := test_positive p e
  rw [g] at p'
  have iff := (he e).trans (test_iff p e)
  refine ⟨he e,z e,fun w n m => test_pad p e n m w,test_positive p e,iff,fun w => ?_,
    (critical_rate P (Binary.row i j r e)).2.2,?_⟩
  · rw [g]
    exact limit _ _ w h
  exact (iff.trans (by rw [g])).trans (detects _ _ h p').symm

theorem prove_leftCuts :
  ∀ α ∈ Ioo (0 : ℝ) 1, fromBelow α →
    ∃ (d : ℕ) (A : Family 2 (d+2)) (u : Slot 2 (d+2)) (a b : ℚ),
      rational A ∧ positiveTri A ∧ L A = 1 ∧ u.2.1 < u.2.2 ∧ a ≠ 0 ∧
      let B := fun t : ℝ => put A u ((a : ℝ)*t + b)
      bitTemplate B ∧
      ∀ t ∈ Icc (0 : ℚ) 1, L (B t) = 1 ∧ (F (B t) < L (B t) ↔ (t : ℝ) < α) := by
  intro α _ a
  obtain ⟨d,P,i,j,b,h⟩ := cut_counter a
  have y : axis i j = 0 := by simp [axis,b.symm]
  refine ⟨d,B P (axis i),slot j,4,0,Binary.rat _ _ (Qval.unit i),positive _ _,
    (critical_rate _ _).2.2,lt_top _,by norm_num,?_⟩
  simp only [Rat.cast_ofNat,Rat.cast_zero,add_zero]
  refine ⟨unit_template _ _ _ (Qval.unit _) y,fun t ht => ?_⟩
  rw [put_eq _ _ _ y]
  exact ⟨(critical_rate _ _).2.2,h _ (by exact_mod_cast ht.1)⟩

end FeedbackProof
end
