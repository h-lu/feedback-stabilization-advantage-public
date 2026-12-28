module

public import FeedbackRates.Proofs.FigurePeaks

/-!
# Verification of the two regimes and the displayed peaks

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Figure
open Real (exp log)
open Split
variable {θ : Weight 1} {z t h : ℝ}

theorem normal_ends : endpoints (normal A) 0 1 := normalize.symm ▸ ends

theorem smaller (u : z < 1) :
    F (extend A (r z)) < L (extend A (r z)) ∧
    L (extend A (r z)) = (4:ℝ)^(1/(2-z)) := by
  have pk := left u
  have gt := greatest pk
  have p : 0 < 2-z := by linarith
  have c : (1-z)/(2-z) ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (sub_pos.mpr u) p,(div_lt_one p).mpr (by linarith)⟩
  have unique (θ) (m : θ ∈ simplex 1) (ne : θ.1 ≠ (1-z)/(2-z)) :
      envelope A (r z) 0 1 θ < 1/(2-z) * log 4 := by
    apply (gt.2 ⟨_,m,rfl⟩).lt_of_ne
    intro e
    have y := pk.2.2.2 θ m ((div_eq_iff log_pos.ne').mpr e)
    exact ne (congrArg Prod.fst y)
  have b : F (extend A (r z)) < L (extend A (r z)) := by
    apply sufficient regularA (pos z) normal_ends (by rw [normalize]; exact contraction) gt
    · exact fun η n => unique _ n.1 (by rw [n.2]; exact c.1.ne)
    exact Or.inl (unique _ (vertex_mem 1) c.2.ne')
  obtain ⟨_,_,_,s⟩ := maxima A (r z) 0 1
  have q := (necessary regularA (pos z) normal_ends gt s b).1
  have l := Plane.regular_L (Block.regular_extend regularA (fun i j => (pos z i j).ne'))
  exact ⟨b,by rw [← Real.exp_log l,q,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<4),mul_comm]⟩

theorem larger (u : 1 ≤ z) :
    F (extend A (r z)) = 4 ∧ L (extend A (r z)) = 4 := by
  let D := extend A (r z)
  have lb : log 4 ≤ log (F D) := by
    apply le_trans _ ((maximum regularA (pos z) true).2 ⟨weight 0,wm ⟨le_rfl,zero_le_one⟩,rfl⟩)
    rw [score,ite_eq_right (show ¬0 < (weight 0).1 from lt_irrefl _)]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · simp [scalarCost,weight,r]
    simpa [scalarCost,weight,r,Real.log_rpow (by norm_num : (0:ℝ) < 4)] using
      le_mul_of_one_le_left log_pos.le u
  have ub : log (L D) ≤ log 4 := by
    obtain ⟨θ,m,e⟩ := (maximum regularA (pos z) false).1
    have h := (envelope_leader (r := r z) regularA normal_ends m).trans
      ((greatest (right u)).2 ⟨_,m,rfl⟩)
    rw [e,one_mul] at h
    exact h
  have a : regular D := Block.regular_extend regularA (fun i j => (pos z i j).ne')
  have p : (0:ℝ) < 4 := by norm_num
  have f := (Real.log_le_log_iff p (Plane.regular_F a)).mp lb
  have l := (Real.log_le_log_iff (Plane.regular_L a) p).mp ub
  exact ⟨((F_le_L D).trans l).antisymm f,l.antisymm (f.trans (F_le_L D))⟩

end Figure

open Figure

theorem prove_splitExample :
  let B := duo !![4/5, -3/5; 3/5, 4/5] !![0, -2; 1/2, 0]
  let A := duo (B 0) ((4 : ℝ) • B 1)
  let r (z : ℝ) (i : Fin 2) (_ : Fin 1) := if i = 0 then 4 else (4 : ℝ) ^ z
  let weight (t : ℝ) : Weight 1 := (t, fun _ => 1 - t)
  let height (z : ℝ) (θ : Weight 1) := envelope A (r z) 0 1 θ / Real.log 4
  let peak (z t h : ℝ) :=
    weight t ∈ simplex 1 ∧ height z (weight t) = h ∧
      IsGreatest (height z '' simplex 1) h ∧
      ∀ θ ∈ simplex 1, height z θ = h → θ = weight t
  (∀ i x, eucl x ≤ eucl ((A i).mulVec x)) ∧
  (A 0).transpose * A 0 = 1 ∧ (B 0).det = 1 ∧
  (B 0).trace = 8/5 ∧ ¬ IsIntegral ℤ (B 0).trace ∧
  (∀ n : ℕ, 0 < n → B 0 ^ n ≠ 1) ∧
  (∀ x, eucl x = 1 → ∃ n : ℕ, eucl ((B 1).mulVec ((B 0 ^ n).mulVec x)) < 1) ∧
  B 1 ^ 2 = -1 ∧
  (∃ C : ℝ, 0 < C ∧ ∀ i (n : ℕ) x, eucl ((B i ^ n).mulVec x) ≤ C * eucl x) ∧
  normal A = B ∧ unimod B ∧ F A = 1 ∧ L A = 1 ∧ F B < 1 ∧ endpoints B 0 1 ∧
  peak 0 (1/2) (1/2) ∧ peak (1/2) (1/3) (2/3) ∧ peak 1 0 1 ∧
  ∀ z : ℝ, 0 ≤ z →
    let D := extend A (r z)
    (∀ t ∈ Icc (0 : ℝ) 1, weight t ∈ simplex 1 ∧
      height z (weight t) = min (1 - t) (t + z * (1 - t))) ∧
    (z < 1 → peak z ((1 - z) / (2 - z)) (1 / (2 - z)) ∧
      F D < L D ∧ L D = (4 : ℝ) ^ (1 / (2 - z))) ∧
    (1 ≤ z → peak z 0 1 ∧ F D = 4 ∧ L D = 4) := by
  intro B A r w height peak
  refine ⟨expands,orth,det 0,tr,nonintegral,infinite_order,small,b_square,powers,normalize,
    Figure.unit,rates.1,rates.2,Figure.contraction,ends,?_,?_,right le_rfl,?_⟩
  · change Figure.peak 0 _ _
    convert left (by norm_num : (0:ℝ) < 1) using 1 <;> norm_num
  · change Figure.peak (1/2) _ _
    convert left (by norm_num : (1:ℝ)/2 < 1) using 1 <;> norm_num
  intro z _ D
  exact ⟨fun t i => ⟨wm i,value _ _⟩,fun l => ⟨left l,smaller l⟩,fun l => ⟨right l,larger l⟩⟩

end FeedbackProof
end
