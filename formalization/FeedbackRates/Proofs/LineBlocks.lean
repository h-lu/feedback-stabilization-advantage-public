module

public import FeedbackRates.Proofs.SingletonFrequency

/-!
# Scalar tests at the unique critical frequency

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Line
open Real (exp log)
open Tri
variable {A : Family m 2} {B : Family 2 2} {P Q : Mat 2} {i j : Fin m}
  {p q x y t s u v : ℝ} {r : Fin 2 → Vec k}

def column (r : Fin 2 → Vec k) (p : ℝ) (j : Fin k) := avg (fun i => log (r i j)) p

theorem on_face {η : Weight k} (m : η ∈ face k) (B : Family 2 2)
    (r : Fin 2 → Vec k) (p : ℝ) :
    envelope B r p p η = ∑ j, η.2 j * column r p j := by
  simp only [envelope,m.2,zero_mul,zero_add,min_self,avg,scalarCost,column,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem tests_iff :
    (∀ η ∈ face k, envelope B r p p η < avg (costs B) p) ↔
      ∀ j, column r p j < avg (costs B) p := by
  constructor
  · intro f j
    have m : ((0,axis j):Weight k) ∈ face k := by
      refine ⟨?_,rfl⟩
      simp [simplex,axis,Pi.single_apply]
      intro i; split <;> simp
    have g := f _ m
    rw [on_face m] at g
    simpa [axis,Pi.single_apply] using g
  intro c η h
  have s : ∑ j, η.2 j = 1 := by simpa [h.2] using h.1.2.2
  have e : ∃ j, 0 < η.2 j := by
    by_contra! t
    have b := Finset.sum_nonpos (s := Finset.univ) (fun j _ => t j)
    rw [s] at b
    exact zero_lt_one.not_ge b
  obtain ⟨j,b⟩ := e
  rw [on_face h]
  calc
    _ < ∑ j, η.2 j * avg (costs B) p := by
      exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (c j).le (h.1.2.1 j))
        ⟨j,Finset.mem_univ _,mul_lt_mul_of_pos_left (c j) b⟩
    _ = _ := by rw [← Finset.sum_mul,s,one_mul]

theorem line_ineq (g : regular B) (h : upper B) (c : crossing B)
    (pr : ∀ i j, 0 < r i j) (e : line B 0 p = avg (costs B) p)
    (f : line B 1 p = avg (costs B) p) :
    scalarTest B r ↔ (∀ j, column r p j < avg (costs B) p) := by
  have a := diff g h p
  rw [e,f,sub_self] at a
  have z := xy_pos g h c
  have m := add_pos z.1 z.2
  have y : Y B = (X B + Y B) * (1-p) := by linarith
  have x : X B = (X B + Y B) * p := by linarith
  apply forall_congr'
  intro j
  have i (k : Fin 2) : log (|B k 1 1| / r k j) = log |B k 1 1| - log (r k j) :=
    Real.log_div (abs_pos' g h _ _).ne' (pr _ _).ne'
  change 0 < Y B * log (|B 0 1 1| / r 0 j) + X B * log (|B 1 1 1| / r 1 j) ↔ _
  rw [i,i,← f]
  have v :
      Y B * (log |B 0 1 1| - log (r 0 j)) + X B * (log |B 1 1 1| - log (r 1 j)) =
      (X B + Y B) * (line B 1 p - column r p j) := by
    unfold line column avg
    linear_combination (log |B 0 1 1| - log (r 0 j)) * y +
      (log |B 1 1 1| - log (r 1 j)) * x
  rw [v,mul_pos_iff_of_pos_left m,sub_pos]

theorem from_strict [NeZero k] (g : regular B) (h : upper B) (pr : ∀ i j, 0 < r i j)
    (l : F (extend B r) < L (extend B r)) :
    F B < L B ∧ (crossing B → scalarTest B r) := by
  have b : F (normal B) < 1 := by
    by_contra! e
    exact l.ne (Split.no_strict g pr e)
  obtain ⟨p,i,e,f⟩ := single g h b
  obtain ⟨u,v,z,s⟩ := Split.maxima B r p p
  obtain ⟨_,a,d⟩ := Split.necessary g pr i z s l
  have m : ∀ η ∈ face k, envelope B r p p η < u :=
    fun η n => (s.2 ⟨_,n,rfl⟩).trans_lt a
  have k' := leader z m
  refine ⟨d.resolve_left k'.not_lt,fun t => (line_ineq g h t pr e f).mpr (tests_iff.mp ?_)⟩
  rw [envelope_vertex] at k'
  rwa [k']

theorem with_scalars [NeZero k] (g : regular B) (h : upper B) (pr : ∀ i j, 0 < r i j)
    (c : crossTest B) (s : scalarTest B r) : F (extend B r) < L (extend B r) := by
  have f := suffices_cross g h c
  have b : F (normal B) < 1 := (Plane.exists_strict (Plane.normal_unit g)).mp
    ⟨costs B,by simpa using f⟩
  obtain ⟨p,i,e,d⟩ := single g h b
  obtain ⟨u,_,z,_⟩ := Split.maxima B r p p
  apply Split.sufficient g pr i b z _ (Or.inr f)
  have m := z.2 ⟨_,Split.vertex_mem _,rfl⟩
  rw [envelope_vertex] at m
  exact fun η n => (tests_iff.mpr ((line_ineq g h c.1 pr e d).mp s) η n).trans_le m

end Line
end FeedbackProof
end
