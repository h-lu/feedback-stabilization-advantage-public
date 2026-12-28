module

public import FeedbackRates.Proofs.LogTrial
public import FeedbackRates.Proofs.ExactBasis
public import FeedbackRates.Proofs.MakeQuery

/-!
# Compiling all scalar conditions in a selected order

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogTest
open Real (log)
open Eff Computable
variable {A B : Family 2 2} {P Q : Mat 2} {r : Fin 2 → Vec k}
  {X Y : Type} [Primcodable X] [Primcodable Y]

def scalar (i : Fin 2) (t : ℕ × ℕ) : ℝ :=
  (rat (if i = 0 then t.1 else t.2) : ℝ)

def u (A : Family 2 2) := |A 0 0 0 / A 0 1 1|
def v (A : Family 2 2) := |A 1 1 1 / A 1 0 0|
def w (A : Family 2 2) (i : Fin 2) (s : ℝ) := |A i 1 1| / s

theorem row_queries (σ : Equiv.Perm (Fin 2)) :
    ∃ f : Input × (ℕ × ℕ) → Query, Computable f ∧
      ∀ z t, regular (ordered σ z) → upper (ordered σ z) → crossTest (ordered σ z) →
        (∀ i, 0 < scalar i t) →
        let C := ordered σ z
        queryData (f (z,t)) ∧ (lessLog (f (z,t)) ↔
          0 < lhs (u C) (v C) (w C 0 (scalar (σ 0) t)) (w C 1 (scalar (σ 1) t))) := by
  let T (x : Input × (ℕ × ℕ)) := ordered σ x.1
  have a : ∀ i, Entries (fun x => T x i) := exact_ordered σ fst
  have r (i : Fin 2) : Exact (fun x : Input × (ℕ × ℕ) => scalar i x.2) := by
    unfold scalar
    apply Exact.rat
    fun_prop
  have e (i : Fin 2) : Exact (fun x => w (T x) i (scalar (σ i) x.2)) :=
    (a i 1 1).abs.div (r _)
  obtain ⟨x,cx,hx⟩ := show Exact (fun t => u (T t)) from ((a 0 0 0).div (a 0 1 1)).abs
  obtain ⟨y,cy,hy⟩ := show Exact (fun t => v (T t)) from ((a 1 1 1).div (a 1 0 0)).abs
  obtain ⟨b,cb,hb⟩ := e 0
  obtain ⟨c,cc,hc⟩ := e 1
  refine ⟨_,make_comp cx cy cb cc,fun z t g s f p => ?_⟩
  have q (i : Fin 2) : 0 < w (ordered σ z) i (scalar (σ i) t) :=
    div_pos (Tri.abs_pos' g s _ _) (p _)
  have j : 1 < v (ordered σ z) := by
    rw [v,abs_div,one_lt_div (Tri.abs_pos' g s _ _)]
    exact Line.low f.1
  have h := make_ok (x := x (z,t)) (y := y (z,t)) (a := b (z,t)) (b := c (z,t))
    (by rw [hx]; exact Line.slope_high g s f.1) (by rw [hy]; exact j)
    (by rw [hb]; exact q _) (by rw [hc]; exact q _)
  rw [hx,hy,hb,hc] at h
  exact h

theorem list_queries (σ : Equiv.Perm (Fin 2)) :
    ∃ f : BlockInput → List Query, Computable f ∧
      ∀ x, lineData x → crossTest (ordered σ x.1) →
        (f x).length ≤ x.2.length ∧ (∀ q ∈ f x, queryData q) ∧
          (blockStrict x ↔ ∀ q ∈ f x, lessLog q) := by
  obtain ⟨r,c,h⟩ := row_queries σ
  let f (x : BlockInput) := x.2.map fun t => r (x.1,t)
  have cf : Computable f := Eff.map snd (c.comp ((fst.comp fst).pair snd))
  refine ⟨f,cf,fun x s t => ?_⟩
  have a := s.1.1.2
  have g := reg a
  have n : ¬ Commute (plane x.1 0) (plane x.1 1) := by
    intro p
    apply t.2.1
    unfold ordered
    rw [commutes p]
    exact perm_comm p _ _
  have p := upper_tri n s.2
  have q (j : Fin x.2.length) (i : Fin 2) : scalar i (x.2.get j) = extras x i j := by
    unfold scalar extras
    split <;> rfl
  have e (j : Fin x.2.length) := h x.1 (x.2.get j) (Line.rep_reg g σ) (Line.rep_tri p σ)
    t (fun i => by rw [q]; exact s.1.2.2 i j)
  refine ⟨by simp [f],?_,?_⟩
  · intro b v
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp v
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp u
    exact (e j).1
  have z : blockStrict x ↔ scalarTest (ordered σ x.1) (extras x ∘ σ) := by
    rw [blockStrict,block a s.2 s.1.2.1 s.1.2.2]
    exact ⟨fun ⟨τ,b,r⟩ => unique b t ▸ r,fun b => ⟨σ,t,b⟩⟩
  rw [z]
  have u (j : Fin x.2.length) := (e j).2
  simp only [q] at u
  constructor
  · intro b l r
    obtain ⟨y,v,rfl⟩ := List.mem_map.mp r
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp v
    exact (u j).mpr (b j)
  exact fun b j => (u j).mp (b _ (List.mem_map_of_mem (List.get_mem _ j)))

end LogTest
end FeedbackProof
end
