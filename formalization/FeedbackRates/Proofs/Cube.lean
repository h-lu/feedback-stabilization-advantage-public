module

public import FeedbackRates.Proofs.RationalWords

/-!
# Encoding faces of the unit cube and missed contractions by signed rows

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LinearTest
open Eff Computable
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]

def cut (d : ℕ) (Q : ArrayQ) (i : ℕ) (c p : ℚ) : Row :=
  c :: tab d (fun j => p * entryQ Q i j)

def cube (d : ℕ) : Formula :=
  (List.range d).flatMap fun i =>
    [[cut d (idQ d) i 1 1], [cut d (idQ d) i 1 (-1)]]

def outside (d : ℕ) (Q : ArrayQ) (c : ℚ) : System :=
  (List.range d).flatMap fun i => [cut d Q i (-c) 1, cut d Q i (-c) (-1)]

def front (d : ℕ) (x : ℕ → ℝ) : Vec d := fun i => x i

def realizes (d : ℕ) (Q : ArrayQ) (P : Mat d) :=
  ∀ (i j : Fin d), (entryQ Q i j : ℝ) = P i j

theorem unit_realizes (d : ℕ) : realizes d (idQ d) 1 := by
  intro i j
  simp [idQ,entry_array i.isLt j.isLt,Matrix.one_apply,Fin.val_inj,apply_ite Rat.cast]

theorem val_cut {Q : ArrayQ} {P : Mat d} (e : realizes d Q P) (i : Fin d)
    (c p : ℚ) (x : ℕ → ℝ) :
    val d (cut d Q i c p) x = (c:ℝ) + p * P.mulVec (front d x) i := by
  rw [val,← Fin.sum_univ_eq_sum_range,Matrix.mulVec,dotProduct,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by
    simp only [rate,atQ,cut,List.getElem?_cons_succ,lookup j.isLt,Rat.cast_mul,e i j,mul_assoc,front]

theorem cube_iff (d : ℕ) (x : ℕ → ℝ) :
    holds d (cube d) x ↔ ‖front d x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [holds,cube,List.forall_mem_flatMap,List.forall_mem_cons,
    List.mem_singleton,exists_eq_left,forall_eq,List.mem_range]
  have eq (i : Fin d) :
      (0 ≤ val d (cut d (idQ d) i 1 1) x ∧ 0 ≤ val d (cut d (idQ d) i 1 (-1)) x) ↔
        ‖front d x i‖ ≤ 1 := by
    rw [val_cut (unit_realizes d) i,val_cut (unit_realizes d) i,Matrix.one_mulVec,
      Real.norm_eq_abs,abs_le]
    push_cast
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  exact ⟨fun h i => (eq i).mp (h i i.isLt),fun h i hi => (eq ⟨i,hi⟩).mpr (h _)⟩

theorem outside_iff {Q : ArrayQ} {P : Mat d} (e : realizes d Q P) {c : ℚ}
    (hc : 0 < c) (x : ℕ → ℝ) :
    (∃ r ∈ outside d Q c, 0 ≤ val d r x) ↔ c ≤ ‖P.mulVec (front d x)‖ := by
  have a : (0:ℝ) < c := by exact_mod_cast hc
  rw [← not_lt,pi_norm_lt_iff a]
  push Not
  have eq (i : Fin d) : (∃ r ∈ [cut d Q i (-c) 1,cut d Q i (-c) (-1)],
      0 ≤ val d r x) ↔ (c:ℝ) ≤ ‖P.mulVec (front d x) i‖ := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left,
      val_cut e i,Real.norm_eq_abs,abs_eq_max_neg,le_max_iff]
    push_cast
    constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    right; linarith
  constructor
  · rintro ⟨r,h,v⟩
    obtain ⟨i,hi,hr⟩ := List.mem_flatMap.mp h
    exact ⟨_,(eq ⟨i,List.mem_range.mp hi⟩).mp ⟨_,hr,v⟩⟩
  rintro ⟨i,h⟩
  obtain ⟨r,b,v⟩ := (eq i).mpr h
  exact ⟨r,List.mem_flatMap.mpr ⟨_,List.mem_range.mpr i.isLt,b⟩,v⟩


def sphere (d : ℕ) := cube d ++ [outside d (idQ d) 1]

theorem sphere_iff (d : ℕ) (x : ℕ → ℝ) :
    holds d (sphere d) x ↔ ‖front d x‖ = 1 := by
  rw [sphere,holds_join,cube_iff]
  have b : holds d [outside d (idQ d) 1] x ↔ 1 ≤ ‖front d x‖ := by
    simpa [holds] using outside_iff (unit_realizes d) (c := 1) zero_lt_one x
  rw [b,le_antisymm_iff]

@[fun_prop] theorem ccut {n i : X → ℕ} {Q : X → ArrayQ} {c p : X → ℚ}
    (hn : Computable n) (hQ : Computable Q) (hi : Computable i)
    (hc : Computable c) (hp : Computable p) :
    Computable fun x => cut (n x) (Q x) (i x) (c x) (p x) :=
  Eff.cons hc (table hn (qMul (hp.comp fst) (centryQ (hQ.comp fst) (hi.comp fst) snd)))

@[fun_prop] theorem ccube : Computable cube := by
  unfold cube
  apply Eff.flatMap (listRange Computable.id)
  have a (t : ℚ) := ccut (fst (α := ℕ) (β := ℕ)) (cidQ.comp fst) snd (const 1) (const t)
  exact Eff.cons (Eff.cons (a 1) (const []))
    (Eff.cons (Eff.cons (a (-1)) (const [])) (const []))

@[fun_prop] theorem coutside {n : X → ℕ} {Q : X → ArrayQ} {c : X → ℚ}
    (hn : Computable n) (hQ : Computable Q) (hc : Computable c) :
    Computable fun x => outside (n x) (Q x) (c x) := by
  unfold outside
  apply Eff.flatMap (listRange hn)
  have a (t : ℚ) := ccut (hn.comp (fst (β := ℕ))) (hQ.comp fst) snd (qNeg (hc.comp fst)) (const t)
  exact Eff.cons (a 1) (Eff.cons (a (-1)) (const []))

@[fun_prop] theorem csphere : Computable sphere := by
  unfold sphere
  exact Eff.append ccube (Eff.cons (coutside Computable.id cidQ (const 1)) (const []))

end LinearTest
end FeedbackProof
end
