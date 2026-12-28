module

public import FeedbackRates.Proofs.RowTests

/-!
# Semideciding strict gain on the full input promise and on the common-scalar subfamily

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable Plane
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

def ready (x : BlockInput) := blockData x ∧ F (normal (plane x.1)) < 1

theorem prepared {x : BlockInput} (h : ready x) : contracted x.1 := ⟨h.1.1,h.2⟩

def scalarRow (x : BlockInput) (j : ℕ) (i : Fin 2) :=
  let w := x.2[j]?.getD (0,0)
  if i = 0 then rat w.1 else rat w.2

theorem read_extra (x : BlockInput) (j : Fin x.2.length) (i : Fin 2) :
    (scalarRow x j i : ℝ) = extras x i j := by
  simp [scalarRow,extras,j.isLt,apply_ite Rat.cast]

theorem both_extra (i : Fin 2) : Both (fun y : BlockInput × ℕ => ready y.1 ∧ y.2 < y.1.2.length)
    (fun y => log (scalarRow y.1 y.2 i)) := by
  have c : Computable fun y : BlockInput × ℕ => scalarRow y.1 y.2 i := by
    fin_cases i <;> simp [scalarRow] <;> fun_prop
  apply (rational_both c).logarithm
  intro y h
  exact (read_extra y.1 ⟨y.2,h.2⟩ i).symm ▸ h.1.1.2.2 i ⟨y.2,h.2⟩

def rows (p : Input → ℝ) (x : BlockInput) (j : ℕ) :=
  rowScore (plane x.1) (extras x) (p x.1) j

def scalarSide (x : BlockInput × ℕ) := ready x.1 ∧ x.2 < x.1.2.length

theorem holds_scalar {p : Input → ℝ} (c : Both contracted p) :
    Both scalarSide (fun y => avg (fun i => log (scalarRow y.1 y.2 i)) (p y.1.1)) :=
  both_avg (D := scalarSide) (p := fun y => p y.1.1)
    (c := fun (x : BlockInput × ℕ) i => log (scalarRow x.1 x.2 i))
    (c.comp (f := fun x : BlockInput × ℕ => x.1.1) (by fun_prop) (fun _ b => prepared b.1))
    (fun i => both_extra i)

theorem scalar_row_eq (p : Input → ℝ) (x : BlockInput) (j : Fin x.2.length) :
    avg (fun i => log (scalarRow x j i)) (p x.1) = rows p x j := by
  rw [rows,row_extra]
  simp only [← read_extra]

theorem holds_plane {p : Input → ℝ} (c : Both contracted p) :
    Both (fun y : BlockInput × ℕ => ready y.1) (fun y => avg (costs (plane y.1.1)) (p y.1.1)) :=
  (both_avg (c := fun z => costs (plane z)) c (costs_both Computable.id
    (fun _ b => b.1.2))).comp (f := fun x : BlockInput × ℕ => x.1.1) (by fun_prop) (fun _ => prepared)

theorem rows_effective {p : Input → ℝ} (c : Both contracted p) : CostsOK ready (rows p) := by
  unfold CostsOK
  apply Both.split (q := fun y : BlockInput × ℕ => y.2 < y.1.2.length) (by fun_prop)
  · exact (holds_scalar c).congr (fun _ => id) (fun x b => scalar_row_eq p x.1 ⟨x.2,b.2⟩)
  exact (holds_plane c).congr (fun _ b => b.1)
    (fun x b => (row_vertex (plane x.1.1) (extras x.1) (p x.1.1) (not_lt.mp b.2)).symm)

def comparison (x : BlockInput) :=
  ∃ q : ℚ, low x.2.length (rows lo x) (rows hi x) q ∧
    high (x.2.length+1) (rows lo x) (rows hi x) q ∧
    (vertexCost x.1 < q ∨ planeStrict x.1)

theorem compare_blocks (h : computesLeft) : Semi ready comparison := by
  unfold comparison
  apply semi_Q
  have a := (rows_effective (both_lo h)).comp (R := fun y : BlockInput × ℚ => ready y.1) fst (fun _ => id)
  have b := (rows_effective (both_hi h)).comp (R := fun y : BlockInput × ℚ => ready y.1) fst (fun _ => id)
  apply (semi_low (len (snd.comp fst)) a b (rational_both snd)).and
  apply (semi_high (natSucc (len (snd.comp fst))) a b (rational_both snd)).and
  exact ((both_vertex h).2.atQ (fst.comp fst) (fun _ => prepared) snd).or
    ((strict_on h).comp (fst.comp fst) (fun _ => prepared))

theorem all_blocks (h : computesLeft) : Semi blockData blockStrict := by
  have c := plane_contract (D := blockData) fst (fun _ b => b.1.2)
  apply (c.guarded (compare_blocks h)).iff
  intro x d
  have p := prove_splitTest _ d.2.1 _ _ d.1.2 d.2.2
  rcases lt_or_ge (F (normal (plane x.1))) 1 with f|f
  · obtain ⟨a,b,v,u,e,h,g,r,_⟩ := p.2 f
    obtain ⟨i,j⟩ := identify e
    unfold comparison rows vertexCost blockStrict planeStrict
    rw [and_iff_right f,i,j,split_rational d.2.1 h g]
    exact r.symm
  exact iff_of_false (fun a => f.not_gt a.1) (fun b => LT.lt.ne b (p.1 f))

theorem to_common (h : Semi blockData blockStrict) : Semi commonData blockStrict :=
  h.congr (fun _ b => b.1) (fun _ _ => Iff.rfl)

end Cut
open Cut

theorem prove_cuts :
  (computesLeft ↔ onDomain REPred blockData blockStrict) ∧
  (computesLeft ↔ onDomain REPred commonData blockStrict) ∧
  ((computesLeft ∨ onDomain REPred blockData blockStrict ∨ onDomain REPred commonData blockStrict) →
    onDomain REPred (pairData 2) planeStrict) := by
  have a : computesLeft ↔ onDomain REPred blockData blockStrict :=
    ⟨all_blocks,fun h => recover (to_common h)⟩
  have b : computesLeft ↔ onDomain REPred commonData blockStrict :=
    ⟨fun h => to_common (all_blocks h),recover⟩
  exact ⟨a,b,fun h => plane_semidecision (h.elim id (fun k => k.elim a.mpr b.mpr))⟩

end FeedbackProof
end
