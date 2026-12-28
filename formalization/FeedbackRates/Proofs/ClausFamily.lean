module

public import FeedbackRates.Proofs.ClausTiles
public import FeedbackRates.Proofs.ClausOrbit

/-!
# Positive triangular modes with reciprocal exterior diagonals

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Claus
open Hist Pivot
variable (K : Kit k) (e : ℕ) (w : Word k)

open Couple

abbrev alpha (k : ℕ) : Fin (k+2) := Fin.natAdd k 0
abbrev beta (k : ℕ) : Fin (k+2) := Fin.natAdd k 1
def ordinary (i : Fin k) := (p K i)⁻¹ • tiles K i
def assemble (z : Vec 6) : Family (k+2) 6 :=
  Fin.append (ordinary K) (duo (X (R K) (observe K)) (Y (R K) z))

variable {z : Vec 6}

@[simp] theorem as_left (z : Vec 6) (i : Fin k) :
    assemble K z (i.castAdd 2) = ordinary K i := Fin.append_left _ _ _
@[simp] theorem as_X (z : Vec 6) :
    assemble K z (alpha k) = X (R K) (observe K) := by
  rw [assemble,alpha,Fin.append_right]
  rfl
@[simp] theorem as_Y (z : Vec 6) :
    assemble K z (beta k) = Y (R K) z := by
  rw [assemble,beta,Fin.append_right]
  rfl

theorem cases3 {C : Fin (k+2) → Prop} (tile : ∀ i : Fin k, C (i.castAdd 2))
    (expand : C (alpha k)) (collapse : C (beta k)) (i : Fin (k+2)) : C i := by
  induction i using Fin.addCases with
  | left i => exact tile i
  | right i =>
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact expand
    exact collapse

theorem xp (i : Fin k) : 1 < p K i :=
  one_lt_pow₀ (big K) (List.length_pos_iff.mpr (K.data 0 i).1).ne'

theorem yp (i : Fin k) : 1 < q K i :=
  one_lt_pow₀ (big K) (List.length_pos_iff.mpr (K.data 0 i).2.1).ne'

@[simp] theorem ob : observe K 0 = 1 := by simp [observe,test]
@[simp] theorem inz : initial K e 5 = 1 := by simp [initial,vec]

theorem tile_upper : upper (tiles K) := by
  intro i j r h
  fin_cases j <;> fin_cases r <;> first | exact (by contradiction) | rfl

theorem triangular (z : Vec 6) : upper (assemble K z) := by
  intro i j l h
  induction i using cases3
  · rename_i i
    simp [ordinary,tile_upper K i _ _ h]
  · have m : j ≠ 0 := by omega
    simp [X,up,Matrix.vecMulVec,firstVec,axis,m,h.ne']
  have m : l ≠ 5 := by omega
  simp [Y,down,Matrix.vecMulVec,finalVec,axis,m,h.ne']

theorem xdiag (i : Fin 6) :
    X (R K) (observe K) i i = if i = 0 then R K else (R K)⁻¹ := by
  by_cases a : i = 0
  · simp [X,a,up,Matrix.vecMulVec]
    field_simp [(pos K).ne']
  simp [X,a,up,Matrix.vecMulVec,firstVec,axis]

theorem ydiag (q : z 5 = 1) (i : Fin 6) :
    Y (R K) z i i = if i = 5 then R K else (R K)⁻¹ := by
  by_cases a : i = 5
  · simp [Y,a,q,down,Matrix.vecMulVec]
  simp [Y,a,down,Matrix.vecMulVec,finalVec,axis]
  field_simp [(pos K).ne']

theorem diag_pos (qz : z 5 = 1) (i : Fin (k+2)) (j : Fin 6) :
    0 < assemble K z i j j := by
  have h := pos K
  induction i using cases3 with
  | expand => rw [as_X,xdiag]; split <;> positivity
  | collapse => rw [as_Y,ydiag K qz]; split <;> positivity
  | tile i =>
    have b := zero_lt_one.trans (xp K i)
    have a := zero_lt_one.trans (yp K i)
    fin_cases j <;> simp [ordinary,tiles,lift] <;> positivity

theorem good (qz : z 5 = 1) : positiveTri (assemble K z) := by
  refine ⟨triangular _ _,fun i => ?_,diag_pos K qz⟩
  rw [Matrix.det_of_isUpperTriangular (M := assemble K z i)
    (fun j r h => triangular K z i j r h)]
  exact (Finset.prod_pos (fun j _ => diag_pos K qz i j)).ne'


@[simp] theorem diag0 (i : Fin k) : ordinary K i 0 0 = p K i := by
  simp [ordinary,tiles,lift]
  field_simp [(zero_lt_one.trans (xp K i)).ne']

@[simp] theorem diag5 (i : Fin k) : ordinary K i 5 5 = (p K i)⁻¹ := by
  simp [ordinary,tiles,lift]

theorem ordinary_inj : Function.Injective (ordinary K) := by
  intro i j e
  have eq (l r : Fin 6) := congrArg (fun M : Mat 6 => M l r) e
  have a : p K i = p K j := by simpa using eq 0 0
  have b : (p K j)⁻¹ ≠ 0 := inv_ne_zero (zero_lt_one.trans (xp K j)).ne'
  have u := eq 2 5
  have g := eq 4 4
  have v := eq 4 5
  simp [ordinary,a,tiles,lift,mul_right_inj' b] at u g v
  apply K.inj 0
  exact Prod.ext (recover_pair K.large (K.xfits i) (K.xfits j) a u)
    (recover_pair K.large (K.yfits 0 i) (K.yfits 0 j) g v)

theorem tile_ne_X (i : Fin k) : ordinary K i ≠ X (R K) (observe K) := by
  intro e
  have h := congrArg (fun M : Mat 6 => M 2 2) e
  have f : ordinary K i 2 2 = 1 := by
    simp [ordinary,tiles,lift,(zero_lt_one.trans (xp K i)).ne']
  rw [f,xdiag,ite_eq_right (by decide)] at h
  exact (inv_lt_one_of_one_lt₀ (big K)).ne' h

theorem different (qz : z 5 = 1) : Function.Injective (assemble K z) := by
  have a (i : Fin k) : ordinary K i ≠ Y (R K) z := by
    intro e
    have h : ordinary K i 0 0 = Y (R K) z 0 0 := congrArg (fun M : Mat 6 => M 0 0) e
    rw [diag0,ydiag K qz,ite_eq_right (by decide)] at h
    exact ((inv_lt_one_of_one_lt₀ (big K)).trans (xp K i)).ne' h
  have b : X (R K) (observe K) ≠ Y (R K) z := by
    intro e
    have h : X (R K) (observe K) 0 0 = Y (R K) z 0 0 := congrArg (fun M : Mat 6 => M 0 0) e
    rw [xdiag,ite_eq_left rfl,ydiag K qz,ite_eq_right (by decide)] at h
    exact ((inv_lt_one_of_one_lt₀ (big K)).trans (big K)).ne' h
  intro i j
  induction i using cases3 <;> induction j using cases3 <;>
    simp [a,fun i => Ne.symm (a i),b,b.symm,tile_ne_X,fun i => Ne.symm (tile_ne_X K i),
      (ordinary_inj K).eq_iff]

end Claus
end FeedbackProof
end
