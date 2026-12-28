module

public import FeedbackRates.Proofs.AlgebraicCuts
public import FeedbackRates.Proofs.PenaltySearch
public import FeedbackRates.Proofs.EffectiveNames

/-!
# Reading algebraic rows and arbitrary precision programs on the input promise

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

def rowAt (z : CostInput) (n : ℕ) := z[n]?.getD ([],0)
def rootAt (z : CostInput) (n : ℕ) (j l : Fin 2) :=
  ((rowAt z n).1[2*j.val+l.val]?).getD ([],0,0)

def fromRows (z : CostInput) (n : ℕ) : Mat 2 :=
  if n < z.length then Matrix.of fun j l => sInf (isolated (rootAt z n j l)) else 0

theorem row_eq (z : CostInput) (n : Fin z.length) : rowAt z n = z.get n := by
  simp [rowAt,n.isLt]

theorem letters_rows (z : CostInput) : letters z.length (fromRows z) = algPairOfRows z := by
  ext i j l
  simp [letters,fromRows,i.isLt,algPairOfRows,rootAt,row_eq]

theorem root_ok {z : CostInput} (h : algebraicData z)
    {n : ℕ} (b : n < z.length) (j l : Fin 2) : RootCut.unique (rootAt z n j l) := by
  have m : rowAt z n ∈ z := by simp [rowAt,b]
  obtain ⟨e,u⟩ := h.2 _ m
  have a : 2*j.val + l.val < (rowAt z n).1.length := by omega
  unfold rootAt
  rw [List.getElem?_eq_getElem a,Option.getD_some]
  exact u _ (List.getElem_mem a)

theorem rows_ok : LettersOK algebraicData fromRows := by
  intro j l
  apply Both.split (natLt snd (len fst))
  · have a : Computable (fun x : CostInput × ℕ => rootAt x.1 x.2 j l) := by
      unfold rootAt rowAt; fun_prop
    exact (RootCut.algebraic.comp (R := fun x : CostInput × ℕ => algebraicData x.1 ∧
        x.2 < x.1.length) a (fun _ b => root_ok b.1 b.2 j l)).congr
      (fun _ => id) (fun _ b => by simp [fromRows,b.2])
  exact Both.zero.congr (fun _ => id) (fun _ b => by simp [fromRows,b.2])

def realFrom (e : ℕ) := sInf {a | accurate (run e) a}

theorem realFrom_eq {e : ℕ} {t : ℝ} (h : accurate (run e) t) : realFrom e = t := by
  have b : {a | accurate (run e) a} = {t} :=
    Set.ext fun _ => ⟨fun a => accurate.unique a h,fun a => by rwa [Set.mem_singleton_iff.mp a]⟩
  simp [realFrom,b]

def priceAt (z : CostInput) (n : ℕ) :=
  if n < z.length then realFrom (rowAt z n).2 else 0

theorem price_eq {z : CostInput} {c : Vec z.length} (h : supplies z c) :
    prices z.length (priceAt z) = c := by
  ext i
  simp only [prices,priceAt,ite_eq_left i.isLt,row_eq]
  exact realFrom_eq (h i)

theorem price_ok : CostsOK (fun z : CostInput => ∃ c, supplies z c) priceAt := by
  apply Both.split (natLt snd (len fst))
  · apply Both.of_approx
    have b : Partrec (fun x : (CostInput × ℕ) × ℕ => run (rowAt x.1.1 x.1.2).2 x.2) := by
      apply run_part.comp _ snd
      unfold rowAt; fun_prop
    refine ⟨_,b,fun ⟨z,n⟩ ⟨⟨c,h⟩,l⟩ j => ?_⟩
    let i : Fin z.length := ⟨n,l⟩
    have a : priceAt z n = c i := congrFun (price_eq h) i
    change ∃ t ∈ run (rowAt z i).2 j, |(rat t:ℝ) - priceAt z n| ≤ _
    rw [a,row_eq]
    exact h i j
  exact Both.zero.congr (fun _ => id) (fun _ b => by simp [priceAt,b.2])

def algD (z : CostInput) := algebraicData z ∧ unimod (algPairOfRows z) ∧ F (algPairOfRows z) < 1
def algValue (z : CostInput) := (H (algPairOfRows z) (prices z.length (priceAt z))).toReal

theorem value_eq {z : CostInput} (h : algD z) :
    H (algPairOfRows z) (prices z.length (priceAt z)) = ↑(algValue z) := by
  let : NeZero z.length := ⟨h.1.1.ne'⟩
  obtain ⟨a,e⟩ := H_finite h.2.1 h.2.2 (prices z.length (priceAt z))
  simp [algValue,e]

theorem alg_upper : Upper (fun z : CostInput => algD z ∧ ∃ c, supplies z c) algValue := by
  let D (x : CostInput × ℚ) := algD x.1 ∧ ∃ c, supplies x.1 c
  have g := semi_H (D := D) (len fst) (rows_ok.comp fst (fun _ h => h.1.1))
    (price_ok.comp fst (fun _ h => h.2)) (rational_both snd) (fun _ h => h.1.1.1)
    (fun _ h => by rw [letters_rows]; exact h.1.2.1)
    (fun _ h => by rw [letters_rows]; exact h.1.2.2)
  exact g.iff fun _ h => by rw [letters_rows,value_eq h.1,EReal.coe_lt_coe_iff]

end Cut
end FeedbackProof
end
