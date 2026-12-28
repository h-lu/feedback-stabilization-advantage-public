module

public import FeedbackRates.Proofs.GlobalJetCone

/-!
# Returning the rank of an integral specialization to the original coefficients

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.GlobalJet
open Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

open Kummer (G)
open Kummer.Estimate (included conjugate)
variable {V : Matrix κ ι Kummer.A} {o : κ → ℕ}
variable {D A : ℕ} {P : ι → Kummer.A} {T E : ℕ} {S δ : ℝ}
variable [Fintype κ] [Fintype τ] {s : τ → G} {g : G}

theorem minor_transport (Z : Matrix κ ι Kummer.A) (g f : G) :
    (conjugate Z g).rank ≤ (conjugate Z f).rank := by
  obtain ⟨a,b,v⟩ := Spectrum.Cluster.square (conjugate Z g)
  have u (k : G) : included k (Z.submatrix a b).det =
    ((conjugate Z k).submatrix a b).det := Kummer.Estimate.at_det _ _
  have e : ((conjugate Z f).submatrix a b).det ≠ 0 := by
    rw [← u]
    apply (map_ne_zero_iff (included f) (included f).injective).mpr
    intro w
    apply v
    rw [← u,w,map_zero]
  have h := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr e)
  have l := (conjugate Z f).rank_submatrix_le a b
  rwa [rank_of_isUnit _ h,Fintype.card_fin] at l

theorem integer_moments (u : ι → ℤ) (V : Matrix κ ι Kummer.A) (o : κ → ℕ) (g : G) :
    (moments (fun i => (u i:ℂ)) (conjugate V g) o).rank ≤
    (moments (fun i => (u i:ℂ)) (conjugate V 1) o).rank := by
  let Z : Matrix (Σ a, Fin (o a)) ι Kummer.A :=
    .of fun ⟨a,j⟩ i => V a i * (u i:Kummer.A)^j.val
  have e (k : G) : moments (fun i => (u i:ℂ)) (conjugate V k) o = conjugate Z k := by
    ext ⟨a,j⟩ i
    simp [Z,moments,conjugate]
  rw [e,e]
  exact minor_transport _ _ _

open Patch (Cell)

def limits (w : ι → Cell) (u : ι → ℤ) (V : Matrix κ ι ℂ) (o : κ → ℕ) (J W : ℕ) :=
  ∀ x y z : ℕ, x ≤ Fintype.card ι * J → y ≤ Fintype.card ι * J → z ≤ Fintype.card ι * J →
    (moments (fun i => (test w u x y z i:ℂ)) V o).rank ≤ W

theorem rank_bound {ρ : Type} [Fintype ρ] [DecidableEq ρ] [NeZero b] {Q : Kummer.Shape ρ}
    {E : Fin 4 → ρ → ℕ} {f : ρ → ℝ} {w : ι → Cell} {u : ι → ℤ} {W : ℕ}
    (a : Kummer.Sheets.permits Q E) (p : ∀ i, 0 < f i) (q : Q.quad f = 0)
    (h : ∀ j, o j ≤ J) (l : limits w u (conjugate V 1) o J W) (g : G) :
    (moments (fun i => branch b (Kummer.Estimate.pairing b f (Kummer.Sheets.powers E (w i)))
      (u i)) (conjugate V g) o).rank ≤ W := by
  obtain ⟨t,y⟩ := Kummer.Sheets.substitute a p q
  have n : Kummer.Sheets.shrink (Kummer.Sheets.transform E f) b 0 ≠ 0 :=
    div_ne_zero y (Nat.cast_ne_zero.mpr (NeZero.ne b))
  obtain ⟨x,y,z,hx,hy,hz,r⟩ := cone_rank (b:=b) (conjugate V g) h
    (Kummer.Sheets.scale_cone t b) n w u
  simp_rw [Kummer.Phases.pull]
  exact r.trans ((integer_moments _ _ _ _).trans (l x y z hx hy hz))

end LogMatrix.GlobalJet
end FeedbackProof
end
