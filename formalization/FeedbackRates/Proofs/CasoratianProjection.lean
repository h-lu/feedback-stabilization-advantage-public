module

public import FeedbackRates.Proofs.CasoratianLimit

/-!
# Projecting the moment rank to a finite set of integer parameters

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix.Casoratian
open Matrix Polynomial
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} [Fintype ι] {N J K M L n b : ℕ} {B H Y σ : ℝ}
variable {p : ι → ℂ} {P : ι → ℂ[X]}

variable {V : Matrix κ ι ℂ} {o : κ → ℕ}
variable {F : ℕ → ℂ[X]} {c : ι × Fin L → ℂ}
variable {t : ι → ℝ} {E : ℕ}
variable {A D : ℕ} {S R : ℝ}
variable [Fintype κ] {T : ℕ} {δ : ℝ}

open Spectrum.Cluster (square left_rank)
open Patch (linear Cell coordinate cone)

theorem minor_degree [DecidableEq ι] (Z : Matrix ι ι ℂ[X])
    (h : ∀ i j, (Z i j).natDegree ≤ J) :
    Z.det.natDegree ≤ Fintype.card ι * J := by
  rw [det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  exact (natDegree_prod_le _ _).trans (by simpa using
    (Finset.sum_le_card_nsmul (Finset.univ : Finset ι)
      (fun i => (Z (σ i) i).natDegree) J (fun _ _ => h _ _)))

theorem specialize (Z : Matrix κ ι ℂ[X]) (h : ∀ i j, (Z i j).natDegree ≤ J)
    (W : ℝ → Matrix κ ι ℂ) (e : ∀ z, W z = Z.map (evalRingHom (z:ℂ))) (x : ℝ) :
    ∃ n : ℕ, n ≤ Fintype.card ι * J ∧ (W x).rank ≤ (W n).rank := by
  obtain ⟨i,j,p⟩ := square (W x)
  let F := (Z.submatrix i j).det
  have w (y : ℝ) : F.eval (y:ℂ) = ((W y).submatrix i j).det := by
    rw [e y]
    exact RingHom.map_det (evalRingHom (y:ℂ)) (Z.submatrix i j)
  have u : F ≠ 0 := by
    intro eq
    apply p
    rw [← w,eq,eval_zero]
  let L := Fintype.card ι * J
  have a : ∃ y : Fin (L+1), F.eval (y.val:ℂ) ≠ 0 := by
    by_contra! c
    apply u
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      ((Nat.cast_injective (R:=ℂ)).comp (Fin.val_injective (n:=L+1))) c
    rw [Fintype.card_fin]
    refine Nat.lt_succ_of_le ((minor_degree (Z.submatrix i j) (J:=J)
      (fun _ _ => h _ _)).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (W x).rank_le_card_width
  obtain ⟨n,g⟩ := a
  rw [← Complex.ofReal_natCast,w] at g
  have f := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr g)
  have l := (W n.val).rank_submatrix_le i j
  rw [rank_of_isUnit _ f,Fintype.card_fin] at l
  exact ⟨n.val,Nat.le_of_lt_succ n.isLt,l⟩

theorem affine_sample (V : Matrix κ ι ℂ) (h : ∀ u, o u ≤ J) (a b : ι → ℝ) (x : ℝ) :
    ∃ n : ℕ, n ≤ Fintype.card ι * J ∧
      (moments (fun i => a i+b i*x) V o).rank ≤
      (moments (fun i => a i+b i*n) V o).rank := by
  let Z : Matrix (Σ u, Fin (o u)) ι ℂ[X] := .of fun ⟨u,k⟩ i =>
    C (V u i) * (C (a i:ℂ) + C (b i:ℂ) * X)^k.val
  apply specialize Z _ (fun z => moments (fun i => a i+b i*z) V o)
  · intro z
    ext ⟨u,k⟩ i
    simp [Z,moments]
  rintro ⟨u,k⟩ i
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_pow]
  have y : (C (a i:ℂ)+C (b i:ℂ)*X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X.le))
  exact (Nat.mul_le_mul_left _ y).trans (by rw [mul_one]; exact k.isLt.le.trans (h u))


theorem cone_samples (V : Matrix κ ι ℂ) (h : ∀ u, o u ≤ J) {f : Fin 4 → ℝ}
    (p : cone f) (u : f 0 ≠ 0) (w : ι → Cell) :
    ∃ x y : ℕ, x ≤ Fintype.card ι * J ∧ y ≤ Fintype.card ι * J ∧
      (moments (coordinate f ∘ w) V o).rank ≤
      (moments (fun i => linear (w i) x y) V o).rank := by
  let s := f 1/f 0
  let z := f 2/f 0
  have r : (moments (coordinate f ∘ w) V o).rank ≤
      (moments (fun i => linear (w i) s z) V o).rank := by
    refine le_of_eq_of_le (congrArg Matrix.rank ?_)
      (left_rank (fun a : Σ i, Fin (o i) => (f 0:ℂ)^a.2.val) _)
    ext ⟨a,k⟩ i
    simp only [moments,of_apply,Function.comp_apply,p.normal u,Complex.ofReal_mul,mul_pow,s,z]
    ring
  obtain ⟨y,a,b⟩ := affine_sample V h (fun i => w i 0+w i 1*s)
    (fun i => w i 2+w i 3*s) z
  obtain ⟨x,c,d⟩ := affine_sample V h (fun i => w i 0+(w i 2:ℝ)*y)
    (fun i => w i 1+(w i 3:ℝ)*y) s
  have q (v : ℝ) : (fun i => w i 0+(w i 2:ℝ)*y+(w i 1+(w i 3:ℝ)*y)*v) =
      (fun i => linear (w i) v y) := by funext i; unfold linear; ring
  rw [q,q] at d
  exact ⟨x,y,c,a,r.trans (b.trans d)⟩

end LogMatrix.Casoratian
end FeedbackProof
end
