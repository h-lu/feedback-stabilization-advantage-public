module

public import FeedbackRates.Proofs.GlobalJetInterpolation

/-!
# Three integer parameters suffice for all choices of branch lifts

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

variable [Fintype κ] {V : Matrix κ ι ℂ} {o : κ → ℕ}
open Spectrum.Cluster (square left_rank)
open Patch (linear Cell coordinate cone)

def form (w : ι → Cell) (u : ι → ℤ) (x y z : ℂ) (i : ι) :=
  w i 0 + w i 1*x + (w i 2 + w i 3*x)*y + u i*z

def test (w : ι → Cell) (u : ι → ℤ) (x y z : ℕ) (i : ι) : ℤ :=
  w i 0 + w i 1*(x:ℤ) + (w i 2 + w i 3*(x:ℤ))*y + u i*z

theorem sample_form (V : Matrix κ ι ℂ) (h : ∀ j, o j ≤ J)
    (w : ι → Cell) (u : ι → ℤ) (s t v : ℂ) :
    ∃ x y z : ℕ, x ≤ Fintype.card ι * J ∧ y ≤ Fintype.card ι * J ∧ z ≤ Fintype.card ι * J ∧
      (moments (form w u s t v) V o).rank ≤
      (moments (fun i => (test w u x y z i:ℂ)) V o).rank := by
  obtain ⟨z,bz,rz⟩ := affine_sample V h
    (fun i => w i 0+w i 1*s+(w i 2+w i 3*s)*t) (fun i => u i) v
  obtain ⟨y,by',ry⟩ := affine_sample V h
    (fun i => w i 0+w i 1*s+(u i:ℂ)*z) (fun i => w i 2+w i 3*s) t
  obtain ⟨x,bx,rx⟩ := affine_sample V h
    (fun i => w i 0+(w i 2:ℂ)*y+(u i:ℂ)*z) (fun i => w i 1+(w i 3:ℂ)*y) s
  have e1 (a : ℂ) : (fun i => w i 0+w i 1*s+(u i:ℂ)*z+(w i 2+w i 3*s)*a) =
      form w u s a z := by funext; unfold form; ring
  have e2 (a : ℂ) : (fun i => w i 0+(w i 2:ℂ)*y+(u i:ℂ)*z+(w i 1+(w i 3:ℂ)*y)*a) =
      form w u a y z := by funext; unfold form; ring
  rw [e1,e1] at ry
  rw [e2,e2] at rx
  rw [← show (fun i => (test w u x y z i:ℂ)) = form w u x y z by
    funext; unfold test form; push_cast; rfl] at rx
  exact ⟨x,y,z,bx,by',bz,rz.trans (ry.trans rx)⟩

theorem cone_rank [NeZero b] (V : Matrix κ ι ℂ) (h : ∀ j, o j ≤ J)
    {f : Fin 4 → ℝ} (p : cone f) (n : f 0 ≠ 0) (w : ι → Cell) (u : ι → ℤ) :
    ∃ x y z : ℕ, x ≤ Fintype.card ι * J ∧ y ≤ Fintype.card ι * J ∧ z ≤ Fintype.card ι * J ∧
      (moments (fun i => branch b (coordinate f (w i)) (u i)) V o).rank ≤
      (moments (fun i => (test w u x y z i:ℂ)) V o).rank := by
  let s := f 1/f 0
  let t := f 2/f 0
  let v := Kummer.theta / b / (f 0:ℂ)
  obtain ⟨x,y,z,hx,hy,hz,r⟩ := sample_form V h w u s t v
  refine ⟨x,y,z,hx,hy,hz,le_trans ?_ r⟩
  have q (i) : branch b (coordinate f (w i)) (u i) = f 0 * form w u s t v i := by
    have n' : (f 0:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n
    have b' : (b:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne b)
    rw [branch,p.normal n]
    unfold form linear s t v
    push_cast
    field_simp
  refine le_of_eq_of_le (congrArg Matrix.rank ?_)
    (left_rank (fun a : Σ i, Fin (o i) => (f 0:ℂ)^a.2.val) _)
  ext ⟨a,k⟩ i
  simp only [moments,of_apply,q,mul_pow]
  ring

end LogMatrix.GlobalJet
end FeedbackProof
end
