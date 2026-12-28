module

public import FeedbackRates.Proofs.HermiteBudget

/-!
# Choosing the multiplicity before the grid side length

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
namespace Hermite
open Real (exp log)
open Matrix
variable {ι κ : Type} {J K L N n m r i j k : ℕ} {x y s a b α β H B σ : ℝ}

open Spectrum Spectrum.Cluster Polynomial
variable {f : Frame r x} {P Q : Block r} {z t : ℂ} {D : ℕ}
variable {u v : Fin 2 → ℝ} {δ A U : ℝ}
variable {M Y V : ℝ} (h : Input f D u v z δ A H)

def stretch (m D n : ℕ) : ℝ := 512*(m:ℝ)^2*D*n+1

theorem enough (a : 1 ≤ A) (m D n : ℕ) :
    ∃ k : ℕ, 0 < k ∧ exp (stretch m D n)*A ≤ k := by
  obtain ⟨k,p⟩ := exists_nat_gt (exp (stretch m D n)*A)
  refine ⟨k,?_,p.le⟩
  exact Nat.cast_pos (α:=ℝ) |>.mp ((mul_pos (Real.exp_pos _) (zero_lt_one.trans_le a)).trans p)

theorem accurate (V : ℝ) (a : 1 ≤ A) (m D n : ℕ)
    (p : exp (stretch m D n)*A ≤ k) :
    ∀ᶠ N : ℕ in atTop,
    2*(↑(4*k:ℕ):ℝ)*(A*N+(↑(4*k:ℕ):ℝ)) + exp (stretch m D n)*(A*N^2) -
       stretch m D n*(↑(k*N*N:ℕ):ℝ) + (A*N^2+V) ≤
       3*A*N^2-1-accuracy m (2*(4*k)*D) (n*N*N) := by
  let L := 64*(m:ℝ)^2*(8*k*D)^2
  filter_upwards [eventually_room (8*k*A) (32*(k:ℝ)^2+V+1+L)] with N w
  have v := mul_le_mul_of_nonneg_right p (sq_nonneg (N:ℝ))
  unfold L at w
  unfold accuracy stretch at *
  push_cast
  linarith only [w,v,le_mul_of_one_le_left (sq_nonneg (N:ℝ)) a,sq_nonneg (N:ℝ)]

theorem obstruction (d : LinearIndependent ℚ u) (e : LinearIndependent ℚ v)
    (t : Transcendental ℚ x) (p : 0 < D) (h : Input f D u v z δ A H) : False := by
  obtain ⟨n,k⟩ := exists_nat_gt (4*A)
  have a := h.size
  have i : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (by linarith)
  obtain ⟨g,m,o⟩ := enough a (loss r) D n
  obtain ⟨M,_,b⟩ := h.exists_matrix (4*g)
  obtain ⟨V,_,y⟩ := clipping f z (4*g)
  have c := round_times t (show 0 < loss r by unfold loss; positivity)
    (show 0 < 2*(4*g)*D by positivity) i
  have l := (short_charge x M H (2*(4*g)*D) a).and
    ((small_score (4*g) r (2*(4*g)*D) a k.le).and
      ((rank_window m).and (accurate V a (loss r) D n o)))
  obtain ⟨N,w,l',s,⟨u',v'⟩,e'⟩ := (c.and_eventually l).exists
  obtain ⟨F,t',j⟩ := b N
  exact h.incompatible d e w t' j y (by unfold stretch; positivity)
    u' v' (by have : 0 < A := zero_lt_one.trans_le a; positivity) l' s e'
end Hermite
end LogMatrix
end FeedbackProof
end
