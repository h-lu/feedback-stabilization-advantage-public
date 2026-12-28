module

public import FeedbackRates.Proofs.TileScalar
public import FeedbackRates.Proofs.Coupling

/-!
# Putting the initial configuration into a boundary numeral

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

def seed := [2] ++ K.y e K.r
def number := numeral K.b (seed K e)
def accepts := tape K.x w ++ [2,0] = seed K e ++ tape (K.y 0) w

theorem cnumber : Computable (number K) :=
  cnumeral K.b (Eff.append (Computable.const _) K.comp)

theorem no_seed : 1 ∉ seed K e := by simp [seed,(K.fresh _).2.2]

theorem exclude (h : accepts K e w) : K.r ∉ w := by
  intro a
  have b := List.mem_append_left [2,0] ((K.top_mem w).mpr a)
  rw [show tape K.x w ++ [2,0] = _ from h] at b
  exact (List.mem_append.mp b).elim (no_seed K e) (K.no_bottom _ _)

theorem plain (h : K.r ∉ w) : tape (K.y e) w = tape (K.y 0) w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.mem_cons,not_or] at h
    simp [K.const _ (Ne.symm h.1),ih h.2]

theorem drop_initial (h : K.r ∉ w) :
    accepts K e w ↔ K.j :: K.r :: w ∈ K.sol e := by
  change _ ↔ history 2 0 K.x (K.y e) _
  simp [accepts,history,seed,K.xj,K.xr,K.yj,plain K e w h]

theorem exists_word (s : K.represents (fun e _ => halt e)) :
    halt e ↔ ∃ w, accepts K e w := by
  obtain ⟨f,b,_⟩ := s e
  constructor
  · intro p
    obtain ⟨w,h,_⟩ := b.surjOn (show (0:ℕ) ∈ {n : ℕ | halt e} from p)
    obtain ⟨v,rfl,t⟩ := K.form h
    exact ⟨v,(drop_initial K e v t).mpr h⟩
  rintro ⟨w,h⟩
  exact b.mapsTo ((drop_initial K e w (exclude K e w h)).mp h)

def leftNum := numeral K.b (tape K.x w ++ [2,0])
def rightNum := numeral K.b (seed K e ++ tape (K.y 0) w)

theorem same_iff : leftNum K w = rightNum K e w ↔ accepts K e w := by
  refine ⟨recover K.large ?_ ?_,congrArg (numeral K.b)⟩
  · simp [K.tfits,K.base,show 0 < K.b by have := K.base;omega]
  simp [seed,K.yfits,K.bfits,K.base]

theorem margin {a b : ℕ} (h : a ≠ b) : 1 ≤ ((a:ℝ)-b)^2 := by
  rcases lt_or_gt_of_ne h with l|l
  · have p : (a:ℝ) + 1 ≤ b := by exact_mod_cast l
    nlinarith [sq_nonneg ((a:ℝ)-b+1)]
  have p : (b:ℝ) + 1 ≤ a := by exact_mod_cast l
  nlinarith [sq_nonneg ((a:ℝ)-b-1)]

end Claus
end FeedbackProof
end
