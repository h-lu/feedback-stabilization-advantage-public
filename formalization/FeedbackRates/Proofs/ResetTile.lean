module

public import FeedbackRates.Proofs.DigitWords

/-!
# Resetting the second string at the unique initial tile

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Hist

namespace Kit
variable (K : Kit k)

variable {e : ℕ} {w : Word k}

theorem large : 1 < K.b := lt_trans (by decide) K.base

theorem xfits (i : Fin k) : Fits K.b (K.x i) :=
  (fits_append.mp (K.data 0 i).2.2).1

theorem yfits (e : ℕ) (i : Fin k) : Fits K.b (K.y e i) :=
  (fits_append.mp (K.data e i).2.2).2

theorem tfits (w : Word k) : Fits K.b (tape K.x w) := by
  induction w <;> simp [K.xfits, *]

theorem bfits (e : ℕ) (w : Word k) : Fits K.b (tape (K.y e) w) := by
  induction w <;> simp [K.yfits, *]

theorem no_bottom (e : ℕ) (w : Word k) : 1 ∉ tape (K.y e) w := by
  induction w with
  | nil => simp
  | cons i w ih => simp [ih,(K.fresh i).2.2]

theorem top_mem (w : Word k) : 1 ∈ tape K.x w ↔ K.r ∈ w := by
  rw [tape_flat,List.mem_flatMap]
  constructor
  · rintro ⟨i,hi,a⟩
    rwa [← (K.fresh i).2.1 a]
  exact fun h => ⟨_,h,by simp [K.xr]⟩

theorem first_of_append {p t v : List ℕ} {a : ℕ} (n : p ≠ [])
    (h : p ++ t = a :: v) : a ∈ p := by
  cases p with
  | nil => contradiction
  | cons x xs => simp at h; simp [h.1]

theorem forced {z : List ℕ} (n : 1 ∉ z) (h : tape K.x w ++ [2,0] = 2 :: 1 :: z) :
    ∃ t, w = K.j :: K.r :: t ∧ K.r ∉ t := by
  cases w with
  | nil => simp at h
  | cons i w =>
    rw [tape_cons,List.append_assoc] at h
    have a := (K.fresh i).1 (first_of_append (K.data 0 i).1 h)
    subst i
    simp only [K.xj,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h
    cases w with
    | nil => simp at h
    | cons i w =>
      rw [tape_cons,List.append_assoc] at h
      have a := (K.fresh i).2.1 (first_of_append (K.data 0 i).1 h)
      subst i
      simp only [K.xr,List.cons_append,List.nil_append,List.cons.injEq,true_and] at h
      exact ⟨w,rfl,fun m => n (h ▸ List.mem_append_left _ ((K.top_mem w).mpr m))⟩

theorem form (h : w ∈ K.sol e) :
    ∃ t, w = K.j :: K.r :: t ∧ K.r ∉ t :=
  K.forced (K.no_bottom e w) h

def reset (e : ℕ) (w : Word k) : List ℕ :=
  w.foldl (fun s i => if i = K.r then [2,1,2] ++ K.y e i else s ++ K.y e i) [2,1]

@[simp] theorem reset_nil (e : ℕ) : K.reset e [] = [2,1] := rfl
theorem reset_last (e : ℕ) (w : Word k) (i : Fin k) :
    K.reset e (w ++ [i]) =
      if i = K.r then [2,1,2] ++ K.y e i else K.reset e w ++ K.y e i := by
  simp [reset]

theorem reset_shape (e : ℕ) (w : Word k) :
    ∃ u, K.reset e w = 2 :: 1 :: u ∧ 1 ∉ u ∧ Fits K.b u := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | append_singleton w i ih =>
    obtain ⟨u,p,g,f⟩ := ih
    rw [reset_last]
    split
    · exact ⟨2 :: K.y e i,rfl,by simp [(K.fresh i).2.2],by simp [K.base,K.yfits]⟩
    rw [p]
    exact ⟨u ++ K.y e i,rfl,by simp [(K.fresh i).2.2,g],by simp [f,K.yfits]⟩

theorem reset_fits (e : ℕ) (w : Word k) : Fits K.b (K.reset e w) := by
  obtain ⟨u,g,_,f⟩ := K.reset_shape e w
  simp [g,K.base,K.large,f]

theorem reset_normal (e : ℕ) (t : Word k) (n : K.r ∉ t) :
    K.reset e (K.j :: K.r :: t) = [2,1] ++ tape (K.y e) (K.j :: K.r :: t) := by
  induction t using List.reverseRecOn with
  | nil => simp [reset,K.yj]
  | append_singleton t i ih =>
    simp only [List.mem_append,List.mem_singleton,not_or] at n
    rw [show K.j :: K.r :: (t ++ [i]) = (K.j :: K.r :: t) ++ [i] by rfl,
      reset_last,ite_eq_right (Ne.symm n.2),ih n.1,tape_append]
    simp

theorem reset_iff (e : ℕ) (w : Word k) :
    tape K.x w ++ [2,0] = K.reset e w ↔ w ∈ K.sol e := by
  constructor
  · intro h
    obtain ⟨u,g,n,_⟩ := K.reset_shape e w
    obtain ⟨t,rfl,a⟩ := K.forced n (h.trans g)
    exact h.trans (K.reset_normal e t a)
  intro h
  obtain ⟨t,rfl,a⟩ := K.form h
  rw [reset_normal _ _ _ a]
  exact h

end Kit

end Hist
end FeedbackProof
end
