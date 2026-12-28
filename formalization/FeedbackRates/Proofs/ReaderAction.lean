module

public import FeedbackRates.Proofs.PrefixReader
public import FeedbackRates.Proofs.Words

/-!
# The linear action of a reader on a direct sum of finite blocks

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

def play (A : I → Mat d) : List I → Mat d
  | [] => 1
  | i :: w => play A w * A i

theorem play_append (A : I → Mat d) (v w : List I) :
    play A (v ++ w) = play A w * play A v := by
  induction v with
  | nil => simp [play]
  | cons i v ih => simp [play,ih,Matrix.mul_assoc]

theorem play_map (A : I → Mat d) (f : Fin m → I) (w : Word m) :
    play A (w.map f) = prod (A ∘ f) w := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [play,ih]

abbrev size (S J : Type) [Fintype S] [Fintype J] (d : ℕ) :=
  Fintype.card S * (Fintype.card J * d)

variable [Fintype S] [Fintype J]

def index (S J : Type) [Fintype S] [Fintype J] (d : ℕ) :
    (S × J × Fin d) ≃ Fin (size S J d) := Fintype.equivFinOfCardEq (by simp [size])

variable [DecidableEq S]

def spot (s : S) (x : J → Vec d) : Vec (size S J d) := fun a =>
  let u := (index S J d).symm a
  if u.1 = s then x u.2.1 u.2.2 else 0

@[simp] theorem spot_at (s t : S) (x : J → Vec d) (j : J) (a : Fin d) :
    spot t x (index S J d (s,j,a)) = if s = t then x j a else 0 := by simp [spot]

@[simp] theorem norm_spot (s : S) (x : J → Vec d) : ‖spot s x‖ = ‖x‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    obtain ⟨⟨t,j,a⟩,rfl⟩ := (index S J d).surjective i
    rw [spot_at]
    split
    · exact (norm_le_pi_norm _ _).trans (norm_le_pi_norm x _)
    simp
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro j
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro a
  simpa only [spot_at,ite_true] using norm_le_pi_norm (spot s x) (index S J d (s,j,a))

def slice (x : Vec (size S J d)) (s : S) (j : J) (a : Fin d) := x (index S J d (s,j,a))

theorem sum_spot (x : Vec (size S J d)) : ∑ s : S, spot s (slice x s) = x := by
  funext i
  obtain ⟨⟨t,j,a⟩,rfl⟩ := (index S J d).surjective i
  simp [Finset.sum_apply,slice]

theorem spotted_sum (s : S) (x : S → J → Vec d) :
    ∑ t, spot s (x t) = spot s (∑ t, x t) := by
  funext i
  obtain ⟨⟨t,j,a⟩,rfl⟩ := (index S J d).surjective i
  by_cases b : t = s <;> simp [Finset.sum_apply,b]

namespace Reader

variable [DecidableEq J]
variable (U : Reader m S I) (r : J → ℝ) (A : J → I → Mat d)

def lift : Family m (size S J d) := fun i => Matrix.of fun a b =>
  let x := (index S J d).symm a
  let y := (index S J d).symm b
  if x.1 = U.step y.1 i ∧ x.2.1 = y.2.1 then
    r y.2.1 * play (A y.2.1) (U.out y.1 i) x.2.2 y.2.2 else 0

theorem coeff (i : Fin m) (s t : S) (j k : J) (a b : Fin d) :
    U.lift r A i (index S J d (s,j,a)) (index S J d (t,k,b)) =
    if s = U.step t i ∧ j = k then r k * play (A k) (U.out t i) a b else 0 := by
  simp [lift]

theorem single (s : S) (x : J → Vec d) (i : Fin m) :
    (U.lift r A i).mulVec (spot s x) =
    spot (U.step s i) (fun j => r j • (play (A j) (U.out s i)).mulVec (x j)) := by
  funext b
  obtain ⟨⟨t,k,c⟩,rfl⟩ := (index S J d).surjective b
  rw [spot_at]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (index S J d), Fintype.sum_prod_type]
  by_cases h : t = U.step s i <;>
    simp [Fintype.sum_prod_type,coeff,mul_ite,ite_mul,h,Finset.mul_sum,mul_assoc]

theorem act (s : S) (x : J → Vec d) (w : Word m) :
    (prod (U.lift r A) w).mulVec (spot s x) =
      spot (U.dest s w) (fun j => r j ^ w.length •
        (play (A j) (U.run s w)).mulVec (x j)) := by
  induction w generalizing s x with
  | nil => simp [dest,run,play]
  | cons i w ih =>
    simp only [prod_cons,← Matrix.mulVec_mulVec,single,ih,dest,run,play_append,
      Matrix.mulVec_smul,smul_smul,List.length_cons,pow_succ]

theorem collect {w : Word m} (h : ∀ s, U.dest s w = U.root)
    (x : Vec (size S J d)) :
    ∃ y : J → Vec d, (prod (U.lift r A) w).mulVec x = spot U.root y := by
  rw [← sum_spot x,Matrix.mulVec_sum]
  simp only [act,h]
  exact ⟨_,spotted_sum U.root _⟩

end Reader

end Stack
end FeedbackProof
end
