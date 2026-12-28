module

public import FeedbackRates.Proofs.SixGapAction

/-!
# Zero bound on a sum set of logarithm pairs

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus.SixGap

open Real (exp log)
open MvPolynomial Module LogMatrix

variable {ι κ : Type} {n r N D L : ℕ} {B C H x y z u v α : ℝ}
variable {p q g : Ring2} {a b : Power} {s t : ι → ℝ}

theorem divisor (B : p ∈ Box D) (m : p ≠ 0) (a : g ∣ p) : g ∈ Box D := by
  obtain ⟨r,rfl⟩ := a
  apply inside.mpr
  intro i
  have l := degree_bound (i:=i) B
  rw [degreeOf_mul_eq (left_ne_zero_of_mul m) (right_ne_zero_of_mul m)] at l
  omega

def doubleZero (s t : ι → ℝ) (p : Ring2) :=
  ∀ i j, aeval (point (s i + s j) (t i + t j)) p = 0

theorem remove (B : p ∈ Box D) (n : p ≠ 0) (z : doubleZero s t p) :
    ∃ q : Ring2, q ∈ Box D ∧ q ≠ 0 ∧ doubleZero s t q ∧
      ∀ g, Irreducible g → g ∣ q → ∃ x y, aeval (point x y) g = 0 := by
  classical
  let P (i : ℕ) := ∃ q : Ring2, q ∈ Box D ∧ q ≠ 0 ∧ doubleZero s t q ∧ size q = i
  have e : ∃ i, P i := ⟨_,p,B,n,z,rfl⟩
  obtain ⟨q,U,m,Y,u⟩ := Nat.find_spec e
  refine ⟨q,U,m,Y,?_⟩
  rintro g h ⟨r,rfl⟩
  by_contra! k
  have R := right_ne_zero_of_mul m
  have b : P (size r) := by
    refine ⟨r,divisor U m (dvd_mul_left _ _),R,fun i j => ?_,rfl⟩
    have l := Y i j
    rw [map_mul] at l
    exact (mul_eq_zero.mp l).resolve_left (k _ _)
  have a := Nat.find_min' e b
  rw [size_mul h.ne_zero R] at u
  have S := size_pos h
  omega

theorem zeros [Fintype ι] (inj : Function.Injective s) (o : ∃ i, s i = 0 ∧ t i = 0)
    (h : separates s t D) (B : p ∈ Box D) (n : p ≠ 0) (z : doubleZero s t p)
    (card : 2*D < Fintype.card ι) :
    Fintype.card ι ≤ 2*D*D := by
  obtain ⟨P,U,m,Y,u⟩ := remove B n z
  have d : size P < Fintype.card ι := by
    have a := degree_bound (i:=0) U
    have b := degree_bound (i:=1) U
    unfold size
    omega
  let ρ i := t i / s i
  obtain ⟨i₀,i₁,i₂⟩ := o
  have e (i) : ρ i * s i = t i := by
    by_cases l : s i = 0
    · rw [inj (l.trans i₁.symm),i₁,i₂,mul_zero]
    exact div_mul_cancel₀ _ l
  let A (q : Ring2) := q ∈ Rect (limits P) ∧ ∀ j, aeval (point (s j) (t j)) q = 0
  have l : A 0 := ⟨Submodule.zero_mem _,fun _ => map_zero _⟩
  have v (a b) (s : A a) (k : A b) (r : ℝ) : A (a+r • b) :=
    ⟨Submodule.add_mem _ s.1 (Submodule.smul_mem _ r k.1),
      fun j => by rw [map_add,map_smul,s.2 j,k.2 j,smul_zero,zero_add]⟩
  have f (g) (i : Irreducible g) (j : g ∣ P) : ∃ q, A q ∧ ¬g ∣ q := by
    obtain ⟨x,y,Z⟩ := u g i j
    obtain ⟨b,H⟩ := avoid_one h e m d (divisor U m j) i Z
    refine ⟨_,⟨shift_box _ _ _,fun c => ?_⟩,H⟩
    rw [moved,e]
    exact Y b c
  obtain ⟨Q,⟨V,M⟩,K⟩ := choose_poly A l v m f
  have r (j) : aeval (point (s j) (t j)) P = 0 := by
    simpa [i₁,i₂] using Y i₀ j
  have w := intersection (L:=1) (w:=![1,0]) (a:=fun i => point (s i) (t i)) one_ne_zero
    (fun i => (Real.exp_pos (s i)).ne')
    (fun _ _ k => inj (Real.exp_injective k)) V m K
    (fun i => van_succ.mpr ⟨r i,van.zero⟩) (fun i => van_succ.mpr ⟨M i,van.zero⟩)
  rw [mul_one] at w
  exact w.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (degree_bound U)) (degree_bound U))

end Torus.SixGap
end FeedbackProof
end
