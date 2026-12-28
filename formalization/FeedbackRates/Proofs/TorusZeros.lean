module

public import FeedbackRates.Proofs.TorusAvoid

/-!
# A zero bound with multiplicity for a sum set on a two-dimensional torus

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Torus
open Real (exp log)
open MvPolynomial Module
variable {ι κ : Type} {n m r N L D : ℕ}

variable {p q g : Ring2} {s t : Fin 2 → ℝ} {x y α β : ℝ}

variable {w : Fin 2 → ℝ} {a : ι → Fin 2 → ℝ}

variable {t : ι → ℝ}

theorem minimal (B : p ∈ Box D) (n : p ≠ 0)
    (z : ∀ i j, van w (node α (t i+t j)) L p) :
    ∃ q : Ring2, q ∈ Box D ∧ q ≠ 0 ∧ (∀ i j, van w (node α (t i+t j)) L q) ∧
      ∀ g, Irreducible g → g ∣ q → ∃ x, aeval (node α x) g = (0:ℝ) := by
  classical
  let P (i : ℕ) := ∃ q : Ring2, q ∈ Box D ∧ q ≠ 0 ∧
    (∀ i j, van w (node α (t i+t j)) L q) ∧ size q = i
  have e : ∃ i, P i := ⟨_,p,B,n,z,rfl⟩
  obtain ⟨q,U,m,Y,u⟩ := Nat.find_spec e
  refine ⟨q,U,m,Y,?_⟩
  rintro g h ⟨r,rfl⟩
  by_contra! k
  have R := right_ne_zero_of_mul m
  have l : r ∈ Box D := by
    apply inside.mpr
    intro i
    have v := degree_bound (i:=i) U
    rw [degreeOf_mul_eq h.ne_zero R] at v
    omega
  have b : P (size r) := by
    refine ⟨r,l,R,fun i j => ?_,rfl⟩
    apply cancel_factor _ (k (t i+t j))
    rw [mul_comm]
    exact Y i j
  have a := Nat.find_min' e b
  rw [size_mul h.ne_zero R] at u
  have s := size_pos h
  omega

theorem zeros [Fintype ι] (inj : Function.Injective t) (t0 : ∃ i, t i = 0)
    (C : Irrational α) (W : w 0 ≠ 0) (B : p ∈ Box D) (n : p ≠ 0)
    (z : ∀ i j, van w (node α (t i+t j)) L p) (card : 2*D < Fintype.card ι) :
    Fintype.card ι * L ≤ 2*D*D := by
  obtain ⟨P,U,m,Y,u⟩ := minimal B n z
  have d : size P < Fintype.card ι := by
    have a := degree_bound (i:=0) U
    have b := degree_bound (i:=1) U
    unfold size
    omega
  let A (q : Ring2) := q ∈ Rect (limits P) ∧ ∀ j, van w (node α (t j)) L q
  have l : A 0 := ⟨Submodule.zero_mem _,fun _ _ _ => map_zero _⟩
  have v (a b) (s : A a) (k : A b) (r : ℝ) : A (a+r • b) :=
    ⟨Submodule.add_mem _ s.1 (Submodule.smul_mem _ r k.1),
      fun j => (s.2 j).add ((k.2 j).scale r)⟩
  have f (g) (i : Irreducible g) (j : g ∣ P) : ∃ q, A q ∧ ¬g ∣ q := by
    obtain ⟨x,Z⟩ := u g i j
    obtain ⟨b,H⟩ := shifted_factor inj C m d i Z
    refine ⟨_,⟨shift_box _ _ _,fun c r h => ?_⟩,H⟩
    rw [translate]
    exact Y b c r h
  obtain ⟨Q,⟨V,M⟩,K⟩ := choose_poly A l v m f
  have r (j) : van w (node α (t j)) L P := by
    obtain ⟨a,b⟩ := t0
    simpa only [b,zero_add] using Y a j
  refine le_trans (intersection (a:=fun i => node α (t i)) W
    (fun i => (pos α (t i) 0).ne') (fun _ _ h => inj (Real.exp_injective h)) V m K r M) ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (degree_bound U)) (degree_bound U)

end Torus
end FeedbackProof
end
