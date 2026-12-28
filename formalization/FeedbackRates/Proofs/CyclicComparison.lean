module

public import FeedbackRates.Proofs.CyclicTensor

/-!
# Comparison of cyclic Cauchy matrices with a common arithmetic marking

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Window
variable {X : Type}

namespace Fourier
open Matrix Estimate
variable [Fintype ι] [DecidableEq ι]

variable {τ : Type} [Fintype τ] {C K Y B R : ℝ}
  {H L : Subgroup G} [H.FiniteIndex] [L.FiniteIndex]

def reading (n : ℕ) (z r : ℂ) (w : (ι → Fin n) ⊕ (ι → Fin n) → ℝ) :=
  logVolume (model (copies ι n z r) w)

theorem read_copies (u : IsPrimitiveRoot z n) (p : 0 < n) (r : A) (g : G)
    (w : (ι → Fin n) ⊕ (ι → Fin n) → ℝ) :
    observation (present (ordinary (basis ι u p) id r)) w g =
      reading n (included g z) (included g r) w := by
  rw [copies_eq,observation,present_galois,copies_map]
  rfl

theorem compare (a : G ⧸ H) (b : G ⧸ L)
    {q : τ → ℚ} {r : τ → A} (eq : ∀ j, (r j)^n = q j) (v : ∀ j, r j ≠ 0)
    (cc : ∀ j, Control (q j) C) (u : IsPrimitiveRoot z n) (p : 0 < n)
    (w : τ → ((ι → Fin n) ⊕ (ι → Fin n)) → ℝ) (k₀ : 0 ≤ K)
    (k : ∀ j i, |w j i| ≤ K*width (Fintype.card ι)) (pm : 0 < m)
    (b₀ : ∀ i, budget n (q i) C ≤ B)
    (uH : margin H (Fintype.card τ) (m*B) < R)
    (uL : margin L (Fintype.card τ) (m*B) < R) :
    ∃ g g' : G, (g : G ⧸ H) = a ∧ (g' : G ⧸ L) = b ∧ ∀ i,
    |reading n (included g z) (included g (r i)) (w i) -
      reading n (included g' z) (included g' (r i)) (w i)| <
      (n:ℝ)^(Fintype.card ι) * (width (Fintype.card ι) * loss B C K R m) := by
  let : NeZero n := ⟨p.ne'⟩
  obtain ⟨g,g',i,j,h⟩ := stable_series (F:=basis ι u p) (d:=fun _ => id)
    a b (orth u p) eq v cc u p (fun _ => Fin.revPerm) (fun _ _ => rfl) (fun _ => known_digit u p)
    w k₀ k pm b₀ uH uL
  refine ⟨g,g',i,j,fun t => ?_⟩
  simpa only [read_copies,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] using h t

omit [Fintype ι] [DecidableEq ι] in
theorem shift {z r : ℂ} (e : z^n = 1) (c h i j : Fin n) :
    cyclic n (z^c.val) (z^h.val*r) i j = cyclic n z r (c*i) (c*j+h) := by
  have red (k : ℕ) : z^(k%n) = z^k := by
    have t := congrArg (fun l => z^l) (Nat.mod_add_div k n)
    simpa only [pow_add,pow_mul,e,one_pow,mul_one] using t
  simp only [cyclic,Matrix.of_apply,Fin.val_add,Fin.val_mul,red,pow_add,pow_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq ι] in
theorem transport {z r : ℂ} (e : z^n = 1) (c h : Fin n) (i j : ι → Fin n) :
    copies ι n (z^c.val) (z^h.val*r) i j =
      copies ι n z r (fun a => c*i a) (fun a => c*j a+h) := by
  have t : (z^h.val*r)^n = r^n := by
    rw [mul_pow,pow_right_comm z h.val,e,one_pow,one_mul]
  simp only [copies,Matrix.smul_apply,t,replicate,Matrix.of_apply,shift e c h]

end Fourier

end Window

end Kummer
end FeedbackProof
end
