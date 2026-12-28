module

public import FeedbackRates.Proofs.SieveForms

/-!
# Selecting an arbitrary subset of the radical labels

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

namespace Clock
open Matrix Estimate Window Window.Fourier
variable {B K Y R δ σ ρ : ℝ} {u v : ℂ}

namespace Sieve
open Polynomial
variable {a b L p : ℕ} {ι : Type} [Fintype ι] {α β : ℂ}

variable {S : Set (Fin N)} {M U W : Matrix (Fin N) (Fin N) ℂ}
  {ε η : ℝ} {g : G} {c : Fin N} {h : ι → Fin N}
variable {r : ι → A} {t : ι → ℝ} {l : ι → Fin b} {q : Shape ι}
variable {τ : Type} [Fintype τ] {P : τ → Piece} {J : Set (ι → Fin b)}

omit [Fintype ι] in
theorem identifies {l' : ι → Fin b} {e e' : ι → Bool} (h : place l e = place l' e') :
    l = l' := by
  funext i
  have v := congrFun h i
  have x := (l i).isLt
  have y := (l' i).isLt
  apply Fin.ext
  unfold place at v
  split at v <;> split at v <;> omega

theorem finite_places (J : Set (ι → Fin b)) :
    ∃ F : Finset (ι → ℤ), ∀ l : ι → Fin b, ∀ e, place l e ∈ F ↔ l ∈ J := by
  classical
  refine ⟨(Set.finite_range (fun p : J × (ι → Bool) => place p.1.val p.2)).toFinset,?_⟩
  intro r g
  rw [Set.Finite.mem_toFinset]
  refine ⟨fun ⟨⟨l,e⟩,y⟩ => ?_,fun j => ⟨⟨⟨r,j⟩,g⟩,rfl⟩⟩
  exact (identifies y) ▸ l.property

theorem recognized (h : covers q) (a : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t)
    (d : q.quad t = 0) {s r : ι → ℤ} :
    translatedForm q s (lifted t r) = 0 ↔ r = s := by
  have E : translatedForm q s (lifted t r) = q.quad (lifted t (r-s)) := by
    unfold translatedForm
    congr 1
    funext i
    simp only [lifted,Pi.add_apply,Pi.sub_apply,Int.cast_sub]
    ring
  rw [E]
  constructor
  · intro eq
    by_contra y
    obtain ⟨i,f⟩ := Function.ne_iff.mp y
    have z : touches q (r-s) := by
      have k : (r-s) i ≠ 0 := sub_ne_zero.mpr f
      rcases h i with j|j|j|j <;> subst i <;> unfold touches <;> tauto
    obtain ⟨k,C,v,w⟩ := translate_gap q a u d
    let n := ∑ i, ((r-s) i).natAbs
    have l (i) : ((r-s) i).natAbs ≤ n := Finset.single_le_sum (f:=fun j => ((r-s) j).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have j := w (Nat.succ_pos n) (r-s) (fun i => Nat.le_succ_of_le (l i)) z
    rw [eq,norm_zero,mul_zero] at j
    exact v.not_ge j
  intro y
  rw [y,sub_self]
  have c : lifted t (0 : ι → ℤ) = normalized t := by ext; simp [lifted]
  rw [c]
  simp only [Shape.quad,normalized,← mul_div_mul_comm,← sub_div,← Complex.ofReal_mul,
    ← Complex.ofReal_sub,show t q.a * t q.b - t q.c * t q.d = 0 from d,Complex.ofReal_zero,zero_div]

theorem choose (h : covers q) (a : ∀ i, rationalExp (t i)) (u : LinearIndependent ℚ t)
    (d : q.quad t = 0) (J : Set (ι → Fin b)) :
    ∃ (τ : Type) (_ : Fintype τ) (P : τ → Piece), ∀ l : ι → Fin b, ∀ e,
      (∑ i, value q (P i) (lifted t (place l e))) = 0 ↔ l ∈ J := by
  classical
  obtain ⟨F,r⟩ := finite_places J
  obtain ⟨τ,j,P,v⟩ := splitForm.product q F
  refine ⟨τ,j,P,fun l e => ?_⟩
  rw [← v,Finset.prod_eq_zero_iff]
  simp only [recognized h a u d]
  rw [← r l e]
  exact ⟨fun ⟨_,v,k⟩ => k.symm ▸ v,fun v => ⟨_,v,rfl⟩⟩

end Sieve
end Clock

end Kummer
end FeedbackProof
end
