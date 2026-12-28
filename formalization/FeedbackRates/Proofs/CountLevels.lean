module

public import FeedbackRates.Proofs.FractionOps

/-!
# A total algorithm for the exact count of grid thresholds

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
variable {X Y Z W : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Primcodable W]
  {p q : X → Prop} {f : X → Y} {u v : X → ℕ}

theorem unique_level {a b γ : ℚ} (pa : 0 < a) (g : 1 < γ) {i j : ℕ}
    (u : levelCount a b γ i) (v : levelCount a b γ j) : i = j := by
  have aux {i j} (hi : levelCount a b γ i) (hj : levelCount a b γ j) : j ≤ i := by
    by_contra! l
    exact hi.2.not_ge ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.le l) pa.le).trans hj.1)
  exact (aux v u).antisymm (aux u v)

def gridTest (x : ℕ × ℕ × ℕ) (n : ℕ) :=
  let a := rat x.1
  let b := rat x.2.1
  let γ := rat x.2.2
  0 < a → a ≤ b → 1 < γ → levelCount a b γ n

theorem grid_test : ComputablePred fun x : (ℕ × ℕ × ℕ) × ℕ => gridTest x.1 x.2 := by
  have a : Computable fun x : (ℕ × ℕ × ℕ) × ℕ => rat x.1.1 := by fun_prop
  have b : Computable fun x : (ℕ × ℕ × ℕ) × ℕ => rat x.1.2.1 := by fun_prop
  have g : Computable fun x : (ℕ × ℕ × ℕ) × ℕ => rat x.1.2.2 := by fun_prop
  exact impl (qLt (const 0) a) (impl (qLe a b) (impl (qLt (const 1) g)
    (Eff.and (qLe (qMul a (qPow g snd)) b)
      (qLt b (qMul a (qPow g (natSucc snd)))))))

theorem grid_exists (x : ℕ × ℕ × ℕ) : ∃ n, gridTest x n := by
  by_cases h : 0 < rat x.1 ∧ rat x.1 ≤ rat x.2.1 ∧ 1 < rat x.2.2
  · obtain ⟨n,u,v⟩ := exists_nat_pow_near ((one_le_div h.1).mpr h.2.1) h.2.2
    rw [le_div_iff₀ h.1,mul_comm] at u
    rw [div_lt_iff₀ h.1,mul_comm] at v
    exact ⟨n,fun _ _ _ => ⟨u,v⟩⟩
  exact ⟨0,fun p q r => (h ⟨p,q,r⟩).elim⟩

end Eff

open Eff

theorem prove_countLevels :
  ∃ f : ℕ × ℕ × ℕ → ℕ, Computable f ∧ ∀ i j h,
    let a := rat i
    let b := rat j
    let γ := rat h
    0 < a → a ≤ b → 1 < γ → ∀ n, levelCount a b γ n ↔ n = f (i,j,h) := by
  classical
  refine ⟨_,Computable.find grid_test grid_exists,?_⟩
  intro i j h a b γ pa le pg n
  have e := Nat.find_spec (grid_exists (i,j,h)) pa le pg
  exact ⟨fun hn => unique_level pa pg hn e,fun eq => eq.symm ▸ e⟩

end FeedbackProof
end
