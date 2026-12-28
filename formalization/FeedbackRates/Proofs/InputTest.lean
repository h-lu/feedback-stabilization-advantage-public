module

public import FeedbackRates.Proofs.FractionOps

/-!
# Decidability of record validity and integrality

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

def cell (z : Input) (i j k : ℕ) : ℚ :=
  rat (z.2.2[((i*z.2.1+j)*z.2.1+k)]?.getD 0)

theorem value (z : Input) (i j k : ℕ) : (cell z i j k : ℝ) = entry z i j k := rfl

@[fun_prop] theorem ccell {z : X → Input} {i j k : X → ℕ}
    (hz : Computable z) (hi : Computable i) (hj : Computable j) (hk : Computable k) :
    Computable fun x => cell (z x) (i x) (j x) (k x) := by
  have d := fst.comp (snd.comp hz)
  exact comp_rat.comp (getD (get (snd.comp (snd.comp hz))
    (natAdd (natMul (natAdd (natMul hi d) hj) d) hk)) (const 0))

def distinct (z : Input) :=
  ∀ i < z.1, ∀ k < z.1,
    (∀ j < z.2.1, ∀ l < z.2.1, cell z i j l = cell z k j l) → i = k

theorem distinct_iff (z : Input) : distinct z ↔ Function.Injective (read z) := by
  constructor
  · intro h i k e
    apply Fin.ext
    apply h i i.isLt k k.isLt
    intro j hj l hl
    apply Rat.cast_injective (α := ℝ)
    exact congrArg (fun M : Mat z.2.1 => M ⟨j,hj⟩ ⟨l,hl⟩) e
  intro h i hi k hk e
  apply congrArg Fin.val (a₁ := (⟨i,hi⟩ : Fin z.1)) (a₂ := ⟨k,hk⟩)
  apply h
  ext j l
  exact congrArg (Rat.cast : ℚ → ℝ) (e j j.isLt l l.isLt)

theorem cdistinct : ComputablePred distinct := by
  unfold distinct
  apply all_lt fst
  apply all_lt (fst.comp fst)
  apply impl _ (Eff.eq (snd.comp fst) snd)
  apply all_lt (by fun_prop)
  apply all_lt (by fun_prop)
  apply Eff.eq <;> apply ccell <;> fun_prop

theorem cvalid : ComputablePred valid := by
  unfold valid
  exact Eff.and (natLt (const 0) fst) (Eff.and (natLt (const 0) (fst.comp snd))
    (Eff.and (Eff.eq (len (snd.comp snd)) (natMul (natMul fst (fst.comp snd)) (fst.comp snd)))
      (cdistinct.of_eq distinct_iff)))

def whole (q : ℚ) := ∃ n : ℤ, q = n

theorem test_whole (q : ℚ) : whole q ↔
    ∃ i < pos (pack q)+neg (pack q)+1, q = i ∨ q = -(i:ℚ) := by
  have b : |q| ≤ (pos (pack q):ℚ)+neg (pack q) := by
    have p : (1:ℚ) ≤ den (pack q) := by exact_mod_cast den_pos (pack q)
    nth_rw 1 [← unpack q]
    rw [abs_div,abs_of_nonneg (by positivity : (0:ℚ) ≤ den _)]
    refine (div_le_self (abs_nonneg _) p).trans ?_
    exact abs_sub _ _ |>.trans (by simp)
  constructor
  · rintro ⟨n,e⟩
    have c : |n| ≤ (pos (pack q):ℤ)+neg (pack q) := by
      have z : |(n:ℚ)| ≤ (pos (pack q):ℚ)+neg (pack q) := by rwa [← e]
      exact_mod_cast z
    rcases le_total 0 n with h|h
    · rw [abs_of_nonneg h] at c
      refine ⟨n.toNat,by omega,Or.inl ?_⟩
      rw [e,← Int.cast_natCast,Int.toNat_of_nonneg h]
    rw [abs_of_nonpos h] at c
    refine ⟨(-n).toNat,by omega,Or.inr ?_⟩
    rw [e,← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_neg,neg_neg]
  rintro ⟨i,_,e|e⟩
  · exact ⟨i,by simpa using e⟩
  exact ⟨-(i:ℤ),by simpa using e⟩

@[fun_prop] theorem cwhole {a : X → ℚ} (ha : Computable a) :
    ComputablePred fun x => whole (a x) := by
  simp only [test_whole]
  apply ex_lt (by fun_prop)
  apply Eff.or <;> apply Eff.eq <;> fun_prop

theorem read_integral (z : Input) :
    (∀ i < z.1, ∀ j < z.2.1, ∀ k < z.2.1, whole (cell z i j k)) ↔ integral (read z) := by
  constructor
  · intro h i j k
    obtain ⟨t,e⟩ := h i i.isLt j j.isLt k k.isLt
    exact ⟨t,(congrArg (Rat.cast : ℚ → ℝ) e).trans (Rat.cast_intCast _)⟩
  intro h i hi j hj k hk
  obtain ⟨t,e⟩ := h ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  exact ⟨t,Rat.cast_injective (α := ℝ) (e.trans (Rat.cast_intCast t).symm)⟩

theorem cintegral : ComputablePred fun z => integral (read z) := by
  simp only [← read_integral]
  apply all_lt fst
  apply all_lt (by fun_prop)
  apply all_lt (by fun_prop)
  apply cwhole
  apply ccell <;> fun_prop

end Eff
end FeedbackProof
end
