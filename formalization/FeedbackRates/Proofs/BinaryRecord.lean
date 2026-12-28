module

public import FeedbackRates.Proofs.BinaryRates
public import FeedbackRates.Proofs.Records

/-!
# Exact, computable binary recoding of the input list

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Bits
variable {A : Family (k+2) d} {q : Fin (k+1)}

open Eff Computable

def bit (z : Input) (i j l : ℕ) : ℚ :=
  let d := z.2.1
  if i = 0 then
    if j/d = 0 then cell z (l/d) (j%d) (l%d) else 0
  else if l/d = z.1-2 then
    if j/d = 0 then cell z (z.1-1) (j%d) (l%d) else 0
  else if j/d = l/d+1 ∧ j%d = l%d then 1 else 0

def bits (z : Input) := record 2 ((z.1-1)*z.2.1) (bit z)

theorem cbits : Computable bits := by
  unfold bits
  apply crecord (by fun_prop) (by fun_prop)
  unfold bit
  dsimp only
  let X := Input × ℕ × ℕ × ℕ
  have ci : Computable (fun x : X => x.2.1) := fst.comp snd
  have cj : Computable (fun x : X => x.2.2.1) := fst.comp (snd.comp snd)
  have cl : Computable (fun x : X => x.2.2.2) := snd.comp (snd.comp snd)
  have cd : Computable (fun x : X => x.1.2.1) := fst.comp (snd.comp fst)
  have cm : Computable (fun x : X => x.1.1) := fst.comp fst
  have cr := Eff.eq (natDiv cj cd) (const 0)
  have ct := natMod cj cd
  have cu := natMod cl cd
  exact Eff.choose (Eff.eq ci (const 0))
    (Eff.choose cr (ccell fst (natDiv cl cd) ct cu) (const 0))
    (Eff.choose (Eff.eq (natDiv cl cd) (natSub cm (const 2)))
      (Eff.choose cr (ccell fst (natSub cm (const 1)) ct cu) (const 0))
      (Eff.choose (Eff.and (Eff.eq (natDiv cj cd) (natAdd (natDiv cl cd) (const 1)))
        (Eff.eq ct cu)) (const 1) (const 0)))

theorem div_index (p : Fin (k+1)) (j : Fin d) :
    (finProdFinEquiv (p,j)).val/d = p.val :=
  congrArg (fun x => x.1.val) (finProdFinEquiv.symm_apply_apply (p,j))

theorem mod_index (p : Fin (k+1)) (j : Fin d) :
    (finProdFinEquiv (p,j)).val%d = j.val :=
  congrArg (fun x => x.2.val) (finProdFinEquiv.symm_apply_apply (p,j))

theorem presents_bits (hk : 0 < k) {z : Input} (h : presents A z) :
    presents (prefixPair A) (bits z) := by
  obtain ⟨hz,hm,hd,e⟩ := h
  have pd := hz.2.1
  rw [hd] at pd
  unfold bits
  rw [hm,hd,show k+2-1=k+1 by omega]
  apply valid_record (by decide) (by positivity) (inject hk pd A)
  intro i j l
  obtain ⟨⟨p,u⟩,rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨r,v⟩,rfl⟩ := finProdFinEquiv.surjective l
  rw [coeff]
  simp only [bit,hd,hm,div_index,mod_index,Nat.add_sub_cancel,apply_ite (Rat.cast : ℚ → ℝ),show k+2-1=k+1 by omega,
    Rat.cast_one,Rat.cast_zero,value,← e,Fin.val_castSucc,Fin.val_last,Fin.ext_iff,Fin.val_zero]

end Bits

theorem prove_bitCode :
  (∀ (k d : ℕ), 0 < k → 0 < d → ∀ A : Family (k+2) d,
    Function.Injective (prefixPair A) ∧
    (integral A → integral (prefixPair A)) ∧
    (∀ (q : Fin (k+1)) (j l : Fin d) (t : ℝ),
      prefixPair (put A (q.castSucc,j,l) t) = put (prefixPair A) (leafSlot q j l) t) ∧
    (F A = 1 → F (prefixPair A) = 1 ∧ root (k+1) (L A) ≤ L (prefixPair A) ∧
      (L A = 1 ↔ L (prefixPair A) = 1))) ∧
  ∃ f : Input → Input, Computable f ∧
    ∀ (k d : ℕ), 0 < k → ∀ (A : Family (k+2) d) z, presents A z →
      presents (prefixPair A) (f z) := by
  refine ⟨fun k d hk hd A => ?_,Bits.bits,Bits.cbits,fun k d hk A z => Bits.presents_bits hk⟩
  let : NeZero d := ⟨hd.ne'⟩
  exact ⟨Bits.inject hk hd A,Bits.integral_pair,Bits.leaf A,Bits.rates⟩

end FeedbackProof
end
