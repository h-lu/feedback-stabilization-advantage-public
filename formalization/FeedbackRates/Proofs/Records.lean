module

public import FeedbackRates.Proofs.InputTest

/-!
# Row-major exact input records and their readback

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

def record (m d : ℕ) (q : ℕ → ℕ → ℕ → ℚ) : Input :=
  (m,d,(List.range (m*d*d)).map fun s => pack (q (s/d/d) (s/d%d) (s%d)))

theorem crecord {q : X → ℕ → ℕ → ℕ → ℚ} (hu : Computable u) (hv : Computable v)
    (h : Computable fun x : X × ℕ × ℕ × ℕ => q x.1 x.2.1 x.2.2.1 x.2.2.2) :
    Computable fun x => record (u x) (v x) (q x) := by
  unfold record
  apply Computable.pair hu
  apply Computable.pair hv
  apply Eff.map (listRange (natMul (natMul hu hv) hv))
  apply Computable.comp comp_pack
  have b := natDiv (snd (β := ℕ)) (hv.comp fst)
  exact h.comp (fst.pair ((natDiv b (hv.comp fst)).pair
    ((natMod b (hv.comp fst)).pair (natMod snd (hv.comp fst)))))

theorem index_lt {i j : ℕ} (hi : i < m) (hj : j < d) : i*d+j < m*d := by
  have b := Nat.mul_le_mul_right d hi
  rw [Nat.succ_mul] at b
  omega

theorem index_div (i : ℕ) {j : ℕ} (h : j < d) : (i*d+j)/d = i := by
  rw [Nat.mul_comm,Nat.mul_add_div (Nat.zero_lt_of_lt h),Nat.div_eq_of_lt h,Nat.add_zero]

theorem index_mod (i : ℕ) {j : ℕ} (h : j < d) : (i*d+j)%d = j := by
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt h]

theorem cell_record (q : ℕ → ℕ → ℕ → ℚ) (i : Fin m) (j l : Fin d) :
    cell (record m d q) i j l = q i j l := by
  have b := index_lt (index_lt i.isLt j.isLt) l.isLt
  simp only [record,cell,List.getElem?_map,List.getElem?_range b,Option.map_some,Option.getD_some,
    pack_spec,index_div _ l.isLt,index_mod _ l.isLt,index_div _ j.isLt,index_mod _ j.isLt]

theorem valid_record (hm : 0 < m) (hd : 0 < d) {A : Family m d}
    (inj : Function.Injective A) {q : ℕ → ℕ → ℕ → ℚ}
    (e : ∀ (i : Fin m) (j k : Fin d), (q i j k:ℝ) = A i j k) :
    presents A (record m d q) := by
  have value' (i : Fin m) (j k : Fin d) :
      entry (record m d q) i j k = A i j k :=
    (congrArg (Rat.cast : ℚ → ℝ) (cell_record q i j k)).trans (e i j k)
  have b : read (record m d q) = A := by ext i j k; exact value' i j k
  refine ⟨⟨hm,hd,by simp [record],?_⟩,rfl,rfl,value'⟩
  exact (show Function.Injective (read (record m d q) : Family m d) by rwa [b])

theorem records (hm : 0 < m) (hd : 0 < d) (A : Family m d)
    (inj : Function.Injective A) (a : rational A) : ∃ z, presents A z := by
  unfold rational at a
  choose g e using a
  let q (i j k : ℕ) : ℚ :=
    if h : i < m ∧ j < d ∧ k < d then
      g ⟨i,h.1⟩ ⟨j,h.2.1⟩ ⟨k,h.2.2⟩
    else 0
  exact ⟨_,valid_record hm hd inj (q := q)
    (fun i j k => by simp [q,i.isLt,j.isLt,k.isLt,← e])⟩

theorem represents (z : Input) (hz : valid z) : rational (read z) ∧ presents (read z) z :=
  ⟨fun i j l => ⟨cell z i j l,rfl⟩,hz,rfl,rfl,fun _ _ _ => rfl⟩

theorem same_rates {A : Family m d} {z : Input} (e : presents A z) :
    F (read z) = F A ∧ L (read z) = L A := by
  rcases e with ⟨_,rfl,rfl,b⟩
  have v : read z = A := by ext i j k; exact b i j k
  rw [v]; exact ⟨rfl,rfl⟩

end Eff
open Eff

theorem prove_representation :
  (∀ a : ℤ, ∃ n, integer n = a) ∧ (∀ q : ℚ, ∃ n, rat n = q) ∧
    ComputablePred valid ∧ ComputablePred (fun z => valid z ∧ integral (read z)) ∧
    (∀ z, valid z → rational (read z) ∧ presents (read z) z) ∧
    (∀ (m d : ℕ), 0 < m → 0 < d → ∀ A : Family m d,
      Function.Injective A → rational A → ∃ z, presents A z) ∧
    (∀ (m d : ℕ) (A : Family m d) (z : Input), presents A z →
      F (read z) = F A ∧ L (read z) = L A) := by
  exact ⟨integer_onto,rat_onto,cvalid,Eff.and cvalid cintegral,represents,fun _ _ => records,
    fun _ _ _ _ => same_rates⟩

end FeedbackProof
end
