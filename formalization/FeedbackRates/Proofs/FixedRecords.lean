module

public import FeedbackRates.Proofs.ExactEntries
public import FeedbackRates.Proofs.IntegralBlocks

/-!
# Uniform record assembly for a fixed finite family of exact entries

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
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

theorem assemble {ι : Type} [Fintype ι] {f : ι → Y} (h : Function.Injective f)
    (v : ι → X → ℝ) (hv : ∀ i, Exact (v i)) :
    ∃ q : X × Y → ℚ, Computable q ∧ ∀ i x, (q (x,f i) : ℝ) = v i x := by
  classical
  suffices ∀ s : Finset ι, ∃ q : X × Y → ℚ, Computable q ∧
      ∀ i ∈ s, ∀ x, (q (x,f i) : ℝ) = v i x by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,const 0,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨u,c,e⟩ := ih
    obtain ⟨w,a,b⟩ := hv i
    refine ⟨_,Eff.choose (Eff.eq snd (const (f i))) (a.comp fst) c,fun j hj x => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|m
    · simpa using b x
    have n : f j ≠ f i := fun t => hi (h t ▸ m)
    rw [ite_eq_right n]
    exact e j m x

def fixedEntries (A : X → Family m d) :=
  ∀ i j l, Exact (fun x => A x i j l)

theorem record_fixed {A : X → Family m d} (hm : 0 < m) (hd : 0 < d) (a : fixedEntries A) :
    ∃ f : X → Input, Computable f ∧ ∀ x, Function.Injective (A x) → presents (A x) (f x) := by
  let l (u : Slot m d) := (u.1.val,u.2.1.val,u.2.2.val)
  have h : Function.Injective l := by
    rintro ⟨i,j,k⟩ ⟨a,b,c⟩
    simp [l,← Fin.ext_iff]
  obtain ⟨t,c,e⟩ := assemble h (fun u x => A x u.1 u.2.1 u.2.2) (fun u => a _ _ _)
  let q (x : X) (i j l : ℕ) := t (x,i,j,l)
  exact ⟨_,crecord (q := q) (const m) (const d) c,fun x h =>
    valid_record hm hd h (fun i j k => e (i,j,k) x)⟩

theorem Exact.nat {t : X → ℕ} (h : Computable t) : Exact fun x => (t x:ℝ) :=
  ⟨_,qNat h,fun _ => by simp⟩

theorem Exact.integer {t : X → ℕ} (h : Computable t) :
    Exact fun x => (FeedbackProof.integer (t x):ℝ) := by
  have c := Computable.unpair.comp h
  simpa [FeedbackProof.integer] using
    (Exact.nat (fst.comp c)).sub (Exact.nat (snd.comp c))

theorem Exact.constant {x : ℝ} (h : ∃ q : ℚ, x = q) : Exact (fun _ : X => x) := by
  obtain ⟨q,rfl⟩ := h
  exact Exact.const q

theorem Exact.fixed {A : Family m d} (h : rational A) :
    fixedEntries (fun _ : X => A) := fun _ _ _ => Exact.constant (h _ _ _)

theorem fixedEntries.put {A : X → Family m d} (h : fixedEntries A) (u : Slot m d) (l : Exact v) :
    fixedEntries (fun x => FeedbackProof.put (A x) u (v x)) := by
  intro i j k
  by_cases b : (i,j,k) = u
  · simpa [FeedbackProof.put,b] using l
  simpa [FeedbackProof.put,b] using h i j k

theorem int_rat {A : Family m d} (h : integral A) : rational A := by
  intro i j l
  obtain ⟨z,b⟩ := h i j l
  exact ⟨z,by simpa using b⟩

theorem entry_record {A : Family m d} (hm : 0 < m) (hd : 0 < d) (a : rational A) (u : Slot m d)
    (h : Exact v) : ∃ f : X → Input, Computable f ∧
      ∀ x, Function.Injective (put A u (v x)) → presents (put A u (v x)) (f x) :=
  record_fixed hm hd ((Exact.fixed a).put u h)

def posInt (n : ℕ) := Nat.pair n 0
theorem cposInt : Computable posInt := natPair Computable.id (const 0)

@[simp] theorem posInt_eq (n : ℕ) : integer (posInt n) = n := by simp [integer,posInt]

theorem same_shape {A : Family m d} {z : Input} (h : presents A z) : shape m d z :=
  ⟨h.1,h.2.1,h.2.2.1⟩

theorem same_integral {A : Family m d} {z : Input} (h : presents A z) (a : integral A) :
    integral (read z) := by
  rcases h with ⟨_,rfl,rfl,e⟩
  exact fun i j l => by rw [show read z i j l = A i j l from e i j l]; exact a _ _ _

end Eff
end FeedbackProof
end
