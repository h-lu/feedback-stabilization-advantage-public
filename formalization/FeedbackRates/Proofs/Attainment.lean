module

public import FeedbackRates.Proofs.UnitSup
public import FeedbackRates.Proofs.Scalar

/-!
# Embedding the planar range in each dimension

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Attainment
variable {A : Family m 2} {t : ℝ}

def embed (A : Family m 2) (k : ℕ) :=
  extend A (fun _ (_ : Fin k) => 1/(m:ℝ))

theorem rates (hm : 2 ≤ m) (e : L A = 1) (k : ℕ) :
    L (embed A k) = 1 ∧ F (embed A k) = F A := by
  let : NeZero m := ⟨by omega⟩
  have pm : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have l := zero_lt_one.trans_eq e.symm
  obtain ⟨p,_,b⟩ := (prove_strictEndpoint m 2 (by omega) (by decide) A).2.1 l
  have f := b hm
  rw [e] at f
  have s := (one_div_le (by positivity : 0 < (m:ℝ)) p).mpr f.le
  have u (q : Bool) (h : 1/(m:ℝ) ≤ radius q A) : radius q (embed A k) = radius q A :=
    le_antisymm ((Block.together q A k (by positivity : 0 < 1/(m:ℝ))).trans_eq (max_eq_left h))
      (Block.main_le _ _ _)
  have sl : 1/(m:ℝ) ≤ L A := s.trans (F_le_L A)
  exact ⟨(u false sl).trans e,u true s⟩

theorem embedded (hm : 2 ≤ m) (k : ℕ) (i : Function.Injective A)
    (g : regular A) (u : upper A) (e : L A = 1) :
    Function.Injective (embed A k) ∧ regular (embed A k) ∧ upper (embed A k) ∧
    L (embed A k) = 1 ∧ F (embed A k) = F A ∧ (rational A → rational (embed A k)) :=
  ⟨Block.injective_extend i _,Block.regular_extend g (fun _ _ => by dsimp; positivity),
   Block.upper_extend u _,(rates hm e k).1,(rates hm e k).2,
   fun h => Block.rational_extend h (fun _ _ => ⟨1/(m:ℚ),by simp⟩)⟩

theorem attain (hm : 2 ≤ m) (hd : 2 ≤ d) (ht : t ∈ Ico (1:ℝ) m) :
    t ∈ values m d (fun A => regular A ∧ upper A ∧ L A = 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  have pt := zero_lt_one.trans_le ht.1
  obtain ⟨A,i,g,u,e,b⟩ := Lift.real_path hm (one_div_lt_one_div_of_lt pt ht.2) ((div_le_one pt).mpr ht.1)
  obtain ⟨i',g',u',e',b',_⟩ := embedded hm k i g u e
  exact ⟨_,i',⟨g',u',e'⟩,zero_lt_one.trans_eq e'.symm,by rw [e',b',b,one_div_one_div]⟩

theorem approximate (hm : 2 ≤ m) (hd : 2 ≤ d) (ht : t ∈ Ico (1:ℝ) m) :
    t ∈ closure (values m d (fun A => rational A ∧ regular A ∧ upper A ∧ L A = 1)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Metric.mem_closure_iff]
  intro ε pe
  obtain ⟨A,i,g,u,e,h,b⟩ := Lift.rational_path hm ht pe
  obtain ⟨i',g',u',e',b',h'⟩ := embedded hm k i g u e
  exact ⟨_,⟨_,i',⟨h' h,g',u',e'⟩,zero_lt_one.trans_eq e'.symm,rfl⟩,by rwa [e',b']⟩

theorem upper_bound (hm : 2 ≤ m) (hd : 0 < d) (P : Family m d → Prop) :
    values m d P ⊆ Ico 1 (m:ℝ) := by
  rintro _ ⟨A,_,_,p,rfl⟩
  obtain ⟨_,u,b⟩ := (prove_strictEndpoint m d (by omega) hd A).2.1 p
  exact ⟨u,b hm⟩

theorem mono {P Q : Family m d → Prop} (b : ∀ A, P A → Q A) : values m d P ⊆ values m d Q := by
  rintro _ ⟨A,i,p,l,rfl⟩
  exact ⟨A,i,b A p,l,rfl⟩

theorem degenerate (hm : 0 < m) (hd : 0 < d) (or : m = 1 ∨ d = 1) :
    values m d (fun _ => True) = {1} := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  have eq (A : Family m d) (p : 0 < L A) : L A / F A = 1 := by
    rw [(prove_strictEndpoint m d hm hd A).2.2 or,div_self p.ne']
  apply Set.Subset.antisymm
  · rintro _ ⟨A,_,_,p,rfl⟩
    exact eq A p
  let A : Family m d := fun i => ((i.val:ℝ)+1) • (1 : Mat d)
  have inj : Function.Injective A := by
    intro i j h
    have h' := congrArg (fun M : Mat d => M 0 0) h
    simpa [A,Fin.ext_iff] using h'
  have h : upper A := by
    intro i j l lt
    simp [A,lt.ne']
  have p : 0 < L A := by
    apply zero_lt_one.trans_le
    apply diagonal_lower zero_lt_one
    intro w
    refine ⟨0,?_⟩
    rw [one_pow,diagonal_prod h]
    induction w with
    | nil => simp
    | cons i w ih =>
      rw [List.map_cons,List.prod_cons,abs_mul]
      exact one_le_mul_of_one_le_of_one_le
        (by simp [A,abs_of_pos (by positivity : 0 < (i.val:ℝ)+1)]) ih
  rintro t (rfl : t = 1)
  exact ⟨A,inj,trivial,p,(eq A p).symm⟩

end Attainment

open Attainment

theorem prove_range :
  ∀ (m d : ℕ), 0 < m → 0 < d →
    (m = 1 ∨ d = 1 → values m d (fun _ => True) = {1}) ∧
    (2 ≤ m → 2 ≤ d →
      values m d (fun _ => True) = Ico 1 (m : ℝ) ∧
      values m d (fun A => regular A ∧ upper A ∧ L A = 1) = Ico 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ L A = 1)) = Icc 1 (m : ℝ) ∧
      closure (values m d (fun A => rational A ∧ regular A ∧ upper A ∧ L A = 1)) =
        Icc 1 (m : ℝ)) := by
  intro m d hm hd
  refine ⟨degenerate hm hd,fun h g => ?_⟩
  have sub := upper_bound h hd
  have att : Ico 1 (m:ℝ) ⊆ values m d (fun A => regular A ∧ upper A ∧ L A = 1) :=
    fun _ ht => attain h g ht
  have app : Ico 1 (m:ℝ) ⊆ closure (values m d (fun A => rational A ∧ regular A ∧ upper A ∧ L A = 1)) :=
    fun _ ht => approximate h g ht
  have cl := closure_Ico (by exact_mod_cast (show 1 ≠ m by omega) : (1:ℝ) ≠ m)
  have b := closure_minimal app isClosed_closure
  rw [cl] at b
  exact ⟨Set.Subset.antisymm (sub _) (att.trans (Attainment.mono fun _ _ => trivial)),
    Set.Subset.antisymm (sub _) att,
    Set.Subset.antisymm ((closure_mono (sub _)).trans cl.subset)
      (b.trans (closure_mono (Attainment.mono fun _ h => ⟨h.1,h.2.2.2⟩))),
    Set.Subset.antisymm ((closure_mono (sub _)).trans cl.subset) b⟩

end FeedbackProof
end
