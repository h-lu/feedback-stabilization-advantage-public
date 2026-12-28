module

public import FeedbackRates.Proofs.EffectiveNames

/-!
# Alternating five outputs in every group of a partial program

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace OrderedCode
open Eff Computable
variable {X Y : Type} [Primcodable X] [Primcodable Y] {f : ℕ → ℚ} {i j : ℕ}

def before (f : ℕ → ℚ) (i j : ℕ) := f i < f j ∨ f i = f j ∧ i < j

theorem before_lt (a : before f i j) {k : ℕ} (b : before f j k) : before f i k := by
  rcases a with a|⟨a,c⟩ <;> rcases b with b|⟨b,d⟩
  · exact Or.inl (a.trans b)
  · exact Or.inl (a.trans_eq b)
  · exact Or.inl (a.trans_lt b)
  exact Or.inr ⟨a.trans b,c.trans d⟩

theorem trichotomy (f : ℕ → ℚ) (i j : ℕ) : before f i j ∨ i = j ∨ before f j i := by
  rcases lt_trichotomy (f i) (f j) with a|a|a
  · exact Or.inl (Or.inl a)
  · rcases lt_trichotomy i j with b|b|b
    · exact Or.inl (Or.inr ⟨a,b⟩)
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (Or.inr ⟨a.symm,b⟩))
  exact Or.inr (Or.inr (Or.inl a))

open scoped Classical in
def earlier (f : ℕ → ℚ) (i : ℕ) := (Finset.range 5).filter (fun j => before f j i)

theorem mem_earlier : j ∈ earlier f i ↔ j < 5 ∧ before f j i := by simp [earlier]

def index (f : ℕ → ℚ) (i : ℕ) := (earlier f i).card

theorem index_step (b : i < 5) (v : before f i j) : index f i < index f j := by
  apply Finset.card_lt_card
  constructor
  · intro k hk
    obtain ⟨p,q⟩ := mem_earlier.mp hk
    exact mem_earlier.mpr ⟨p,before_lt q v⟩
  intro u
  have a := (mem_earlier.mp (u (mem_earlier.mpr ⟨b,v⟩))).2
  simp [before] at a

theorem index_bound (f : ℕ → ℚ) (i : Fin 5) : index f i < 5 := by
  have a : earlier f i ⊂ Finset.range 5 := by
    refine ⟨fun _ h => Finset.mem_range.mpr (mem_earlier.mp h).1,fun h => ?_⟩
    have b := (mem_earlier.mp (h (Finset.mem_range.mpr i.isLt))).2
    simp [before] at b
  simpa [index] using Finset.card_lt_card a

theorem index_hit (f : ℕ → ℚ) (j : ℕ) (h : j < 5) : ∃ i < 5, index f i = j := by
  let g (i : Fin 5) : Fin 5 := ⟨index f i,index_bound _ _⟩
  have b : Function.Injective g := by
    intro x y e
    have a : index f x = index f y := congrArg Fin.val e
    rcases trichotomy f x y with k|k|k
    · exact ((index_step x.isLt k).ne a).elim
    · exact Fin.ext k
    exact ((index_step y.isLt k).ne a.symm).elim
  obtain ⟨x,e⟩ := (Finite.surjective_of_injective b) ⟨j,h⟩
  exact ⟨x,x.isLt,congrArg Fin.val e⟩

theorem ordered (b : j < 5) (l : index f i ≤ index f j) : f i ≤ f j :=
  le_of_not_gt fun a => l.not_gt (index_step b (Or.inl a))


theorem sumNat {g : X → ℕ → ℕ} (b : Computable (fun x : X × ℕ => g x.1 x.2)) :
    Computable fun x => ∑ n ∈ Finset.range 5, g x n := by
  exact recur (a := fun x n => ∑ j ∈ Finset.range n, g x j)
    (step := fun t => t.2.2 + g t.1 t.2.1) (const 5) (by simp; fun_prop)
    (natAdd (snd.comp snd) (b.comp (fst.pair (fst.comp snd)))) (fun _ _ => Finset.sum_range_succ _ _)

theorem cindex {F : X → ℕ → ℚ} {a : X → ℕ}
    (h : Computable fun x : X × ℕ => F x.1 x.2) (k : Computable a) :
    Computable fun x => index (F x) (a x) := by
  classical
  let g (x : X) (n : ℕ) := if before (F x) n (a x) then (1:ℕ) else 0
  have b : Computable (fun x : X × ℕ => g x.1 x.2) := by
    apply Eff.choose _ (const 1) (const 0)
    have c : Computable fun x => F x (a x) := h.comp (g := fun x => (x,a x)) (by fun_prop)
    exact Eff.or (qLt h (c.comp fst)) (Eff.and (Eff.eq h (c.comp fst)) (natLt snd (k.comp fst)))
  have e (x : X) : index (F x) (a x) = ∑ n ∈ Finset.range 5, g x n := by
    simp only [index,earlier,Finset.card_filter,g]
  exact (sumNat (g := g) b).of_eq (fun x => (e x).symm)

def marked (f : ℕ → ℚ) (i : ℕ) := index f i = 1 ∨ index f i = 3

def diagonal (n : ℕ) :=
  ∃ l : List ℕ, (∀ i < 5, l[i]?.getD 0 ∈ run n.unpair.1 (Nat.pair n.unpair.1 i)) ∧
    marked (fun i => rat (l[i]?.getD 0)) n.unpair.2

theorem diagonal_re : REPred diagonal := by
  suffices h : Semi (fun _ => True) diagonal by
    obtain ⟨_,b,c⟩ := h
    exact b.of_eq (fun _ => c _ trivial)
  unfold diagonal
  apply semi_any
  apply Semi.and
  · apply semi_all_lt (const 5)
    apply semi_of_re
    exact LinearTest.re_value (by fun_prop) (by fun_prop) (by fun_prop)
  have c : Computable (fun x : ℕ × List ℕ =>
      index (fun i => rat (x.2[i]?.getD 0)) x.1.unpair.2) :=
    cindex (F := fun (x : ℕ × List ℕ) i => rat (x.2[i]?.getD 0)) (by fun_prop) (by fun_prop)
  exact semi_of_comp (Eff.or (Eff.eq c (const 1)) (Eff.eq c (const 3)))

theorem index_agree {g : ℕ → ℚ} (a : ∀ j < 5, f j = g j) (b : i < 5) :
    index f i = index g i := by
  have e : earlier f i = earlier g i := by
    ext j
    rw [mem_earlier,mem_earlier]
    exact and_congr_right fun z => by simp [before,a i b,a j z]
  rw [index,index,e]

theorem diagonal_iff {e : ℕ} {g : ℕ → ℕ} (h : ∀ n, run e n = Part.some (g n)) (l : i < 5) :
    diagonal (Nat.pair e i) ↔ marked (fun j => rat (g (Nat.pair e j))) i := by
  simp only [diagonal,Nat.unpair_pair,h,Part.mem_some_iff]
  constructor
  · rintro ⟨t,b,c⟩
    have a := index_agree (f := fun j => rat (t[j]?.getD 0))
      (g := fun j => rat (g (Nat.pair e j))) (fun j z => by rw [b j z]) l
    simpa only [marked,a] using c
  intro v
  refine ⟨tab 5 (fun j => g (Nat.pair e j)),fun _ z => lookup z _ _,?_⟩
  have a := index_agree (f := fun j => rat ((tab 5 (fun j => g (Nat.pair e j)))[j]?.getD 0))
    (g := fun j => rat (g (Nat.pair e j))) (fun j z => by rw [lookup z]) l
  simpa only [marked,a] using v


theorem impossible {I J : Set ℝ} (p : I.OrdConnected) (q : J.OrdConnected)
    (h : ∀ i < 5, marked f i ↔ (f i:ℝ) ∉ I ∪ J) : False := by
  obtain ⟨a,ha,r⟩ := index_hit f 0 (by decide)
  obtain ⟨b,hb,s⟩ := index_hit f 1 (by decide)
  obtain ⟨c,hc,t⟩ := index_hit f 2 (by decide)
  obtain ⟨d,hd,u⟩ := index_hit f 3 (by decide)
  obtain ⟨e,he,v⟩ := index_hit f 4 (by decide)
  have x : (f a:ℝ) ∈ I ∪ J := not_not.mp (mt (h a ha).mpr (by simp [marked,r]))
  have y : (f c:ℝ) ∈ I ∪ J := not_not.mp (mt (h c hc).mpr (by simp [marked,t]))
  have z : (f e:ℝ) ∈ I ∪ J := not_not.mp (mt (h e he).mpr (by simp [marked,v]))
  have m := (h b hb).mp (Or.inl s)
  have n := (h d hd).mp (Or.inr u)
  have l₁ : (f a:ℝ) ≤ f b := Rat.cast_le.mpr (ordered hb (by omega))
  have l₂ : (f b:ℝ) ≤ f c := Rat.cast_le.mpr (ordered hc (by omega))
  have l₃ : (f c:ℝ) ≤ f d := Rat.cast_le.mpr (ordered hd (by omega))
  have l₄ : (f d:ℝ) ≤ f e := Rat.cast_le.mpr (ordered he (by omega))
  rcases x with x|x <;> rcases y with y|y <;> rcases z with z|z
  · exact m (Or.inl (p.out x y ⟨l₁,l₂⟩))
  · exact m (Or.inl (p.out x y ⟨l₁,l₂⟩))
  · exact m (Or.inl (p.out x z ⟨l₁,l₂.trans (l₃.trans l₄)⟩))
  · exact n (Or.inr (q.out y z ⟨l₃,l₄⟩))
  · exact n (Or.inl (p.out y z ⟨l₃,l₄⟩))
  · exact m (Or.inr (q.out x z ⟨l₁,l₂.trans (l₃.trans l₄)⟩))
  · exact m (Or.inr (q.out x y ⟨l₁,l₂⟩))
  exact m (Or.inr (q.out x y ⟨l₁,l₂⟩))

theorem obstruction {I J : Set ℝ} (p : I.OrdConnected) (q : J.OrdConnected)
    {P : ℕ → Prop} (eq : ∀ n, P n ↔ (rat n:ℝ) ∉ I ∪ J) :
    ¬hard REPred (fun _ => True) P := by
  intro g
  obtain ⟨a,c,b⟩ := g diagonal diagonal_re
  obtain ⟨v,_,e⟩ := Eff.compile (F := fun _ n => Part.some (a n)) (c.comp snd).partrec
  apply impossible (f := fun i => rat (a (Nat.pair (v 0) i))) p q
  intro i hi
  exact (diagonal_iff (e 0) hi).symm.trans ((b _).2.trans (eq _))

end OrderedCode
end FeedbackProof
end
