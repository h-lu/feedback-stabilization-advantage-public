module

public import FeedbackRates.Proofs.RealFinite
public import FeedbackRates.Proofs.RationalWords
public import FeedbackRates.Proofs.Words

/-!
# Finite products and sums with computable planar entries

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

open LinearTest
variable {M : X → ℕ → Mat 2} {C : X → ℕ → ℝ} {P Q : X → Mat 2}

def Matrices (D : X → Prop) (P : X → Mat 2) :=
  ∀ i j, Both D (fun x => P x i j)

theorem Matrices.comp {f : Y → X} {R : Y → Prop} (h : Matrices D P)
    (c : Computable f) (b : ∀ x, R x → D (f x)) : Matrices R fun x => P (f x) :=
  fun _ _ => (h _ _).comp c b

theorem Matrices.mul (h : Matrices D P) (g : Matrices D Q) :
    Matrices D (fun x => P x * Q x) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((h _ _).mul (g _ _)).add ((h _ _).mul (g _ _))

theorem Matrices.det (h : Matrices D P) : Both D (fun x => (P x).det) := by
  simp only [Matrix.det_fin_two]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

theorem Matrices.smul {c : X → ℝ} (h : Matrices D P) (g : Both D c) :
    Matrices D (fun x => c x • P x) :=
  fun _ _ => g.mul (h _ _)

def LettersOK (D : X → Prop) (M : X → ℕ → Mat 2) :=
  Matrices (fun x : X × ℕ => D x.1) fun x => M x.1 x.2

def CostsOK (D : X → Prop) (C : X → ℕ → ℝ) :=
  Both (fun x : X × ℕ => D x.1) fun x => C x.1 x.2

theorem LettersOK.comp {f : Y → X} {R : Y → Prop} (h : LettersOK D M)
    (c : Computable f) (b : ∀ x, R x → D (f x)) : LettersOK R fun x => M (f x) :=
  Matrices.comp h ((c.comp fst).pair snd) (fun _ => b _)

theorem CostsOK.comp {f : Y → X} {R : Y → Prop} (h : CostsOK D C)
    (c : Computable f) (b : ∀ x, R x → D (f x)) : CostsOK R fun x => C (f x) :=
  Both.comp h ((c.comp fst).pair snd) (fun _ => b _)

def times (M : ℕ → Mat 2) : Letters → Mat 2
  | [] => 1
  | i :: w => times M w * M i

def totalCost (C : ℕ → ℝ) (w : Letters) := (w.map C).sum

def letters (m : ℕ) (M : ℕ → Mat 2) : Family m 2 := fun i => M i.val
def prices (m : ℕ) (C : ℕ → ℝ) : Vec m := fun i => C i.val

theorem times_eq (M : ℕ → Mat 2) (w : Word m) :
    times M (spell w) = prod (letters m M) w := by
  induction w with
  | nil => simp [spell,times]
  | cons i w ih => rw [prod_cons,show spell (i::w) = i.val::spell w from rfl,times,ih]; rfl

theorem total_eq (C : ℕ → ℝ) (w : Word m) :
    totalCost C (spell w) = cost (prices m C) w := by
  simp only [totalCost,spell,cost,List.map_map]
  rfl

def atHead (w : Letters) := w[0]?.getD 0

@[fun_prop] theorem catHead {w : X → Letters} (c : Computable w) :
    Computable fun x => atHead (w x) := getD (get c (const 0)) (const 0)

theorem times_step {w : Letters} (ne : w ≠ []) (M : ℕ → Mat 2) :
    times M w = times M w.tail * M (atHead w) := by
  cases w <;> simp_all [times,atHead]

theorem total_step {w : Letters} (ne : w ≠ []) (C : ℕ → ℝ) :
    totalCost C w = C (atHead w) + totalCost C w.tail := by
  cases w <;> simp_all [totalCost,atHead]

theorem shorter {w : Letters} (ne : w ≠ []) : w.tail.length + 1 ≤ w.length := by
  cases w <;> simp_all

theorem CostsOK.total (h : CostsOK D C) :
    Both (fun x : X × Letters => D x.1) (fun x => totalCost (C x.1) x.2) := by
  apply Both.induct (fun x => x.2.length)
  intro R down ih
  apply Both.split (Eff.eq (snd.comp snd) (const []))
  · exact Both.zero.congr (fun _ => id) fun _ b => by simp [b.2,totalCost]
  refine ((Both.comp h ((fst.comp snd).pair (catHead (snd.comp snd))) (fun _ b => b.1.1)).add
    (ih.comp (fst.pair ((fst.comp snd).pair (listTail (snd.comp snd))))
      (fun _ b => ⟨b.1.1,down _ _ _ (shorter b.2) b.1.2⟩))).congr (fun _ => id) ?_
  exact fun _ b => (total_step b.2 _).symm

theorem LettersOK.times_aux (h : LettersOK D M) (i : Fin 2) :
    Both (fun x : (X × Letters) × Fin 2 => D x.1.1)
      (fun x => times (M x.1.1) x.1.2 i x.2) := by
  apply Both.induct (fun x => x.1.2.length)
  intro R down ih
  let E (t : ℕ × (X × Letters) × Fin 2) :=
    D t.2.1.1 ∧ R t.1 t.2.1.2.length
  apply Both.split (Eff.eq (snd.comp (fst.comp snd)) (const []))
  · apply Both.split (Eff.eq (const i) (snd.comp snd))
    · exact Both.one.congr (fun _ => id) fun _ b => by simp [b.1.2,times,b.2]
    exact Both.zero.congr (fun _ => id) fun _ b => by simp [b.1.2,times,b.2]
  let S (t : ℕ × (X × Letters) × Fin 2) := E t ∧ t.2.1.2 ≠ []
  have a (j : Fin 2) : Both S (fun t => times (M t.2.1.1) t.2.1.2.tail i j) :=
    ih.comp (R := S) (f := fun t : ℕ × (X × Letters) × Fin 2 => (t.1,(t.2.1.1,t.2.1.2.tail),j)) (by fun_prop)
      (fun _ b => ⟨b.1.1,down _ _ _ (shorter b.2) b.1.2⟩)
  have b (j : Fin 2) : Both S (fun t => M t.2.1.1 (atHead t.2.1.2) j t.2.2) := by
    have u (k : Fin 2) : Both S (fun t => M t.2.1.1 (atHead t.2.1.2) j k) :=
      (h j k).comp (R := S) (f := fun t : ℕ × (X × Letters) × Fin 2 => (t.2.1.1,atHead t.2.1.2)) (by fun_prop) (fun _ b => b.1.1)
    apply Both.split (Eff.eq (snd.comp snd) (const 0))
    · exact (u 0).congr (fun _ b => b.1) (fun _ b => by rw [b.2])
    exact (u 1).congr (fun _ b => b.1) (fun t b => by
      rw [show t.2.2 = 1 from by have n := b.2; omega])
  apply (((a 0).mul (b 0)).add ((a 1).mul (b 1))).congr (fun _ => id)
  intro t bt
  rw [times_step bt.2, Matrix.mul_apply,Fin.sum_univ_two]

theorem LettersOK.products (h : LettersOK D M) :
    Matrices (fun x : X × Letters => D x.1) (fun x => times (M x.1) x.2) :=
  fun i j => (h.times_aux i).comp (Computable.id.pair (const j)) (fun _ => id)

end Cut
end FeedbackProof
end
