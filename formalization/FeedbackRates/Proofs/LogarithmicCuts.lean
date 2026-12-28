module

public import FeedbackRates.Proofs.LinearFrequency

/-!
# Strict lower cuts by rational approximations of the diagonal log costs

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace TriTest
open Eff Computable LinearTest
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A : Family m d} {Q : ArrayQ} {q : ℚ}

def minorant (A : Family m d) (Q : ArrayQ) :=
  ∀ (j : Fin d) (i : Fin m), (entryQ Q j i:ℝ) < log |A i j j|

variable [NeZero m] [NeZero d]

theorem lower_iff (r : regular A) (h : upper A) :
    (q:ℝ) < log (L A) ↔ ∃ Q, minorant A Q ∧ ¬ feasible m (system m d Q q) := by
  constructor
  · intro e
    obtain ⟨b,u,v⟩ := exists_between e
    have p := sub_pos.mpr v
    have near (j : Fin d) (i : Fin m) := exists_rat_btwn
      (sub_lt_self (log |A i j j|) p)
    choose g l t using near
    let a (j i : ℕ) : ℚ := if c : j < d ∧ i < m then g ⟨j,c.1⟩ ⟨i,c.2⟩ else 0
    let Q := tab d (fun j => tab m (a j))
    have eQ (j : Fin d) (i : Fin m) : entryQ Q j i = g j i := by
      rw [entryQ,atQ,show Q = tab d (fun j => tab m (a j)) from rfl,lookup j.isLt,lookup i.isLt]
      simp [a,j.isLt,i.isLt]
    refine ⟨Q,fun j i => by rw [eQ]; exact t j i,?_⟩
    rw [feasible_iff]
    rintro ⟨x,w,k⟩
    obtain ⟨j,c⟩ := Tri.attains (diagCost A x)
    have low := (Tri.lower r h w).trans c.ge
    have m : diagCost A x j - (log (L A)-b) ≤ average x Q j := by
      calc
        _ = ∑ i, x i * (log |A i j j| - (log (L A)-b)) := by
          simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,w.2,one_mul,diagCost]
        _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            ((l j i).le.trans_eq (congrArg (Rat.cast : ℚ → ℝ) (eQ j i).symm)) (w.1 i)
    linarith [k j j.isLt]
  rintro ⟨Q,a,b⟩
  by_contra! z
  obtain ⟨x,w,e⟩ := (Tri.formula r h).1
  apply b
  rw [feasible_iff]
  refine ⟨x,w,fun j hj => ?_⟩
  let y : Fin d := ⟨j,hj⟩
  refine le_trans (b := diagCost A x y) ?_ ((Tri.under _ y).trans (e.le.trans z))
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (a y i).le (w.1 i)


def promise (z : Input) := valid z ∧ regular (read z) ∧ upper (read z)

theorem minorant_iff (z : Input) (Q : ArrayQ) :
    minorant (read z) Q ↔ ∀ j < z.2.1, ∀ i < z.1,
      (entryQ Q j i:ℝ) < log |(cell z i j j:ℝ)| :=
  ⟨fun h j b i c => h ⟨j,b⟩ ⟨i,c⟩,fun h j i => h j j.isLt i i.isLt⟩

theorem semi_minorant {z : X → Input} {U : X → ArrayQ}
    (cz : Computable z) (cu : Computable U) (u : ∀ x, D x → promise (z x)) :
    Semi D fun x => minorant (read (z x)) (U x) := by
  simp only [minorant_iff]
  apply semi_all_lt (by fun_prop)
  apply semi_all_lt (by fun_prop)
  apply Eff.compare (rational_both (centryQ (by fun_prop) (by fun_prop) (by fun_prop))).2
  refine (Both.logarithm (Both.abs (rational_both (ccell (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop)))) ?_).1
  intro t b
  have s := u t.1.1 b.1.1
  exact Tri.abs_pos' s.2.1 s.2.2 ⟨t.2,b.2⟩ ⟨t.1.2,b.1.2⟩

theorem lower_log : Lower promise (fun z => log (L (read z))) := by
  refine Semi.iff (p := fun x : Input × ℚ => ∃ Q, minorant (read x.1) Q ∧
    ¬ feasible x.1.1 (system x.1.1 x.1.2.1 Q x.2)) ?_ ?_
  · apply semi_any
    apply (semi_minorant (fst.comp fst) snd (fun _ => id)).and
    apply semi_of_comp
    apply ComputablePred.not
    apply cfeasible (by fun_prop)
    fun_prop
  intro x h
  let : NeZero x.1.1 := ⟨h.1.1.ne'⟩
  let : NeZero x.1.2.1 := ⟨h.1.2.1.ne'⟩
  exact (lower_iff h.2.1 h.2.2).symm

theorem upper_rate (b : Bool) : Upper valid (fun z => radius b (read z)) :=
  (semi_of_re (D := fun x : Input × ℚ => valid x.1) (re_cut b fst snd)).iff
    (fun _ h => and_iff_right h)

theorem positive {z : Input} (s : promise z) : 0 < L (read z) := by
  let : NeZero z.1 := ⟨s.1.1.ne'⟩
  let : NeZero z.2.1 := ⟨s.1.2.1.ne'⟩
  exact Plane.regular_L s.2.1

theorem both_L : Both promise (fun z => L (read z)) := by
  have b : Upper promise (fun z => log (L (read z))) :=
    (Eff.compare ((upper_rate false).comp (R := fun x : Input × ℚ => promise x.1)
      fst (fun _ h => h.1)) (rational_both snd).exponential.1).iff
        fun _ h => (Real.log_lt_iff_lt_exp (positive h)).symm
  exact (Both.exponential ⟨lower_log,b⟩).congr (fun _ => id) (fun _ h => Real.exp_log (positive h))

end TriTest
open TriTest Eff

theorem prove_triangularAlgorithm :
  let D := fun z => valid z ∧ regular (read z) ∧ upper (read z)
  approximable D (fun z => L (read z)) ∧ onDomain REPred D strict := by
  exact ⟨both_L.approx,Eff.compare ((upper_rate true).comp Computable.id (fun _ b => b.1)) both_L.1⟩

end FeedbackProof
end
