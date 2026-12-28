module

public import FeedbackRates.Proofs.TriMin
public import FeedbackRates.Proofs.RealFinite
public import FeedbackRates.Proofs.RadiusTest

/-!
# Feasibility of a rational matrix of frequency constraints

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

def totalRow (m : ℕ) (u : ℚ) : Row := -u :: tab m (fun _ => u)

def system (m d : ℕ) (Q : ArrayQ) (q : ℚ) : System :=
  totalRow m 1 :: totalRow m (-1) ::
    ((List.range m).map (fun i => cut m (idQ m) i 0 1) ++
    (List.range d).map (fun j => cut m Q j q (-1)))

def average (p : Vec m) (Q : ArrayQ) (j : ℕ) :=
  ∑ i : Fin m, p i * (entryQ Q j i : ℝ)

theorem val_total (u : ℚ) (x : ℕ → ℝ) :
    val m (totalRow m u) x = -(u:ℝ) + (u:ℝ) * ∑ i : Fin m, front m x i := by
  rw [val,← Fin.sum_univ_eq_sum_range,Finset.mul_sum]
  congr 1
  · simp [atQ,totalRow]
  exact Finset.sum_congr rfl fun i _ => by
    simp [rate,atQ,totalRow,lookup i.isLt,front]

theorem val_price (j : ℕ) (x : ℕ → ℝ) :
    val m (cut m Q j q (-1)) x = (q:ℝ) - average (front m x) Q j := by
  rw [val,← Fin.sum_univ_eq_sum_range,sub_eq_add_neg,average,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    simp [rate,atQ,cut,lookup i.isLt,front,mul_comm]

theorem system_iff (m d : ℕ) (Q : ArrayQ) (q : ℚ) (x : ℕ → ℝ) :
    (∀ r ∈ system m d Q q, 0 ≤ val m r x) ↔
      front m x ∈ frequencies m ∧ ∀ j < d, average (front m x) Q j ≤ q := by
  simp only [system,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_map,
    List.mem_range,val_total,val_price,sub_nonneg]
  have e (i : Fin m) : (0 ≤ val m (cut m (idQ m) i 0 1) x) ↔ 0 ≤ front m x i := by
    rw [val_cut (unit_realizes m) i]
    simp
  push_cast
  constructor
  · rintro ⟨l,h,b,c⟩
    exact ⟨⟨fun i => (e i).mp (b i i.isLt),by linarith⟩,c⟩
  rintro ⟨⟨b,t⟩,c⟩
  exact ⟨by linarith,by linarith,fun i hi => (e ⟨i,hi⟩).mpr (b _),c⟩

theorem feasible_iff (m d : ℕ) (Q : ArrayQ) (q : ℚ) :
    feasible m (system m d Q q) ↔
      ∃ p ∈ frequencies m, ∀ j < d, average p Q j ≤ q := by
  simp only [feasible,system_iff]
  refine ⟨fun ⟨_,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨p,h⟩
  let x (i : ℕ) := if hi : i < m then p ⟨i,hi⟩ else 0
  have e : front m x = p := by ext i; simp [front,x,i.isLt]
  exact ⟨x,by rwa [e]⟩

variable {s t : X → ℕ} {a : X → ℚ} {U : X → ArrayQ}

@[fun_prop] theorem ctotalRow (hs : Computable s) (ha : Computable a) :
    Computable fun x => totalRow (s x) (a x) :=
  Eff.cons (qNeg ha) (table (g := fun x _ => a x) hs (by fun_prop))

@[fun_prop] theorem csystem (hs : Computable s) (ht : Computable t)
    (hu : Computable U) (ha : Computable a) :
    Computable fun x => system (s x) (t x) (U x) (a x) := by
  unfold system
  apply Eff.cons (by fun_prop)
  apply Eff.cons (by fun_prop)
  apply Eff.append
  · apply Eff.map (by fun_prop)
    fun_prop
  apply Eff.map (by fun_prop)
  fun_prop

end TriTest
end FeedbackProof
end
