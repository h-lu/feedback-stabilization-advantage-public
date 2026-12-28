module

public import FeedbackRates.Proofs.TwoScores
public import FeedbackRates.Proofs.SplitTest

/-!
# Strict comparison with the simplex value and the opposite face value

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cut
open Eff Computable Plane
open Real (log exp)
variable {X Y : Type} [Primcodable X] [Primcodable Y] {D : X → Prop}
  {A B : Family 2 2} {G : Family m 2} {a b c t u v : ℝ}

open Split
variable {r : Fin 2 → Vec k} {θ η : Weight k} {n : ℕ}

def atom (k j : ℕ) : Weight k :=
  if h : j < k then (0,axis ⟨j,h⟩) else vertex k

def rowScore (A : Family 2 2) (r : Fin 2 → Vec k) (a : ℝ) (j : ℕ) :=
  avg (Split.line A r (atom k j)) a

theorem atom_face {j : ℕ} (b : j < k) : atom k j ∈ face k := by
  simp [atom,b,face,simplex,axis,Pi.single_apply]
  intro i; split <;> simp

theorem atom_mem (k j : ℕ) : atom k j ∈ simplex k := by
  by_cases h : j < k
  · exact (atom_face h).1
  simpa [atom,h] using vertex_mem k

theorem row_vertex (A : Family 2 2) (r : Fin 2 → Vec k) (a : ℝ) {j : ℕ} (h : k ≤ j) :
    rowScore A r a j = avg (costs A) a := by
  simp [rowScore,atom,h.not_gt,line_vertex]

theorem row_extra (A : Family 2 2) (r : Fin 2 → Vec k) (a : ℝ) (j : Fin k) :
    rowScore A r a j = avg (fun i => log (r i j)) a := by
  have h (i) : Split.line A r (atom k j) i = log (r i j) := by
    simp [Split.line,atom,j.isLt,scalarCost,axis,Pi.single_apply]
  simp only [rowScore,avg,h]

def weightSum (θ : Weight k) (f : ℕ → ℝ) := θ.1 * f k + ∑ j : Fin k, θ.2 j * f j

theorem row_sum (A : Family 2 2) (r : Fin 2 → Vec k) (a : ℝ) (θ : Weight k) :
    avg (Split.line A r θ) a = weightSum θ (rowScore A r a) := by
  simp only [weightSum,row_vertex A r a le_rfl,row_extra,avg,Split.line,scalarCost,
    mul_add,Finset.mul_sum]
  rw [add_add_add_comm]
  congr 1
  · ring
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem weight_linear (θ : Weight k) (f g : ℕ → ℝ) (t : ℝ) :
    interpolate (weightSum θ f) (weightSum θ g) t =
      weightSum θ (fun i => interpolate (f i) (g i) t) := by
  simp only [weightSum,interpolate,mul_add,Finset.mul_sum]
  rw [add_add_add_comm]
  congr 1
  · ring
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; ring

theorem weight_le {f : ℕ → ℝ} (m : θ ∈ simplex k) (p : θ.1 = 0 ∨ f k ≤ u)
    (b : ∀ i < k, f i ≤ u) : weightSum θ f ≤ u := by
  have a : θ.1*f k ≤ θ.1*u := by
    rcases p with h|h
    · simp [h]
    exact mul_le_mul_of_nonneg_left h m.1
  change θ.1*f k + _ ≤ _
  calc
    _ ≤ θ.1*u + ∑ i : Fin k, θ.2 i*u :=
      add_le_add a (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (b i i.isLt) (m.2.1 i))
    _ = _ := by rw [← Finset.sum_mul,← add_mul,m.2.2,one_mul]

theorem envelope_le (θ : Weight k) (h : θ ∈ simplex k) (i : t ∈ Icc (0:ℝ) 1)
    (l : ∀ j < k, interpolate (rowScore A r a j) (rowScore A r b j) t ≤ u)
    (p : θ.1 = 0 ∨ interpolate (rowScore A r a k) (rowScore A r b k) t ≤ u) :
    envelope A r a b θ ≤ u := by
  let x := avg (Split.line A r θ) a
  let y := avg (Split.line A r θ) b
  have e : min x y ≤ interpolate x y t := by
    unfold interpolate
    linarith only [mul_le_mul_of_nonneg_left (min_le_left x y) (sub_nonneg.mpr i.2),
      mul_le_mul_of_nonneg_left (min_le_right x y) i.1]
  refine e.trans ?_
  unfold x y
  rw [row_sum,row_sum,weight_linear]
  exact weight_le (f := fun j => interpolate (rowScore A r a j) (rowScore A r b j) t) h p l

theorem high_witness {S : Set (Weight k)}
    (h : ∀ i < n, ∀ j < n, ∀ t ∈ Icc (0:ℝ) 1, mix t (atom k i) (atom k j) ∈ S)
    (p : high n (rowScore A r a) (rowScore A r b) u) :
    ∃ θ ∈ S, u < envelope A r a b θ := by
  obtain ⟨i,l,e⟩ := p
  have suff (j : ℕ) (z : j < n) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
      (a' : u < t*rowScore A r a i + (1-t)*rowScore A r a j)
      (b' : u < t*rowScore A r b i + (1-t)*rowScore A r b j) :
      ∃ θ ∈ S, u < envelope A r a b θ := by
    refine ⟨_,h i l j z t ht,?_⟩
    change u < min (avg (Split.line A r _) a) (avg (Split.line A r _) b)
    rw [mixed_avg,mixed_avg]
    exact lt_min a' b'
  rcases e with ⟨a',b'⟩|⟨j,z,c⟩
  · exact suff i l 1 ⟨zero_le_one,le_rfl⟩ (by simpa) (by simpa)
  obtain ⟨t,ht,c,d⟩ := crossed c
  exact suff j z t ht c d


theorem high_iff (h : IsGreatest (envelope A r a b '' simplex k) v) :
    high (k+1) (rowScore A r a) (rowScore A r b) u ↔ u < v := by
  constructor
  · intro p
    obtain ⟨θ,m,l⟩ := high_witness (S := simplex k)
      (fun _ _ _ _ _ ht => mix_mem (atom_mem _ _) (atom_mem _ _) ht) p
    exact l.trans_le (h.2 ⟨θ,m,rfl⟩)
  intro l
  by_contra n
  obtain ⟨t,ht,c⟩ := no_high n
  obtain ⟨θ,m,rfl⟩ := h.1
  exact l.not_ge (envelope_le θ m ht (fun _ i => c _ (Nat.lt_succ_of_lt i))
    (Or.inr (c k (Nat.lt_succ_self k))))

theorem low_iff (hk : 0 < k) (h : IsGreatest (envelope A r a b '' face k) v) :
    low k (rowScore A r a) (rowScore A r b) u ↔ v < u := by
  constructor
  · rintro ⟨q,p,l,c⟩
    obtain ⟨θ,⟨m,e⟩,rfl⟩ := h.1
    have i : (q:ℝ) ∈ Icc (0:ℝ) 1 := ⟨by exact_mod_cast p,by exact_mod_cast l⟩
    obtain ⟨j,bj,t⟩ := (Finset.range k).exists_max_image
      (fun j => interpolate (rowScore A r a j) (rowScore A r b j) q) ⟨0,Finset.mem_range.mpr hk⟩
    exact (envelope_le θ m i (fun j hj => t j (Finset.mem_range.mpr hj))
      (Or.inl e)).trans_lt (c _ (Finset.mem_range.mp bj))
  intro l
  have n : ¬high k (rowScore A r a) (rowScore A r b) v := by
    intro p
    have m : ∀ i < k, ∀ j < k, ∀ t ∈ Icc (0:ℝ) 1, mix t (atom k i) (atom k j) ∈ face k := by
      intro i hi j hj t ht
      exact ⟨mix_mem (atom_mem _ _) (atom_mem _ _) ht,by
        simp only [mix,(atom_face hi).2,(atom_face hj).2,mul_zero,add_zero]⟩
    obtain ⟨θ,w,g⟩ := high_witness m p
    exact g.not_ge (h.2 ⟨θ,w,rfl⟩)
  obtain ⟨t,ht,c⟩ := no_high n
  exact rational_low ht (fun _ hj => (c _ hj).trans_lt l)

theorem split_rational (hk : 0 < k)
    (h : IsGreatest (envelope A r a b '' simplex k) v)
    (g : IsGreatest (envelope A r a b '' face k) u) {P : Prop} :
    (∃ q : ℚ, low k (rowScore A r a) (rowScore A r b) q ∧
      high (k+1) (rowScore A r a) (rowScore A r b) q ∧
      (min (avg (costs A) a) (avg (costs A) b) < q ∨ P)) ↔
      u < v ∧ (envelope A r a b (vertex k) < v ∨ P) := by
  have e : envelope A r a b (vertex k) = min (avg (costs A) a) (avg (costs A) b) := by
    change min (avg (Split.line A r (vertex k)) a) (avg (Split.line A r (vertex k)) b) = _
    rw [line_vertex]
  simp only [e,high_iff h,low_iff hk g]
  constructor
  · rintro ⟨q,l,c,s⟩
    exact ⟨l.trans c,s.imp_left fun t => t.trans c⟩
  rintro ⟨l,s|p⟩
  · obtain ⟨q,hq,rq⟩ := exists_rat_btwn (max_lt l s)
    exact ⟨q,(max_lt_iff.mp hq).1,rq,Or.inl (max_lt_iff.mp hq).2⟩
  obtain ⟨q,hq,rq⟩ := exists_rat_btwn l
  exact ⟨q,hq,rq,Or.inr p⟩

end Cut
end FeedbackProof
end
