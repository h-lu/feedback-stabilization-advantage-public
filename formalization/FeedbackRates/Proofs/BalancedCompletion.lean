module

public import FeedbackRates.Proofs.CycleParsing
public import FeedbackRates.Proofs.TestExcludes
public import FeedbackRates.Proofs.Critical

/-!
# Balancing any tested word with a fixed positive suffix

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Mech
open Real (log exp)
variable {a b r s c d' u v x y : ℝ} {i j l n p q : ℕ}

variable {Z Y : ℕ → ℕ} {f g : ℕ → ℝ}

def height (a b : ℝ) (w : Word 2) := a^(w.count 0)*b^(w.count 1)

theorem height_append (a b : ℝ) (w d : Word 2) :
    height a b (w++d) = height a b w * height a b d := by
  simp only [height,List.count_append,pow_add]; ring

theorem height_pow (a b : ℝ) (w : Word 2) (n : ℕ) :
    height a b (repeatWord w n) = height a b w ^ n := by
  induction n with
  | zero => simp [repeatWord,height]
  | succ n ih =>
    rw [repeatWord,List.replicate_succ,List.flatten_cons,height_append,pow_succ']
    rw [repeatWord] at ih
    rw [ih]

theorem opening (pp : 0 < p) (pq : 0 < q) (e : a^p*b^q = 1) (w : Word 2) :
    ∃ Z : Word 2, (∃ d, Z = d ++ [1]) ∧ height a b (w++Z) = 1 := by
  let n := w.length+1
  have large (i : Fin 2) {j : ℕ} (h : 0 < j) : w.count i < n*j :=
    ((List.count_le_length (a := i) (l := w)).trans_lt (Nat.lt_succ_self _)).trans_le
      (Nat.le_mul_of_pos_right _ h)
  let Z : Word 2 := List.replicate (n*p-w.count 0) 0 ++ List.replicate (n*q-w.count 1) 1
  refine ⟨Z,?_,?_⟩
  · obtain ⟨m,t⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.sub_pos_of_lt (large 1 pq)).ne'
    unfold Z
    rw [t,List.replicate_succ',← List.append_assoc]
    exact ⟨_,rfl⟩
  simp [Z,height,List.count_replicate,Nat.add_sub_of_le (large 0 pp).le,
    Nat.add_sub_of_le (large 1 pq).le]
  rw [mul_comm n p,mul_comm n q,pow_mul,pow_mul,← mul_pow,e,one_pow]

theorem height_diag (a b r s c d' u v : ℝ) (w : Word 2) :
    let T := chart a b r s c d' u v
    prod T w 0 0 = height a b w ∧ prod T w 1 1 = height r s w ∧ prod T w 2 2 = 1 := by
  simp only [diag_pair (chart_upper a b r s c d' u v)]
  simp [chart,duo,height]

theorem chart_pos (h : seriesData a b r s) (c d' u v : ℝ) :
    positiveTri (chart a b r s c d' u v) := by
  have l (i j) : 0 < chart a b r s c d' u v i j j := by
    fin_cases i <;> fin_cases j <;> simp [chart,duo,h.pa,h.pb,h.pr,h.ps]
  exact ⟨chart_upper _ _ _ _ _ _ _ _,Tri.regular_diag (chart_upper _ _ _ _ _ _ _ _)
    (fun i j => (l i j).ne'),l⟩

theorem chart_D (a b r s c d' u v : ℝ) (w : Word 2) :
    Couple.D (chart a b r s c d' u v) 0 2 w = prod (chart a b r s c d' u v) w := by
  ext i j
  simp [Couple.D,Couple.keep,Couple.mask,Couple.fraction,(height_diag a b r s c d' u v w).2.2,
    show ∀ i : Fin 3, i ≤ 2 from fun i => by omega]

theorem chart_top (a b r s c d' u v : ℝ) (w : Word 2) :
    Couple.ratio (chart a b r s c d' u v) 0 2 w = height a b w := by
  rw [← Couple.first,chart_D,(height_diag a b r s c d' u v w).1]

theorem chart_dom (a b r s c d' u v : ℝ) (w : Word 2)
    (h : 0 < height r s w) (l : height r s w < min (height a b w) 1) :
    dominant (chart a b r s c d' u v) 0 2 w := by
  intro i n k
  obtain ⟨x,y,z⟩ := height_diag a b r s c d' u v w
  rw [show i = 1 by omega,x,y,z,abs_of_pos h,abs_one]
  exact l.trans_le (min_le_min (le_abs_self _) le_rfl)

def displacement (M : Mat 3) := M 0 2 * (1-M 1 1) + M 0 1 * M 1 2

theorem gainless_period (h : seriesData a b r s) (m : if r = 1 then d' = 0 else c = 0)
    {σ : ℝ} (k : ∀ x ∈ interval a b r s, 0 ≤ σ*(v + u*amp r c d'*x))
    {w : Word 2} (e : ∃ d, w = d ++ [1]) (l : height a b w = 1) :
    0 ≤ σ * displacement (prod (chart a b r s c d' u v) w) := by
  obtain ⟨Z,t,g⟩ := parse e
  let p := w.count 0
  let q := w.count 1
  have z : Spin a b r s p q Z := ⟨h,t,(balance_iff h p q).mpr l⟩
  obtain ⟨f,y⟩ := z.track
  have d := play (u := u) (v := v) h m t y q 0
  rw [t.last,z.power,zero_add,one_mul,z.trans_eq y,show f q=f 0 by simpa using y.periodic 0,
    ← show w = groups Z q from g] at d
  let T := prod (chart a b r s c d' u v) w
  let b' := amp r c d'*liftO r s (f 0)
  let x := total a b q Z * (v + u*amp r c d'*value a b r s p q Z)
  have d₀ : T 0 1 * b' + T 0 2 = x := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,point] using congrFun d 0
  have d₁ : T 1 1 * b' + T 1 2 = b' := by
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,point] using congrFun d 1
  have a₁ : T 1 1 = s^q*r^p := (height_diag a b r s c d' u v w).2.1.trans (mul_comm _ _)
  have q' : displacement T = x*(1-T 1 1) := by
    rw [displacement,← d₀,show T 1 2 = b'-T 1 1*b' by linarith]
    ring
  have w' : 0 ≤ σ*x := by
    unfold x; rw [mul_left_comm]
    exact mul_nonneg z.total_pos.le (k _ z.mem)
  rw [show displacement (prod _ w) = _ from q',← mul_assoc]
  exact mul_nonneg w' (sub_nonneg.mpr (a₁.trans_lt z.decay).le)

end Mech
end FeedbackProof
end
