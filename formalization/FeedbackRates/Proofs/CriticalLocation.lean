module

public import FeedbackRates.Proofs.Critical
public import FeedbackRates.Proofs.LogarithmicCuts
public import FeedbackRates.Proofs.DecisionCases

/-!
# An open test for locating the two critical indices in an arbitrary dimension

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Locate
open Eff Computable
open Real (log)
variable {X : Type} [Primcodable X] {H : X → Prop} {z : Input} {a b j : ℕ}

def active (z : Input) (a b : ℕ) :=
  ∃ i k, critical (suppliedPair z) i k ∧ i.val = a ∧ k.val = b

theorem identify {A : Family 2 d} {i k i' k' : Fin d}
    (h : critical A i k) (t : critical A i' k') : i = i' ∧ k = k' := by
  rcases h with ⟨_,_,l,p,_,_,e,_,_,_,_,u⟩
  rcases t with ⟨_,_,m,q,_,f,_,_,_,g,v,_⟩
  rw [e q f] at g v
  have y : i' = i ∨ i' = k := by
    by_contra! s
    exact (u i' s.1 s.2).ne g
  have w : k' = i ∨ k' = k := by
    by_contra! s
    exact (u k' s.1 s.2).ne v
  omega

theorem unique {c e : ℕ} (h : active z a b) (g : active z c e) : a = c ∧ b = e := by
  obtain ⟨i,k,h,rfl,rfl⟩ := h
  obtain ⟨n,l,g,rfl,rfl⟩ := g
  obtain ⟨rfl,rfl⟩ := identify h g
  exact ⟨rfl,rfl⟩

theorem basic (h : criticalData z) : regular (suppliedPair z) ∧ upper (suppliedPair z) := by
  obtain ⟨a,b,k⟩ := h.2
  exact ⟨k.1,k.2.1⟩

theorem strict_pair {d : ℕ} (h : pairData d z) :
    strict z ↔ F (pairAt d z) < L (pairAt d z) := by
  rcases z with ⟨m,n,w⟩
  simp only [pairData] at h
  obtain ⟨rfl,rfl,_⟩ := h
  rfl

theorem equal_pair {d : ℕ} (h : pairData d z) :
    FeedbackProof.equal z ↔ F (pairAt d z) = L (pairAt d z) := by
  rcases z with ⟨m,n,w⟩
  simp only [pairData] at h
  obtain ⟨rfl,rfl,_⟩ := h
  rfl

theorem valid_critical (h : criticalData z) : TriTest.promise z := by
  rcases z with ⟨m,n,w⟩
  obtain ⟨⟨rfl,_,l⟩,a,b,c⟩ := h
  obtain ⟨r,t,_,p,_,_,_,j,_⟩ := c
  refine ⟨⟨by norm_num,Nat.zero_lt_of_lt a.isLt,l,?_⟩,r,t⟩
  have v : suppliedPair (2,n,w) 0 ≠ suppliedPair (2,n,w) 1 := by
    intro e
    apply j
    rw [Tri.line_zero,Tri.line_one,e]
  change Function.Injective (suppliedPair (2,n,w))
  intro i k e
  fin_cases i <;> fin_cases k <;> first | rfl | exact (v e).elim | exact (v e.symm).elim

theorem strict_search : Semi criticalData strict :=
  (show Semi TriTest.promise strict from prove_triangularAlgorithm.2).comp Computable.id
    (fun _ => valid_critical)

def value (z : Input) (i j : ℕ) := log |entry z i j j|
def slope (z : Input) (j : ℕ) := value z 1 j - value z 0 j
def scale (z : Input) (a b : ℕ) := (slope z a - slope z b)^2
def time (z : Input) (a b : ℕ) := (value z 0 b - value z 0 a) * (slope z a - slope z b)
def height (z : Input) (a b j : ℕ) := scale z a b * value z 0 j + time z a b * slope z j
def test (z : Input) (a b : ℕ) :=
  ((slope z a < 0 ∧ 0 < slope z b) ∨ (0 < slope z a ∧ slope z b < 0)) ∧
  0 < time z a b ∧ time z a b < scale z a b ∧
  ∀ j < z.2.1, j = a ∨ j = b ∨ height z a b j < height z a b a

theorem height_eq {p : ℝ} (j : Fin z.2.1) (e : time z a b = p * scale z a b) :
    height z a b j = scale z a b * line (suppliedPair z) j p := by
  rw [height,e]
  change _ = scale z a b * ((1-p)*value z 0 j + p * value z 1 j)
  unfold slope
  ring

theorem incline (i : Fin z.2.1) : slope z i = Couple.slope (suppliedPair z) i := by
  rw [Couple.slope,Tri.line_zero,Tri.line_one]
  rfl


theorem test_iff (h : criticalData z) :
    active z a b ↔ (a < b ∧ b < z.2.1) ∧ test z a b := by
  constructor
  · rintro ⟨i,k,g,rfl,rfl⟩
    let : NeZero z.2.1 := ⟨(Nat.zero_lt_of_lt i.isLt).ne'⟩
    obtain ⟨p,c⟩ := Couple.meet g
    have f : time z i k = p * scale z i k := by
      have b := c.compare 0
      rw [Tri.line_zero,Tri.line_zero,zero_sub,← incline,← incline] at b
      change value z 0 i - value z 0 k = _ at b
      have e : value z 0 k - value z 0 i = p*(slope z i-slope z k) := by linarith
      rw [time,e,scale,pow_two,mul_assoc]
    have y : 0 < scale z i k := by
      rw [scale,incline,incline]
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr c.slopes)
    refine ⟨⟨c.lt,k.isLt⟩,?_,?_,?_,?_⟩
    · rw [incline,incline]
      exact c.opp.symm
    · rw [f]; exact mul_pos c.inter.1 y
    · rw [f]; exact mul_lt_of_lt_one_left y c.inter.2
    intro j hj
    by_cases ji : j = i
    · exact Or.inl ji
    by_cases jk : j = k
    · exact Or.inr (Or.inl jk)
    right; right
    rw [height_eq ⟨j,hj⟩ f,height_eq i f,c.at_a]
    exact mul_lt_mul_of_pos_left (c.other _ (fun e => ji (congrArg Fin.val e))
      (fun e => jk (congrArg Fin.val e))) y
  rintro ⟨⟨ab,b'⟩,op,t,u,w⟩
  let : NeZero z.2.1 := ⟨(Nat.zero_lt_of_lt b').ne'⟩
  let i : Fin z.2.1 := ⟨a,ab.trans b'⟩
  let k : Fin z.2.1 := ⟨b,b'⟩
  let p := time z a b / scale z a b
  have pos := t.trans u
  have e : time z a b = p * scale z a b := (div_mul_cancel₀ _ pos.ne').symm
  obtain ⟨r,l⟩ := basic h
  refine ⟨i,k,(Tri.recognize r l ab (p := p)
    ⟨div_pos t pos,(div_lt_one pos).mpr u⟩ ?_ ?_ ?_).1,rfl,rfl⟩
  · rw [← mul_right_inj' pos.ne',← height_eq i e,← height_eq k e]
    change height z a b a = height z a b b
    unfold height scale time
    ring
  · change slope z i < 0 ∧ 0 < slope z k ∨ 0 < slope z i ∧ slope z k < 0 at op
    simpa only [incline,Couple.slope,sub_neg,sub_pos] using op
  intro j ji jk
  have q := ((w j j.isLt).resolve_left (fun e => ji (Fin.ext e))).resolve_left
    (fun e => jk (Fin.ext e))
  rw [height_eq j e,height_eq i e] at q
  exact lt_of_mul_lt_mul_left q pos.le

end Locate
end FeedbackProof
end
