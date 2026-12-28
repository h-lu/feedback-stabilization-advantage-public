module

public import FeedbackRates.Proofs.ReaderData
public import FeedbackRates.Proofs.Ceiling

/-!
# Packaging fixed-length planar products into single instructions

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Stack
variable {S I J : Type} {n h t p l : ℕ}

variable {s : ℕ}

def decode (n s : ℕ) : Fin (n^s) ≃ (Fin s → Fin n) :=
  Fintype.equivOfCardEq (by simp)

def chunk (A : Family n d) (s : ℕ) : Family (n^s) d :=
  fun i => prod A (List.ofFn (decode n s i))

theorem chunk_all (A : Family n d) (w : Word (n^s)) :
    ∃ v : Word n, v.length = w.length*s ∧ prod (chunk A s) w = prod A v := by
  induction w with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons i w ih =>
    obtain ⟨v,e,b⟩ := ih
    exact ⟨List.ofFn (decode n s i) ++ v,by simp [e,Nat.succ_mul,add_comm],
      by rw [prod_append,prod_cons,b];rfl⟩

theorem chunk_one (A : Family n d) (u : Word n) (hu : u.length = s) :
    ∃ i, chunk A s i = prod A u := by
  subst s
  exact ⟨(decode n _).symm u.get,by simp [chunk]⟩

theorem chunk_onto (A : Family n d) (v : Word n) (e : v.length = t*s) :
    ∃ w : Word (n^s), w.length = t ∧ prod (chunk A s) w = prod A v := by
  induction t generalizing v with
  | zero =>
    have g : v = [] := List.length_eq_zero_iff.mp (by simpa using e)
    exact ⟨[],rfl,by simp [g]⟩
  | succ t ih =>
    rw [Nat.succ_mul] at e
    obtain ⟨i,b⟩ := chunk_one A (v.take s) (show (v.take s).length = s by
      rw [List.length_take,min_eq_left (by omega)])
    obtain ⟨w,a,g⟩ := ih (v.drop s) (by rw [List.length_drop];omega)
    exact ⟨i :: w,by rw [List.length_cons,a],by
      rw [prod_cons,b,g,← prod_append,List.take_append_drop]⟩

theorem rational_chunk {A : Family n d} (h : rational A) (s : ℕ) : rational (chunk A s) := by
  intro i j k
  have b := exact_play (A := fun _ : ℕ => A) (Eff.Exact.fixed h)
    (List.ofFn (decode n s i)) j k
  obtain ⟨f,_,g⟩ := b
  have u : play A (List.ofFn (decode n s i)) = chunk A s i := by
    simpa [chunk] using play_map A id (List.ofFn (decode n s i))
  exact ⟨f 0,by rw [← u]; exact (g 0).symm⟩

variable {γ : ℝ}

theorem between_powers (a : 1 < γ) (h : γ < (m:ℝ)) :
    ∃ t n : ℕ, 0 < t ∧ 2 ≤ n ∧ γ^t < (n:ℝ) ∧ n < m^t := by
  obtain ⟨t,b,p⟩ := ((geometric_lt (zero_le_one.trans a.le) h 2).and
    (eventually_gt_atTop 0)).exists
  have e := one_lt_pow₀ a p.ne'
  have g : (2:ℝ) < ↑(m^t) := by push_cast;linarith
  have d : 2 < m^t := by exact_mod_cast g
  refine ⟨t,m^t-1,p,by omega,?_,by omega⟩
  rw [Nat.cast_sub (by omega : 1 ≤ m^t)]
  push_cast
  linarith

theorem room (h p : ℕ) (pt : 0 < t) (a : 2 ≤ n) (b : n < m^t) (pm : 0 < m) :
    ∃ s : ℕ, 2 ≤ s ∧ h + 1 + p*n^s ≤ m^(t*s-2) := by
  let C := (h + 1 + p) * m^2
  obtain ⟨s,g,l⟩ := ((geometric_lt (by positivity : (0:ℝ) ≤ n)
    (by exact_mod_cast b : (n:ℝ) < ↑(m^t)) C).and (eventually_ge_atTop 2)).exists
  have e : C * n^s < (m^t)^s := by exact_mod_cast g
  refine ⟨s,l,Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < m^2)⟩
  rw [Nat.pow_sub_mul_pow m (by nlinarith : 2 ≤ t*s),pow_mul]
  have u : 1 ≤ n^s := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ ((h+1)*n^s + p*n^s) * m^2 :=
      Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ u) _)
    _ = C*n^s := by dsimp only [C];ring
    _ ≤ _ := e.le

end Stack
end FeedbackProof
end
