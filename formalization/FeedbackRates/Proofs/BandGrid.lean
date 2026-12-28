module

public import FeedbackRates.Proofs.BandWidth
public import FeedbackRates.Proofs.QuadraticTables

/-!
# Centered integral coordinates for the two logarithmic relations

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer
open Real (exp log)
open scoped ComplexConjugate
open LogMatrix

variable {ι κ : Type} {n N D : ℕ} {x y α β : ℝ}

variable {z w : A} {r : ι → A} {t : ι → ℝ}

namespace Band
open Matrix Estimate
variable {X τ υ : Type} {H L : Subgroup G} {B K Y R C δ σ : ℝ}

variable [Fintype ι] {a : ι → ℤ} {s : Finset X} {w : X → ι → ℤ}

variable [DecidableEq ι] {q : Shape ι} {Δ : Type} [Fintype Δ]

abbrev Grid (n : ℕ) := Shape.Box n × Shape.Box n

def signed (i : Fin n) : ℤ := (i.val : ℤ)-i.rev.val

omit [Fintype ι] [DecidableEq ι] in
theorem signed_rev (i : Fin n) : signed i.rev = -signed i := by
  rw [signed,signed,Fin.rev_rev,neg_sub]

omit [Fintype ι] [DecidableEq ι] in
theorem signed_range (i : Fin n) : (signed i).natAbs ≤ n := by
  unfold signed
  have := i.rev.isLt
  omega

def term (a : ι) (i j : Fin n) (l : ι) : ℤ := if l = a then signed i * j.val else 0

omit [Fintype ι] in
theorem term_rev (a : ι) (i j : Fin n) (l : ι) :
    term a i.rev j l = -term a i j l := by
  unfold term
  rw [signed_rev]
  split <;> ring

omit [Fintype ι] in
theorem term_le (a : ι) (i j : Fin n) (l : ι) : (term a i j l).natAbs ≤ n*n := by
  unfold term
  split
  · rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul (signed_range _) j.isLt.le
  simp

def symbol (q : Shape ι) (x : Grid n) (l : ι) :=
  term q.a x.1.1 x.2.1 l + term q.c x.1.2 x.2.1 l +
  term q.d x.1.1 x.2.2 l + term q.b x.1.2 x.2.2 l

omit [Fintype ι] in
theorem grid_balanced (q : Shape ι) (n : ℕ) : balanced n (4*n) (symbol q (n:=n)) := by
  constructor
  · intro x i
    unfold symbol
    rw [mul_assoc]
    have := term_le q.a x.1.1 x.2.1 i
    have := term_le q.c x.1.2 x.2.1 i
    have := term_le q.d x.1.1 x.2.2 i
    have := term_le q.b x.1.2 x.2.2 i
    omega
  refine ⟨Equiv.prodCongr (Equiv.prodCongr Fin.revPerm Fin.revPerm) (Equiv.refl _),
    fun x i => ?_⟩
  change term q.a x.1.1.rev x.2.1 i + term q.c x.1.2.rev x.2.1 i +
    term q.d x.1.1.rev x.2.2 i + term q.b x.1.2.rev x.2.2 i = _
  rw [term_rev,term_rev,term_rev,term_rev,symbol]
  ring

def first (q : Shape ι) (t : ι → ℝ) (x : Shape.Box n) :=
  (signed x.1:ℝ)*t q.a + (signed x.2:ℝ)*t q.c

def second (q : Shape ι) (t : ι → ℝ) (x : Shape.Box n) :=
  q.args t n x

end Band

end Kummer
end FeedbackProof
end
