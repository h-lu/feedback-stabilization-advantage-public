module

public import FeedbackRates.Proofs.OrbitDiskMinor

/-!
# Sums of relative rank losses over a single translated family

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Kummer.OrbitDisk
open Matrix Estimate Polynomial LogMatrix Spectrum
open Real (exp log)
open scoped BigOperators
variable {ι κ τ : Type} {D N n m : ℕ} {B H K Y E x r : ℝ}
variable {L : Subgroup G} {g : G} {p q : A[X]} {z w : ℂ} {l : Level}

variable [Fintype ι] [Fintype κ] {T : Matrix ι κ A[X]}

omit [Fintype ι] in
theorem drops {M : Matrix ι κ ℂ} (u : Fin N → ι) (v : Fin N → κ)
    (a : approximates M B K n) (k : 0 ≤ K) :
    ‖(M.submatrix u v).det‖ ≤ exp (expense N B - ↑(N-n)*K) := by
  obtain ⟨X,E,rfl,h,f,e⟩ := a
  have p : (X.submatrix u v).rank ≤ n := (X.rank_submatrix_le u v).trans h
  have q : (X.submatrix u v).rank ≤ N := by simpa using (X.submatrix u v).rank_le_card_width
  have t : defect ((X+E).submatrix u v) B K (N-n) :=
    ⟨X.submatrix u v,E.submatrix u v,rfl,by rw [Fintype.card_fin]; omega,
      fun _ _ => f _ _,fun _ _ => e _ _⟩
  simpa only [Fintype.card_fin] using t.det_bound k

variable [Fintype τ]

def test (T : Matrix ι κ A[X]) (s : τ → G) (g : G) (w : ℂ)
    (B : ℝ) (o : τ → ℕ) (K : τ → ℝ) : Prop :=
  ∀ i, approximates (view T (g*s i) w) B (K i) (o i)

theorem on_disk (u : 2 ≤ r) (h : Level.good r l x) (k : 0 < l.degree)
    (e : ∀ i j, entire (T i j)) (a : ∀ i j, (T i j).natDegree ≤ D)
    (b : ∀ g w, ‖w‖ ≤ 1 → Estimate.bounded (view T g w) B)
    (s : τ → G) (f : G) (z : ℂ) :
    let N := (view T f z).rank
    ∃ (g : G) (w : ℂ), ‖w-x‖ ≤ exp (-Cluster.radius l) ∧
    ∀ (o : τ → ℕ) (K : τ → ℝ), (∀ i, 0 ≤ K i) → test T s g w B o K →
      ∑ i, ↑(N-o i)*K i ≤ Fintype.card τ * N * Cluster.budget r l D N B := by
  let N := (view T f z).rank
  obtain ⟨p,y,v,c,t,d,j,r'⟩ := witness T f z e a b
  obtain ⟨g,w,w',m⟩ := translations c t s (Nat.cast_le (α:=ℝ) |>.mpr d) j u h k
  refine ⟨g,w,w',fun o K a' q => ?_⟩
  have L := m (fun i => ↑(N-o i) * K i) (fun i => by
    rw [r']
    exact drops y v (q i) (a' i))
  refine L.trans_eq ?_
  simp only [expense,Cluster.budget,Nat.cast_mul]
  ring
end Kummer.OrbitDisk
end FeedbackProof
end
