module

public import FeedbackRates.Proofs.PlanarImplication

/-!
# Two-endpoint linear optimization by strict tests on individual rows and pairs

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

variable {f g : ℕ → ℝ} {n : ℕ} {r : ℝ}

def interpolate (a b t : ℝ) := (1-t)*a+t*b

def crosses (a b c d r : ℝ) :=
  b < a ∧ c < d ∧ 0 < (d-c)*(a-r) + (a-b)*(c-r)

def high (n : ℕ) (f g : ℕ → ℝ) (r : ℝ) :=
  ∃ i < n, (r < f i ∧ r < g i) ∨ ∃ j < n, crosses (f i) (g i) (f j) (g j) r

def low (n : ℕ) (f g : ℕ → ℝ) (r : ℝ) :=
  ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ ∀ i < n, interpolate (f i) (g i) q < r

theorem crossed {d : ℝ} (h : crosses a b c d r) :
    ∃ t ∈ Icc (0:ℝ) 1, r < t*a+(1-t)*c ∧ r < t*b+(1-t)*d := by
  obtain ⟨l,m,u⟩ := h
  have p : 0 < (a-b)+(d-c) := by linarith
  let x := (d-c)/((a-b)+(d-c))
  have e : x*((a-b)+(d-c)) = d-c := div_mul_cancel₀ _ p.ne'
  refine ⟨x,⟨div_nonneg (sub_nonneg.mpr m.le) p.le,(div_le_one p).mpr (by linarith)⟩,?_⟩
  constructor
  · apply lt_of_mul_lt_mul_right _ p.le
    linarith only [u,congrArg (fun v => v*a) e,congrArg (fun v => v*c) e]
  apply lt_of_mul_lt_mul_right _ p.le
  linarith only [u,congrArg (fun v => v*b) e,congrArg (fun v => v*d) e]

theorem no_high (h : ¬high n f g r) :
    ∃ t ∈ Icc (0:ℝ) 1, ∀ i < n, interpolate (f i) (g i) t ≤ r := by
  let I := {i : ℕ | i < n ∧ g i < f i}
  let J := {i : ℕ | i < n ∧ f i < g i}
  let l (i : ℕ) := (f i-r)/(f i-g i)
  let u (i : ℕ) := (r-f i)/(g i-f i)
  have si : I.Finite := (finite_Iio n).subset (fun _ a => a.1)
  have sj : J.Finite := (finite_Iio n).subset (fun _ a => a.1)
  have none (i : ℕ) (b : i < n) (v : r < f i) (w : r < g i) : False :=
    h ⟨i,b,Or.inl ⟨v,w⟩⟩
  have sep : ∀ x ∈ insert 0 (l '' I), ∀ y ∈ insert 1 (u '' J), x ≤ y := by
    rintro _ (rfl|⟨i,⟨b,p⟩,rfl⟩) _ (rfl|⟨j,⟨c,q⟩,rfl⟩)
    · exact zero_le_one
    · exact div_nonneg (sub_nonneg.mpr (le_of_not_gt fun v => none j c v (v.trans q)))
        (sub_nonneg.mpr q.le)
    · have a : g i ≤ r := le_of_not_gt fun v => none i b (v.trans p) v
      exact (div_le_one (sub_pos.mpr p)).mpr (by linarith)
    have k : (g j-f j)*(f i-r)+(f i-g i)*(f j-r) ≤ 0 := by
      exact le_of_not_gt fun v => h ⟨i,b,Or.inr ⟨j,c,p,q,v⟩⟩
    exact (div_le_div_iff₀ (sub_pos.mpr p) (sub_pos.mpr q)).mpr (by linarith)
  obtain ⟨t,a,b⟩ := LinearTest.between _ _ ((si.image l).insert 0) ((sj.image u).insert 1) sep
  refine ⟨t,⟨a _ (Or.inl rfl),b _ (Or.inl rfl)⟩,?_⟩
  intro i m
  unfold interpolate
  rcases lt_trichotomy (g i) (f i) with p|p|p
  · have k := (div_le_iff₀ (sub_pos.mpr p)).mp (a _ (Or.inr ⟨i,⟨m,p⟩,rfl⟩))
    linarith
  · have k : f i ≤ r := le_of_not_gt fun v => none i m v (by rwa [p])
    rw [p]; linarith
  have k := (le_div_iff₀ (sub_pos.mpr p)).mp (b _ (Or.inr ⟨i,⟨m,p⟩,rfl⟩))
  linarith

theorem rational_low (i : t ∈ Icc (0:ℝ) 1) (h : ∀ j < n, interpolate (f j) (g j) t < r) :
    low n f g r := by
  rcases i.1.eq_or_lt with e|p
  · exact ⟨0,le_rfl,zero_le_one,by simpa [← e] using h⟩
  rcases i.2.eq_or_lt with e|b
  · exact ⟨1,zero_le_one,le_rfl,by simpa [e] using h⟩
  have a : ∀ᶠ y in 𝓝 t, ∀ j ∈ Finset.range n, interpolate (f j) (g j) y < r := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact (show Continuous (interpolate (f j) (g j)) from by unfold interpolate; fun_prop
      ).continuousAt.eventually_lt_const (h _ (Finset.mem_range.mp hj))
  obtain ⟨l,u,⟨c,d⟩,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp a
  obtain ⟨q,v,w⟩ := exists_rat_btwn ((max_lt p c).trans (lt_min b d))
  obtain ⟨x,y⟩ := max_lt_iff.mp v
  obtain ⟨k,z⟩ := lt_min_iff.mp w
  exact ⟨q,(Rat.cast_pos.mp x).le,by exact_mod_cast k.le,
    fun j hj => s (show (q:ℝ) ∈ Ioo l u from ⟨y,z⟩) j (Finset.mem_range.mpr hj)⟩

end Cut
end FeedbackProof
end
