module

public import FeedbackRates.Proofs.ConeCompact

/-!
# The subtractive continued fraction map excludes a finite set of exceptional limits

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Cone
open AddMonoidAlgebra
open scoped Pointwise
variable {R : Type} [CommRing R] {ι : Type} {i j k : Point} {n N D : ℕ}

open Real (exp log)
variable {s : ℕ → Datum} {a v b c H : ℝ} {P : Pattern D} {F : Poly}

/-- Action on the ratio of the two positive errors. -/
def shift (x : ℝ) := if 1 < x then x - 1 else x / (1-x)

theorem shift_local (u : Irrational a) (p : 0 < a) :
    ContinuousAt shift a ∧ ∀ᶠ x in 𝓝 a, |x-a| ≤ |shift x - shift a| := by
  rcases u.ne_one.lt_or_gt with l|l
  · have eq : (fun x => x / (1-x)) =ᶠ[𝓝 a] shift := by
      filter_upwards [gt_mem_nhds l] with x hx
      exact (ite_eq_right (not_lt.mpr (le_of_lt hx))).symm
    have g : ContinuousAt (fun x : ℝ => x / (1-x)) a :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_pos.mpr l).ne'
    refine ⟨g.congr eq,?_⟩
    filter_upwards [gt_mem_nhds l,lt_mem_nhds p,eq] with x hx px e
    change x < 1 at hx
    change 0 < x at px
    have q := sub_pos.mpr hx
    have r := sub_pos.mpr l
    rw [← e,← eq.eq_of_nhds,show x / (1-x) - a / (1-a) = (x-a)/((1-x)*(1-a)) by
      field_simp; ring,abs_div,abs_of_pos (mul_pos q r),le_div_iff₀ (mul_pos q r)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((mul_le_of_le_one_left r.le (by linarith)).trans (by linarith))
  have eq : (fun x => x - 1) =ᶠ[𝓝 a] shift := by
    filter_upwards [lt_mem_nhds l] with x hx
    exact (ite_eq_left (show 1 < x from hx)).symm
  refine ⟨(continuousAt_id.sub continuousAt_const).congr eq,?_⟩
  filter_upwards [eq] with x e
  rw [← e,← eq.eq_of_nhds,sub_sub_sub_cancel_right]

theorem shift_dist (u : Irrational a) (p : 0 < a) (x : ℝ) :
    ∀ᶠ y in 𝓝 a, |y-a| ≤ |shift y - x| := by
  obtain ⟨g,h⟩ := shift_local u p
  by_cases e : shift a = x
  · rwa [← e]
  have l : Tendsto (fun y => |y-a|) (𝓝 a) (𝓝 |a-a|) :=
    (tendsto_id.sub_const a).abs
  exact (l.eventually_lt (g.tendsto.sub_const x).abs
    (by rw [sub_self,abs_zero]; exact abs_pos.mpr (sub_ne_zero.mpr e))).mono fun _ k => k.le

variable {t : PairSeq}

theorem Limits.propagate (h : Limits t b c H)
    (e : ∀ n, (t (n+1)).1 = shift (t n).1) :
    ∀ᶠ n in atTop, ∀ ε : ℝ, (∀ x ∈ Prod.fst '' omegaSet t, ε ≤ |(t n).1 - x|) →
      ∀ x ∈ Prod.fst '' omegaSet t, ε ≤ |(t (n+1)).1 - x| := by
  by_contra k
  obtain ⟨z,hz,φ,_,u,l⟩ := h.subseq (not_eventually.mp k)
  obtain ⟨_,r,p,_⟩ := h.attain hz
  have g := h.finite.eventually_all.mpr fun x _ => shift_dist p r.pa x
  obtain ⟨n,hn⟩ := (u.fst_nhds.eventually g).exists
  apply l n
  intro ε f x hx
  rw [e]
  exact (f _ ⟨z,hz,rfl⟩).trans (hn x hx)

theorem Limits.impossible (h : Limits t b c H)
    (e : ∀ n, (t (n+1)).1 = shift (t n).1) : False := by
  classical
  let S := Prod.fst '' omegaSet t
  have s : S.Finite := h.finite
  obtain ⟨z,hz,φ,v,u,_⟩ := h.subseq (p := fun _ => True) (Eventually.frequently (Eventually.of_forall fun _ => trivial))
  have w : z.1 ∈ S := ⟨z,hz,rfl⟩
  obtain ⟨N,g⟩ := eventually_atTop.mp ((h.propagate e).and
    (s.eventually_all.mpr fun x _ => h.rare x))
  have r := (g N le_rfl).2
  obtain ⟨x,hx,m⟩ := s.toFinset.exists_min_image (fun x => |(t N).1-x|)
    ⟨z.1,s.mem_toFinset.mpr w⟩
  have p := abs_pos.mpr (sub_ne_zero.mpr (r x (s.mem_toFinset.mp hx)))
  have q : ∀ n ≥ N, ∀ y ∈ S, |(t N).1-x| ≤ |(t n).1-y| := by
    intro n l
    induction n, l using Nat.le_induction with
    | base => exact fun y hy => m y (s.mem_toFinset.mpr hy)
    | succ n l ih => exact (g n l).1 _ ih
  have a := (u.fst_nhds.sub_const z.1).abs
  rw [sub_self,abs_zero] at a
  exact (not_lt_of_ge (ge_of_tendsto a (by
    filter_upwards [v.eventually (eventually_ge_atTop N)] with n hn
    exact q (φ n) hn z.1 w))) p

end Cone
end FeedbackProof
end
