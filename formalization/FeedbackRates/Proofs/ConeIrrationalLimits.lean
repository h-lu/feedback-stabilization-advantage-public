module

public import FeedbackRates.Proofs.ConeGrowth

/-!
# Compact shift orbits have only irrational accumulation points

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
variable {a b r s x y σ τ ε c u v H : ℝ} {A B : Beam} {p q l : ℕ}

def links : Set (ℝ × ℝ) := {z | z.2 = z.1-1} ∪ {z | z.2*(1-z.1) = z.1}

theorem links_closed : IsClosed links :=
  (isClosed_eq continuous_snd (continuous_fst.sub continuous_const)).union
    (isClosed_eq (continuous_snd.mul (continuous_const.sub continuous_fst)) continuous_fst)

theorem linked (x : ℝ) : (x,shift x) ∈ links := by
  change shift x = x-1 ∨ shift x * (1-x) = x
  unfold shift
  split
  · exact Or.inl rfl
  rename_i g
  by_cases k : x = 1
  · simp [k]
  exact Or.inr (div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm k)))

theorem infinite_descent {T : Set ℝ} (pos : ∀ x ∈ T, 0 < x)
    (next : ∀ x ∈ T, ∃ y ∈ T, (x,y) ∈ links) (m : x ∈ T) :
    Irrational x := by
  intro bad
  obtain ⟨p,q,hp,hq,g⟩ := Mech.positive_rat (pos x m) (not_not.mpr bad)
  suffices z : ∀ n : ℕ, ∀ p q : ℕ, p+q ≤ n → 0 < p → 0 < q →
      ∀ x ∈ T, (q:ℝ)*x ≠ p from z _ _ _ le_rfl hp hq x m g
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro p q h hp hq x hx e
    obtain ⟨y,hy,l⟩ := next x hx
    have t := pos y hy
    have b : (0:ℝ) < q := by exact_mod_cast hq
    rcases (show y=x-1 ∨ y*(1-x)=x from l) with r|r
    · have v : (q:ℝ)*y = (p:ℝ)-q := by rw [r,mul_sub,e,mul_one]
      have a : q < p := Nat.cast_lt.mp (sub_pos.mp (v ▸ mul_pos b t : 0 < (p:ℝ)-q))
      exact ih (p-q) q (by omega) (by omega) hq y hy (by rw [Nat.cast_sub a.le]; exact v)
    have v : ((q:ℝ)-p)*y = p := by rw [← e]; linear_combination q*r
    have a : p < q := Nat.cast_lt.mp (sub_pos.mp
      (pos_of_mul_pos_left (v.symm ▸ (show (0:ℝ) < p by positivity) :
        0 < ((q:ℝ)-p)*y) t.le))
    exact ih p (q-p) (by omega) hp (by omega) y hy (by rw [Nat.cast_sub a.le]; exact v)

theorem irrational_limit {f : ℕ → ℝ} {ψ : ℕ → ℕ}
    (g : Tendsto ψ atTop atTop) (e : ∀ᶠ n in atTop, f (ψ n) = shift (f n))
    (p : 0 < c) (b : ∀ᶠ n in atTop, f n ∈ Icc c H) (l : MapClusterPt x atTop f) :
    Irrational x := by
  let T := {x | MapClusterPt x atTop f}
  refine infinite_descent (T := T) ?_ ?_ l
  · intro y hy
    obtain ⟨φ,m,u⟩ := MapClusterPt.tendsto_subseq hy
    exact p.trans_le (isClosed_Icc.mem_of_tendsto u (m.tendsto_atTop.eventually b)).1
  intro y hy
  obtain ⟨φ,m,u⟩ := MapClusterPt.tendsto_subseq hy
  have r := g.comp m.tendsto_atTop
  obtain ⟨z,_,θ,d,h⟩ := isCompact_Icc.tendsto_subseq' (x := f ∘ ψ ∘ φ) (r.eventually b).frequently
  refine ⟨z,MapClusterPt.of_comp (r.comp d.tendsto_atTop) h.mapClusterPt,
    links_closed.mem_of_tendsto ((u.comp d.tendsto_atTop).prodMk_nhds h) ?_⟩
  filter_upwards [(m.tendsto_atTop.comp d.tendsto_atTop).eventually e] with n hn
  change f (ψ (φ (θ n))) = shift (f (φ (θ n))) at hn
  change (f (φ (θ n)),f (ψ (φ (θ n)))) ∈ links
  rw [hn]
  exact linked _

end Cone
end FeedbackProof
end
