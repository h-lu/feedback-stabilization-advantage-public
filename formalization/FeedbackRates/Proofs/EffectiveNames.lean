module

public import FeedbackRates.Proofs.RealFinite
public import FeedbackRates.Proofs.UpperNames

/-!
# Two-sided names and one-sided names on arbitrary promises

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Eff
open Computable Encodable
open Real (log exp)
variable {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z]
  {D p q : X → Prop} {a b : X → ℚ} {v w : X → ℝ}

theorem re_bind {f : X →. Y} (h : Partrec f) {p : X × Y → Prop} (k : REPred p) :
    REPred fun x => ∃ y ∈ f x, p (x,y) := by
  have b : Partrec₂ fun x y => Part.assert (p (x,y)) (fun _ => Part.some ()) := k
  exact (h.bind b).dom_re.of_eq fun _ => by
    simp [Part.dom_iff_mem,Part.mem_bind_iff,Part.mem_assert_iff]

theorem re_graph {f : X →. Y} {g : X → Y} (h : Partrec f) (c : Computable g) :
    REPred fun x => g x ∈ f x :=
  (re_bind h (Eff.eq snd (c.comp fst)).to_re).of_eq fun _ => by simp

def accurate (f : ℕ →. ℕ) (t : ℝ) :=
  ∀ n, ∃ q ∈ f n, |(rat q:ℝ) - t| ≤ (2:ℝ)⁻¹^n

theorem near_tol {z : ℝ} (p : 0 < z) : ∃ n : ℕ, (2:ℝ)⁻¹^n < z/2 :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)).eventually_lt_const (half_pos p)).exists

theorem accurate.lower {f : ℕ →. ℕ} {t : ℝ} (h : accurate f t) (q : ℚ) :
    (∃ n, ∃ i ∈ f n, q < rat i - tolerance n) ↔ (q:ℝ) < t := by
  constructor
  · rintro ⟨n,i,b,e⟩
    obtain ⟨j,c,l⟩ := h n
    rw [← Part.mem_unique b c] at l
    have u := (Rat.cast_lt (K := ℝ)).mpr e
    rw [Rat.cast_sub,tolerance_cast] at u
    linarith [(abs_le.mp l).2]
  intro e
  obtain ⟨n,d⟩ := near_tol (sub_pos.mpr e)
  obtain ⟨i,b,l⟩ := h n
  refine ⟨n,i,b,(Rat.cast_lt (K := ℝ)).mp ?_⟩
  rw [Rat.cast_sub,tolerance_cast]
  linarith [(abs_le.mp l).1]

theorem accurate.upper {f : ℕ →. ℕ} {t : ℝ} (h : accurate f t) (q : ℚ) :
    (∃ n, ∃ i ∈ f n, rat i + tolerance n < q) ↔ t < (q:ℝ) := by
  constructor
  · rintro ⟨n,i,b,e⟩
    obtain ⟨j,c,l⟩ := h n
    rw [← Part.mem_unique b c] at l
    have u := (Rat.cast_lt (K := ℝ)).mpr e
    rw [Rat.cast_add,tolerance_cast] at u
    linarith [(abs_le.mp l).1]
  intro e
  obtain ⟨n,d⟩ := near_tol (sub_pos.mpr e)
  obtain ⟨i,b,l⟩ := h n
  refine ⟨n,i,b,(Rat.cast_lt (K := ℝ)).mp ?_⟩
  rw [Rat.cast_add,tolerance_cast]
  linarith [(abs_le.mp l).2]

theorem accurate.unique {f : ℕ →. ℕ} {t s : ℝ} (h : accurate f t) (b : accurate f s) :
    t = s := by
  rcases lt_trichotomy t s with l|e|l
  · obtain ⟨q,u,v⟩ := exists_rat_btwn l
    exact (u.not_ge ((h.lower q).mp ((b.lower q).mpr v)).le).elim
  · exact e
  obtain ⟨q,u,v⟩ := exists_rat_btwn l
  exact (u.not_ge ((b.lower q).mp ((h.lower q).mpr v)).le).elim

theorem Both.of_approx (h : approximable D v) : Both D v := by
  obtain ⟨g,c,e⟩ := h
  have f : Partrec fun x : (X × ℚ) × ℕ => g (x.1.1,x.2) :=
    c.comp ((fst.comp fst).pair snd)
  have b : ∀ x, D x → accurate (fun n => g (x,n)) (v x) := e
  constructor
  · have t : REPred (fun x : (X × ℚ) × ℕ => ∃ i ∈ g (x.1.1,x.2),
        x.1.2 < rat i - tolerance x.2) := by
      apply re_bind f (p := fun x => x.1.1.2 < rat x.2 - tolerance x.1.2)
      apply ComputablePred.to_re; fun_prop
    exact ⟨_,re_exists t,fun x hx => (b x.1 hx).lower x.2⟩
  have t : REPred (fun x : (X × ℚ) × ℕ => ∃ i ∈ g (x.1.1,x.2),
      rat i + tolerance x.2 < x.1.2) := by
    apply re_bind f (p := fun x => rat x.2 + tolerance x.1.2 < x.1.1.2)
    apply ComputablePred.to_re; fun_prop
  exact ⟨_,re_exists t,fun x hx => (b x.1 hx).upper x.2⟩


open LinearTest

theorem Upper.names (h : Upper D v) :
    ∃ g : X × ℕ →. ℕ, Partrec g ∧ ∀ x, D x → ∃ a : ℕ → ℕ,
      (∀ n, a n ∈ g (x,n) ∧ v x ≤ rat (a n)) ∧ Antitone (fun n => rat (a n)) ∧
      Tendsto (fun n => (rat (a n):ℝ)) atTop (𝓝 (v x)) := by
  classical
  obtain ⟨s,c,e⟩ := h.atQ (R := fun x : X × ℕ => D x.1) fst (fun _ => id) (comp_rat.comp snd)
  obtain ⟨t,b,_,u⟩ := stages c
  obtain ⟨g,k,p,f⟩ := search c
  let r (x : X) (n : ℕ) := t ((x,n.unpair.1),n.unpair.2) = true
  let a (x : X × ℕ) (n : ℕ) := if r x.1 n then rat n.unpair.1 else rat x.2
  have m : Computable fun x : (X × ℕ) × ℕ => a x.1 x.2 := by
    unfold a r
    fun_prop
  have d : Computable fun x : (X × ℕ) × ℕ => pack (best (a (x.1.1,x.2)) x.1.2) :=
    comp_pack.comp ((best_comp (a := a) m).comp
      (g := fun x : (X × ℕ) × ℕ => ((x.1.1,x.2),x.1.2)) (by fun_prop))
  refine ⟨_,(k.comp (g := fun x : X × ℕ => x.1) (by fun_prop)).map d.to₂,fun x hx => ?_⟩
  have w (q : ℚ) (l : v x < q) := (e (x,pack q) hx).mpr (by simpa [pack_spec])
  obtain ⟨q,l,_⟩ := exists_rat_btwn (show v x < v x + 1 by linarith)
  obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp ((p x).mpr ⟨_,w q l⟩)
  have z : v x < (rat i:ℝ) := (e (x,i) hx).mp (f _ _ hi)
  have bound (n : ℕ) : v x ≤ a (x,i) n := by
    by_cases j : r x n
    · simp only [a,ite_eq_left j]
      exact ((e (x,n.unpair.1) hx).mp ((u (x,n.unpair.1)).mpr ⟨n.unpair.2,j⟩)).le
    simpa [a,j] using z.le
  refine ⟨fun n => pack (best (a (x,i)) n),?_⟩
  simp only [pack_spec]
  have l := floors bound
  refine ⟨fun n => ⟨(Part.mem_map_iff _).mpr ⟨i,hi,rfl⟩,l _⟩,decreasing _,?_⟩
  apply tendsto_order.mpr
  refine ⟨fun y hy => Eventually.of_forall (fun n => hy.trans_le (l n)),?_⟩
  intro y hy
  obtain ⟨q,m,j⟩ := exists_rat_btwn hy
  obtain ⟨i',hi'⟩ := (u (x,pack q)).mp (w q m)
  let n := Nat.pair (pack q) i'
  have eq : a (x,i) n = q := by simp [a,n,r,hi',pack_spec]
  filter_upwards [eventually_ge_atTop n] with b hb
  exact (Rat.cast_le.mpr (((decreasing _ hb).trans (below _ _)).trans_eq eq)).trans_lt j

end Eff
end FeedbackProof
end
