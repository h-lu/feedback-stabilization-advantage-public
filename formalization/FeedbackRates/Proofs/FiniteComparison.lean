module

public import FeedbackRates.Proofs.FinitePowers

/-!
# Comparison on a fixed finite-dimensional space of rational logarithms

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace LogMatrix
open Real (exp log)
variable {ι κ : Type} {n m r N L D : ℕ} {x y a b H B : ℝ}

variable {α β : ℝ} {X Y Z U V W : ℚ}

open Eff Computable LogTest
variable {T L : Type} [Primcodable T] {P : T → Prop}

variable {f : Fin n → ℚ}

@[fun_prop] theorem read_coord {d : T → Decomp n} (hd : Computable d) (i : Fin n) :
    Computable (fun x => coord (d x) i) := by
  have p : Computable (fun x => (d x).2.1 i) := fin_app.comp (fst.comp (snd.comp hd)) (const i)
  have q : Computable (fun x => (d x).2.2 i) := fin_app.comp (snd.comp (snd.comp hd)) (const i)
  unfold coord
  fun_prop

@[fun_prop] theorem read_power {d : T → Decomp n} {q : T → ℚ}
    (f : Fin n → ℚ) (hq : Computable q) (hd : Computable d) :
    ComputablePred (fun x => expresses f (q x) (d x)) := by
  have v := prod_fixed (f := fun i x => (f i)^((d x).2.1 i)/(f i)^((d x).2.2 i))
    fun i => qDiv (qPow (const _) (fin_app.comp (fst.comp (snd.comp hd)) (const _)))
      (qPow (const _) (fin_app.comp (snd.comp (snd.comp hd)) (const _)))
  unfold expresses
  fun_prop

def bilinear (f : Fin n → ℚ) (a b : Decomp n) :=
  ∑ i : Fin n × Fin n, ((coord a i.1 * coord b i.2 : ℚ) : ℝ) * (log (f i.1)*log (f i.2))

theorem evaluate {x y : ℚ} {a b : Decomp n} (p : ∀ i, 0 < f i) (s : 0 < x) (t : 0 < y)
    (e : expresses f x a) (g : expresses f y b) :
    bilinear f a b = log x * log y := by
  rw [← (describe p s a e.1).mp e,← (describe p t b g.1).mp g,bilinear,Fintype.sum_prod_type,
      Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Rat.cast_mul]; ring

theorem recognized (f : Fin n → ℚ) {a b c d : T → Decomp n}
    (ca : Computable a) (cb : Computable b) (cc : Computable c) (cd : Computable d) :
    ComputablePred fun x => bilinear f (a x) (b x) = bilinear f (c x) (d x) := by
  let w (i : Fin n × Fin n) (x : T) := coord (a x) i.1 * coord (b x) i.2 -
    coord (c x) i.1 * coord (d x) i.2
  have e : ∀ i, Computable (w i) := by intro i; unfold w; fun_prop
  refine (detect (fun i => log (f i.1)*log (f i.2)) e).of_eq fun x => ?_
  simp only [bilinear,w,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]

def spanned (f : Fin n → ℚ) (q : Query) :=
  queryData q ∧
  log (rat q.1) ∈ Submodule.span ℚ (range fun i => log (f i)) ∧
  log (rat q.2.1) ∈ Submodule.span ℚ (range fun i => log (f i)) ∧
  log (rat q.2.2.1) ∈ Submodule.span ℚ (range fun i => log (f i)) ∧
  log (rat q.2.2.2) ∈ Submodule.span ℚ (range fun i => log (f i))

def certifies (f : Fin n → ℚ) (q : Query) (a b c d : Decomp n) :=
  expresses f (rat q.1) a ∧ expresses f (rat q.2.1) b ∧
  expresses f (rat q.2.2.1) c ∧ expresses f (rat q.2.2.2) d ∧
  bilinear f c b = bilinear f d a

def found (f : Fin n → ℚ) (q : Query) := ∃ a b c d, certifies f q a b c d

theorem certify (f : Fin n → ℚ) {R : Query → Prop} :
    Semi R (found f) := by
  unfold found
  iterate 4 apply exists_code
  apply semi_of_comp
  unfold certifies
  iterate 4 refine Eff.and (read_power _ (by fun_prop) (by fun_prop)) ?_
  apply recognized <;> fun_prop

theorem matching (p : ∀ i, 0 < f i) {q : Query} (h : queryData q) :
    found f q ↔ spanned f q ∧ coincident q := by
  obtain ⟨x,y,u,v⟩ := h
  have X := zero_lt_one.trans x
  have Y := zero_lt_one.trans y
  have U := zero_lt_one.trans u
  have V := zero_lt_one.trans v
  rw [coincident,div_eq_div_iff (Real.log_pos (show (1:ℝ) < rat q.1 by exact_mod_cast x)).ne'
    (Real.log_pos (show (1:ℝ) < rat q.2.1 by exact_mod_cast y)).ne']
  constructor
  · rintro ⟨_,_,_,_,e,g,i,j,k⟩
    refine ⟨⟨⟨x,y,u,v⟩,(describe_iff p X).mpr ⟨_,e⟩,(describe_iff p Y).mpr ⟨_,g⟩,
        (describe_iff p U).mpr ⟨_,i⟩,(describe_iff p V).mpr ⟨_,j⟩⟩,?_⟩
    rwa [evaluate p U Y i g,evaluate p V X j e] at k
  rintro ⟨⟨_,a,b,c,d⟩,w⟩
  obtain ⟨_,g⟩ := (describe_iff p X).mp a
  obtain ⟨_,h⟩ := (describe_iff p Y).mp b
  obtain ⟨_,i⟩ := (describe_iff p U).mp c
  obtain ⟨_,j⟩ := (describe_iff p V).mp d
  refine ⟨_,_,_,_,g,h,i,j,?_⟩
  rwa [evaluate p U Y i h,evaluate p V X j g]

theorem finite_equal (p : ∀ i, 0 < f i) : Semi (spanned f) coincident :=
  (certify f).iff fun _ h => (matching p h.1).trans (and_iff_right h)

theorem from_equality {R : Query → Prop} (u : ∀ q, R q → queryData q) (e : Semi R coincident) :
    decides R coincident ∧ decides R lessLog := by
  have l : Semi R lessLog := query_cuts.1.congr u fun _ _ => Iff.rfl
  have r : Semi R (fun q => ¬lessLog q ∧ ¬coincident q) :=
    query_cuts.2.congr u fun _ _ => Iff.rfl
  refine ⟨semi_both e ((l.or r).iff ?_),semi_both l ((r.or e).iff ?_)⟩
  · exact fun _ _ => ⟨fun k => k.elim LT.lt.ne And.right,
      fun z => or_iff_not_imp_left.mpr (fun d => ⟨d,z⟩)⟩
  exact fun _ _ => ⟨fun h => h.elim And.left Eq.not_lt,
    fun h => or_iff_not_imp_right.mpr (And.intro h)⟩

theorem finite_decide (p : ∀ i, 0 < f i) :
    decides (spanned f) coincident ∧ decides (spanned f) lessLog :=
  from_equality (fun _ h => h.1) (finite_equal p)

end LogMatrix
end FeedbackProof
end
