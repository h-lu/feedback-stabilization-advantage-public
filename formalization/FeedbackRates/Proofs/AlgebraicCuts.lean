module

public import FeedbackRates.Proofs.SignCertificate

/-!
# Uniform precision from a unique root in an open rational interval

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace RootCut
open Eff Computable Polynomial
variable {p q r : ℚ[X]} {a b : ℚ} {x : ℝ}

def unique (s : RootSpec) := ∃! x, x ∈ isolated s

theorem singleton (s : RootSpec) (h : unique s) :
    ∀ y, y ∈ isolated s ↔ y = sInf (isolated s) := by
  obtain ⟨x,b,u⟩ := h
  have e : isolated s = {x} := Set.ext fun y =>
    ⟨fun a => u _ a,fun c => by rwa [show y = x from c]⟩
  simp [e]

theorem mem_iff (s : RootSpec) :
    x ∈ isolated s ↔ x ∈ Ioo (rat s.2.1 : ℝ) (rat s.2.2) ∧ aeval x (poly s.1) = 0 := by
  rw [eval_fold]; rfl

theorem nonzero (s : RootSpec) (h : unique s) : poly s.1 ≠ 0 := by
  intro z
  obtain ⟨x,b,u⟩ := h
  obtain ⟨y,l,r⟩ := exists_between b.1.1
  apply r.ne
  apply u
  rw [mem_iff,z,map_zero]
  exact ⟨⟨l,r.trans b.1.2⟩,rfl⟩

theorem below (s : RootSpec) (h : unique s) (a : ℚ) :
    (∃ w, cert s.1 (max (rat s.2.1) a) (rat s.2.2) w) ↔ (a:ℝ) < sInf (isolated s) := by
  rw [cert_iff _ (nonzero _ h),Rat.cast_max]
  constructor
  · rintro ⟨y,⟨l,r⟩,z⟩
    have b := max_lt_iff.mp l
    exact (singleton s h y).mp ((mem_iff _).mpr ⟨⟨b.1,r⟩,z⟩) ▸ b.2
  intro l
  obtain ⟨⟨u,r⟩,z⟩ := (mem_iff s).mp ((singleton _ h _).mpr rfl)
  exact ⟨_,⟨max_lt u l,r⟩,z⟩

theorem above (s : RootSpec) (h : unique s) (a : ℚ) :
    (∃ w, cert s.1 (rat s.2.1) (min (rat s.2.2) a) w) ↔ sInf (isolated s) < (a:ℝ) := by
  rw [cert_iff _ (nonzero _ h),Rat.cast_min]
  constructor
  · rintro ⟨y,⟨l,r⟩,z⟩
    have b := lt_min_iff.mp r
    exact (singleton s h y).mp ((mem_iff _).mpr ⟨⟨l,b.1⟩,z⟩) ▸ b.2
  intro r
  obtain ⟨⟨l,u⟩,z⟩ := (mem_iff s).mp ((singleton _ h _).mpr rfl)
  exact ⟨_,⟨l,lt_min u r⟩,z⟩

variable {Y : Type} [Primcodable Y] {D : Y → Prop} {l : Y → List ℕ} {u v : Y → ℚ}

theorem semi_root (cl : Computable l) (cu : Computable u) (cv : Computable v) :
    Semi D fun x => ∃ w, cert (l x) (u x) (v x) w := by
  apply semi_any
  apply semi_of_comp
  unfold cert
  dsimp only
  apply Eff.and (cproduct (by fun_prop) (by fun_prop) (by fun_prop))
  apply Eff.and (by fun_prop)
  apply Eff.and (by fun_prop)
  apply Eff.and (by fun_prop)
  apply qLt _ (const 0)
  apply qMul <;> apply ceval <;> fun_prop

theorem algebraic : Both unique (fun s => sInf (isolated s)) := by
  constructor
  · exact (semi_root (D := fun x : RootSpec × ℚ => unique x.1) (fst.comp fst)
      (qMax (comp_rat.comp (fst.comp (snd.comp fst))) snd)
      (comp_rat.comp (snd.comp (snd.comp fst)))).iff fun x hx => below _ hx _
  exact (semi_root (D := fun x : RootSpec × ℚ => unique x.1) (fst.comp fst)
    (comp_rat.comp (fst.comp (snd.comp fst)))
    (qMin (comp_rat.comp (snd.comp (snd.comp fst))) snd)).iff fun x hx => above _ hx _

end RootCut
end FeedbackProof
end
