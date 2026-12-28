module

public import FeedbackRates.Proofs.CommonReduction

/-!
# Computing the opposite endpoint by interchanging the two input letters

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

def flip (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

@[simp] theorem flip_flip (i : Fin 2) : flip (flip i) = i := by fin_cases i <;> rfl

def reversePair (z : Input) := record 2 2 (fun i => cell z (if i = 0 then 1 else 0))

@[fun_prop] theorem creverse : Computable reversePair := by
  apply crecord (const 2) (const 2)
  fun_prop

theorem reverse_plane (z : Input) : plane (reversePair z) = plane z ∘ flip := by
  ext i j l
  exact (congrArg (Rat.cast : ℚ → ℝ)
    (cell_record (fun n => cell z (if n = 0 then 1 else 0)) i j l)).trans
      (by fin_cases i <;> rfl)

theorem reverse_normal (z : Input) :
    normal (plane (reversePair z)) = normal (plane z) ∘ flip := by
  rw [reverse_plane]; rfl

theorem reverse_contracted {z : Input} (h : contracted z) : contracted (reversePair z) := by
  refine ⟨⟨⟨rfl,rfl,by simp [reversePair,record]⟩,?_⟩,?_⟩
  · rw [reverse_plane]; exact fun i => h.1.2 (flip i)
  rw [reverse_normal]
  apply lt_of_le_of_lt _ h.2
  apply (range_bound _).1
  rintro _ ⟨i,rfl⟩
  exact ⟨flip i,by simp⟩

theorem flip_frequency {w : Word 2} (n : w ≠ []) :
    frequency (w.map flip) = 1 - frequency w := by
  have e (l : Word 2) : (l.map flip).count 1 + l.count 1 = l.length := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      fin_cases i <;> simp [flip] <;> omega
  have d : ((w.map flip).count 1 : ℝ) + w.count 1 = w.length := by exact_mod_cast e w
  have p := (length_pos n).ne'
  rw [frequency,List.length_map,frequency]
  field_simp
  linarith

theorem flip_balanced (h : a ∈ balanced B) : 1-a ∈ balanced (B ∘ flip) := by
  obtain ⟨w,n,g,d,f⟩ := h
  refine ⟨fun j => (w j).map flip,fun j => by simpa using n j,by simpa,?_,?_⟩
  · simpa [distortion,prod_map,Function.comp_def] using d
  simp only [flip_frequency (n _)]
  exact tendsto_const_nhds.sub f

theorem flip_endpoints (e : endpoints B a b) : endpoints (B ∘ flip) (1-b) (1-a) := by
  obtain ⟨p,m,q,r⟩ := e
  refine ⟨by linarith,by linarith,by linarith,Set.ext fun y => ?_⟩
  constructor
  · intro h
    have b := flip_balanced h
    rw [show (B ∘ flip) ∘ flip = B from by ext1; simp,r] at b
    exact ⟨by linarith [b.2],by linarith [b.1]⟩
  intro h
  have s : 1-y ∈ balanced B := by rw [r]; exact ⟨by linarith [h.2],by linarith [h.1]⟩
  simpa using flip_balanced s

def lo (z : Input) := left (plane z)
def hi (z : Input) := 1 - lo (reversePair z)

theorem identify {z : Input} (e : endpoints (normal (plane z)) a b) : lo z = a ∧ hi z = b := by
  have h : endpoints (normal (plane (reversePair z))) (1-b) (1-a) := by
    rw [reverse_normal]; exact flip_endpoints e
  exact ⟨left_of e,by rw [hi,lo,left_of h,sub_sub_cancel]⟩

theorem known {z : Input} (d : contracted z) : endpoints (normal (plane z)) (lo z) (hi z) := by
  obtain ⟨a,b,h⟩ := Balance.endpoints_exist (normal_unit d.1.2) d.2
  rwa [(identify h).1,(identify h).2]

theorem both_lo (h : computesLeft) : Both contracted lo := Both.of_approx h
theorem both_hi (h : computesLeft) : Both contracted hi :=
  Both.one.sub ((both_lo h).comp creverse (fun _ => reverse_contracted))

end Cut
end FeedbackProof
end
