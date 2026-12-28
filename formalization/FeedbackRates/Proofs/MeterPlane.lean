module

public import FeedbackRates.Proofs.BlockAction
public import FeedbackRates.Proofs.Diagonal

/-!
# Word decomposition for the return construction

SPDX-License-Identifier: Apache-2.0
-/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology

namespace FeedbackProof
variable {m d k : ℕ}

namespace Meter
open scoped Matrix.Norms.Operator
variable {G : Family m 4} {f g : Vec 4} {w : Word (m+3)} {P Q : Mat 2} {N : ℝ}

def H (G : Family m 4) := extend G (fun _ (_ : Fin 1) => 1)
def runH (v : Word m) : Word (m+3) := v.map (Fin.castAdd 3)
def J (i : Fin 3) : Fin (m+3) := Fin.natAdd m i
def comp (P : Mat 5) (f g : Vec 4) := (liftPlane g).transpose * P * liftPlane f

theorem left (G : Family m 4) (f g : Vec 4) (i : Fin m) :
    meter G f g (Fin.castAdd 3 i) = H G i := by simp [meter,H]

theorem right (G : Family m 4) (f g : Vec 4) (i : Fin 3) :
    meter G f g (J i) = liftPlane f * returns i * (liftPlane g).transpose := by simp [meter,J]

theorem run_prod (G : Family m 4) (f g : Vec 4) (v : Word m) :
    prod (meter G f g) (runH v) = prod (H G) v := by
  rw [runH,prod_map,show meter G f g ∘ Fin.castAdd 3 = H G from funext (left G f g)]

theorem initial (w : Word (m+3)) :
    ∃ v : Word m, w = runH v ∨ ∃ i t, w = runH v ++ J i :: t := by
  induction w with
  | nil => exact ⟨[],Or.inl rfl⟩
  | cons i w ih =>
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨v,rfl|⟨j,t,rfl⟩⟩ := ih
      · exact ⟨i :: v,Or.inl rfl⟩
      exact ⟨i :: v,Or.inr ⟨j,t,rfl⟩⟩
    | right i => exact ⟨[],Or.inr ⟨i,w,rfl⟩⟩

theorem insert (f : Vec 4) (x : Vec 2) :
    (liftPlane f).mulVec x = Fin.append (x 0 • f) (fun _ : Fin 1 => x 1) := by
  ext j
  change Fin (4+1) at j
  induction j using Fin.addCases <;>
    simp [liftPlane,Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_comm]

theorem project (g z : Vec 4) (y : Vec 1) :
    (liftPlane g).transpose.mulVec (Fin.append z y) = ![dotProduct g z,y 0] := by
  ext j
  change (∑ i : Fin (4+1), liftPlane g i j * Fin.append z y i) = _
  rw [Fin.sum_univ_add]
  fin_cases j <;> simp [liftPlane,dotProduct]

theorem compress (G : Family m 4) (f g : Vec 4) (v : Word m) :
    comp (prod (H G) v) f g = Matrix.diagonal ![coeff G f g v,1] := by
  apply Matrix.ext_iff_mulVec.mpr
  intro j
  rw [comp,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,insert,H,Block.split_word,
    project,Matrix.mulVec_smul,dotProduct_smul]
  ext i
  fin_cases i <;> simp [coeff,Matrix.mulVec_diagonal,Block.side,mul_comm]

theorem retract (e : dotProduct g f = 1) :
    (liftPlane g).transpose * liftPlane f = 1 := by
  simpa [coeff,e,comp,show ![(1:ℝ),1] = (fun _ : Fin 2 => 1) from
    by ext i; fin_cases i <;> rfl] using compress (m := 0) (fun _ => 0) f g []

theorem decompose (G : Family m 4) (f g : Vec 4) (v : Word m) (i : Fin 3) (t) :
    comp (prod (meter G f g) (runH v ++ J i :: t)) f g =
      comp (prod (meter G f g) t) f g * returns i *
        Matrix.diagonal ![coeff G f g v,1] := by
  rw [prod_append,prod_cons,run_prod,right,← compress,comp,comp,comp]
  simp only [Matrix.mul_assoc]

end Meter
end FeedbackProof
end
