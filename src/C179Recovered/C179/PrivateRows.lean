module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section
namespace C179
open Matrix
abbrev Rows := Fin 4
abbrev Cell := Fin 12
def starts : Rows → ℕ := ![0,2,6,8]
def piv : Rows → Cell := ![0,5,7,10]
def outerPiv : Rows → Cell := ![0,5,6,11]
def middlePiv : Rows → Cell := ![1,4,7,10]
/-- Each of the two designated pivots is absent from *every* other quartet,
not merely from its corresponding column. -/
theorem private_cells : ∀ r s : Rows, r ≠ s →
    (∀ n : Fin 4, (outerPiv r).val ≠ starts s + n.val) ∧
    (∀ n : Fin 4, (middlePiv r).val ≠ starts s + n.val) := by decide
variable {K : Type*} [Field K]
def quartet (U : Cell → K) : Matrix Rows Rows K := fun r =>
  let i := starts r
  let a := U (Fin.ofNat 12 i)
  let b := U (Fin.ofNat 12 (i+1))
  let c := U (Fin.ofNat 12 (i+2))
  let d := U (Fin.ofNat 12 (i+3))
  ![d-a,d⁻¹-a⁻¹,c-b,c⁻¹-b⁻¹]
def spike (r : Rows) (x : K) : Rows → K :=
  (![![-x,-x⁻¹,0,0],![x,x⁻¹,0,0],![0,0,-x,-x⁻¹],![0,0,x,x⁻¹]] : Rows → Rows → K) r
def rest (U : Cell → K) : Matrix Rows Rows K := fun r =>
  (![![U 3,(U 3)⁻¹,U 2-U 1,(U 2)⁻¹-(U 1)⁻¹],
     ![-U 2,-(U 2)⁻¹,U 4-U 3,(U 4)⁻¹-(U 3)⁻¹],
     ![U 9-U 6,(U 9)⁻¹-(U 6)⁻¹,U 8,(U 8)⁻¹],
     ![U 11-U 8,(U 11)⁻¹-(U 8)⁻¹,-U 9,-(U 9)⁻¹]] : Rows → Rows → K) r
theorem quartet_decompose (U : Cell → K) (r c : Rows) :
    quartet U r c = rest U r c + spike r (U (piv r)) c := by
  fin_cases r <;> fin_cases c <;> simp [quartet, starts, piv, rest, spike, sub_eq_add_neg, add_comm] <;> rfl
end C179
#print axioms C179.private_cells
#print axioms C179.quartet_decompose
