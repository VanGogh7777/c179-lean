module

public import C179Recovered.C179.IntegerBias
public import C179Recovered.C179.RationalRate

@[expose] public section
namespace C179
open Polynomial
/-- Sufficient field data only, not a conull physical-realization theorem. -/
structure RootChart (a : Cell → ℝ) (q : ℕ) where
  K : Type
  [field : Field K]
  W : Cell → K
  z : K
  prim : IsPrimitiveRoot z q
  localRoot : ∀ i, PrivateRoot W z q i
  irr : ∀ i, Irreducible (X^q-C (localRoot i).rad)
  embed : K →+* ℂ
  evalW : ∀ i, embed (W i) = ((Real.exp (a i/q) : ℝ) : ℂ)
structure SignChart (a : Cell → ℝ) (j : ℕ) where
  K : Type
  [field : Field K]
  S : Subfield K
  C : Cell → S
  J : Cell → K
  moveO : ∀ r, MoveAt S J (outerPiv r)
  moveM : ∀ r, MoveAt S J (middlePiv r)
  embed : K →+* ℂ
  evalC : ∀ i, embed (C i) = ((Real.cosh (j*a i) : ℝ) : ℂ)
  evalJ : ∀ i, embed (J i) = ((Real.sinh (j*a i) : ℝ) : ℂ)
theorem rootChart_exclusion {a : Cell → ℝ} {q m : ℕ} (D : RootChart a q)
    (hq : 1<q) (hm : 0<m) (cop : m.Coprime q) (ha : StrictMono a) (h τ : ℝ) :
    ¬ fourRowTrace (fun i => Real.cosh (((m:ℝ)/q)*a i+h)) τ := by
  let := D.field
  exact rational_no_trace D.W hq hm cop D.prim D.localRoot D.irr D.embed a ha D.evalW h τ
theorem signChart_elimination {a : Cell → ℝ} {j : ℕ} (D : SignChart a j)
    (hj : 0<j) (ha : StrictMono a) (nonneg : ∀ i, 0≤a i) (h τ : ℝ)
    (fit : fourRowTrace (fun i => Real.cosh (j*a i+h)) τ) : h=0 := by
  let := D.field
  exact zero_bias j hj a ha nonneg D.S D.C D.J D.moveO D.moveM D.embed D.evalC D.evalJ h τ fit
end C179
#print axioms C179.rootChart_exclusion
#print axioms C179.signChart_elimination
