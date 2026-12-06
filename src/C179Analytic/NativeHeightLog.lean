module

public import C179Analytic.NativeHeightCosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section
namespace C179Analytic

open scoped UpperHalfPlane

noncomputable section

/-- The principal branch at a genuinely separated positive real height. -/
def b1NativeHeightLog (x : ℝ) (p : ℍ) (z : ℂ) : ℂ :=
  Complex.log (b1NativeHeightCosh x p z + (b1NativeHeightCosh x p z ^ 2 - 1) ^ (1/2 : ℂ))

end
end C179Analytic
