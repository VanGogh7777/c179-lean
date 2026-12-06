module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

@[expose] public section
namespace C179Analytic

open scoped UpperHalfPlane

noncomputable section

/-- The rational complex height coordinate of the actual cosine of hyperbolic
distance with real coordinate x and one fixed native site p. -/
def b1NativeHeightCosh (x : ℝ) (p : ℍ) (z : ℂ) : ℂ :=
  (((x - p.re : ℝ) : ℂ)^2 + z^2 + (p.im : ℂ)^2)/(2*z*(p.im : ℂ))

end
end C179Analytic
