module

public import C179Recovered.C179F.PhysicalDyadic
public import C179Fold.PortCoordinates

@[expose] public section
namespace C179F
open C179 A62U5.RoundTwo UpperHalfPlane Polynomial IntermediateField
open scoped UpperHalfPlane
noncomputable section
abbrev HC := Cell ⊕ Cell
def center (w : Cell → ℍ) : HC → ℝ := Sum.elim (fun k => -(w k).im) (fun k => (w k).im)
def gap (w : Cell → ℍ) (x : ℝ) : HC → ℝ :=
  Sum.elim (fun k => |x-(w k).re|) (fun k => |x-(w k).re|)
def ht (w : Cell → ℍ) : HC → ℝ := Sum.elim (fun k => (w k).im) (fun k => (w k).im)
def hi (w : Cell → ℍ) (x : ℝ) (j : HC) : ℂ := ⟨center w j,gap w x j⟩
def lo (w : Cell → ℍ) (x : ℝ) (j : HC) : ℂ := ⟨center w j,-gap w x j⟩
def weight (w : Cell → ℍ) (j : HC) : ℂ := ((4*ht w j : ℝ):ℂ)⁻¹
def transverse (w : Cell → ℍ) (x : ℝ) : Prop :=
  (∀ k, x ≠ (w k).re) ∧ ∀ i j, (w i).re ≠ (w j).re → 2*x ≠ (w i).re+(w j).re
theorem gap_pos {w x} (hx : transverse w x) (j : HC) : 0 < gap w x j := by
  cases j with
  | inl k => exact abs_pos.mpr (sub_ne_zero.mpr (hx.1 k))
  | inr k => exact abs_pos.mpr (sub_ne_zero.mpr (hx.1 k))
theorem private_hi {w : Cell → ℍ} (hw : Function.Injective w) {x} (hx : transverse w x) :
    Function.Injective (hi w x) := by
  have recover (i j : Cell) (hr : (w i).im=(w j).im)
      (hd : |x-(w i).re|=|x-(w j).re|) : i=j := by
    apply hw; apply UpperHalfPlane.ext; apply Complex.ext _ hr
    change (w i).re=(w j).re
    by_contra ne; rcases abs_eq_abs.mp hd with hh|hh
    · exact ne (by linarith)
    · exact hx.2 _ _ ne (by linarith)
  intro i j e
  have a := congrArg Complex.re e; have b := congrArg Complex.im e
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [hi,center,Sum.elim_inl,neg_inj] at a
      exact congrArg Sum.inl (recover i j a b)
    | inr j =>
      change -(w i).im=(w j).im at a
      linarith [(w i).im_pos,(w j).im_pos]
  | inr i =>
    cases j with
    | inl j =>
      change (w i).im= -(w j).im at a
      linarith [(w i).im_pos,(w j).im_pos]
    | inr j => exact congrArg Sum.inr (recover i j a b)
theorem private_apart {w x} (hx : transverse w x) (i j : HC) : hi w x i ≠ lo w x j := by
  intro e
  have h := congrArg Complex.im e
  change gap w x i = -gap w x j at h
  linarith [gap_pos hx i,gap_pos hx j]
theorem private_nz {w x} (hx : transverse w x) (i : HC) : hi w x i ≠ 0 := by
  intro e
  have h := congrArg Complex.im e
  exact (gap_pos hx i).ne' h
theorem weight_nz (w : Cell → ℍ) (i : HC) : weight w i ≠ 0 := by
  cases i with
  | inl k => simp [weight,ht,(w k).im_ne_zero]
  | inr k => simp [weight,ht,(w k).im_ne_zero]
/-- Factored horizontal-offset half-angle divisors at the actual physical receiver height. -/
theorem factor_physical (u : ℍ) (w : Cell → ℍ) (i : HC) :
    weight w i * ((u.im:ℂ)-hi w u.re i) * ((u.im:ℂ)-lo w u.re i) / (u.im:ℂ)
      = halfRad (fun j => dist u (w j)) i := by
  have prod (a b c : ℝ) : ((a:ℂ)-⟨b,c⟩)*((a:ℂ)-⟨b,-c⟩) = (((a-b)^2+c^2 : ℝ):ℂ) := by
    apply Complex.ext
    · change _ = (a-b)^2+c^2; simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]; ring
    · change _ = 0; simp only [Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]; ring
  unfold hi lo; rw [mul_assoc,prod]
  cases i with
  | inl k =>
    simp only [weight,center,gap,ht,halfRad,Sum.elim_inl,UpperHalfPlane.cosh_dist']
    norm_cast; rw [sq_abs]; field_simp [(w k).im_ne_zero,u.im_ne_zero]; ring
  | inr k =>
    simp only [weight,center,gap,ht,halfRad,Sum.elim_inr,UpperHalfPlane.cosh_dist']
    norm_cast; rw [sq_abs]; field_simp [(w k).im_ne_zero,u.im_ne_zero]; ring
end
end C179F
#print axioms C179F.gap_pos
#print axioms C179F.private_hi
#print axioms C179F.private_apart
#print axioms C179F.private_nz
#print axioms C179F.weight_nz
#print axioms C179F.factor_physical
