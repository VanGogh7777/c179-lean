/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section
noncomputable section

namespace C179Geometry
open Set MeasureTheory Polynomial Metric Matrix
open scoped UpperHalfPlane MatrixGroups NNReal

/-- The physical hyperbolic surface is the quotient by the actual deck action. -/
abbrev Surface (Γ : Subgroup PGL(2, ℝ)) := Quotient (MulAction.orbitRel Γ ℍ)

abbrev surfaceBorel (Γ : Subgroup PGL(2, ℝ)) : MeasurableSpace (Surface Γ) := borel (Surface Γ)

abbrev upperBorel : MeasurableSpace ℍ := .comap UpperHalfPlane.coe inferInstance

attribute [local instance] surfaceBorel upperBorel

def project (Γ : Subgroup PGL(2, ℝ)) (x : ℍ) : Surface Γ :=
  Quotient.mk (MulAction.orbitRel Γ ℍ) x

/-- Hyperbolic area in the upper half-plane. -/
def portArea : Measure ℍ :=
  (volume.comap UpperHalfPlane.coe).withDensity fun z =>
    ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)

/-- A Borel section that is an actual fundamental domain for hyperbolic area. -/
def BorelFundamentalDomain (Γ : Subgroup PGL(2, ℝ)) (S : Set ℍ) : Prop :=
  MeasurableSet S ∧ Set.BijOn (project Γ) S Set.univ ∧ IsFundamentalDomain Γ S portArea

/-- The push of hyperbolic area from a Borel fundamental domain. The stated host
hypotheses ensure existence, and all such domains induce the same measure. -/
def canonicalArea (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [IsMulTorsionFree Γ] : Measure (Surface Γ) :=
  @dite _ (∃ S : Set ℍ, BorelFundamentalDomain Γ S) (Classical.propDecidable _)
    (fun h => (portArea.restrict (Classical.choose h)).map (project Γ)) (fun _ => 0)

/-- The nearest-orbit distance using canonical quotient representatives. -/
def orbitDistance (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    (p q : Surface Γ) : ℝ :=
  infDist p.out (MulAction.orbit Γ q.out)

def DiamLe (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] (D : ℝ) : Prop :=
  ∀ p q : Surface Γ, orbitDistance Γ p q ≤ D

def PositiveHost (Γ : Subgroup PGL(2, ℝ)) : Prop := ∀ g : Γ, ProjGenLinGroup.signDet g.val = 1

def arrivals (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) : Set ℝ :=
  Set.range (fun g : Γ => dist u (g • v))

def GeometryWindow (D : ℝ) (I : Set ℝ) : Prop :=
  I = Icc 0 (171 * D) ∨ ∃ a : ℝ, 0 ≤ a ∧ I = Icc a (a + 344 * D)

/-- The orbit transport of a lift by the specified projective transformation.
The conjugate subgroup inclusion in the cover statements makes it independent
of the lift representative. -/
def transport (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (p : Surface Λ) : Surface Γ :=
  project Γ (A • p.out)

def PresentedPorts (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (u v u' v' : ℍ) : Prop :=
  let F := transport Γ Λ A
  (F (project Λ u') = project Γ u ∧ F (project Λ v') = project Γ v) ∨
    (F (project Λ u') = project Γ v ∧ F (project Λ v') = project Γ u)

def PointedCover (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [ProperlyDiscontinuousSMul Λ ℍ] (u v u' v' : ℍ) : Prop :=
  ∃ A : PGL(2, ℝ), ∃ _ : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ,
    let F := transport Γ Λ A
    IsCoveringMap F ∧ Function.Surjective F ∧ (∀ q : Surface Γ, Finite (F ⁻¹' {q})) ∧
    (∀ p : Surface Λ, ∃ W : Set (Surface Λ), p ∈ W ∧ IsOpen W ∧
      ∀ x ∈ W, ∀ y ∈ W, orbitDistance Γ (F x) (F y) = orbitDistance Λ x y) ∧
    PresentedPorts Γ Λ A u v u' v'

def PointedIsometry (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [ProperlyDiscontinuousSMul Λ ℍ] (u v u' v' : ℍ) : Prop :=
  ∃ F : Surface Λ ≃ₜ Surface Γ,
    (∀ x y, orbitDistance Γ (F x) (F y) = orbitDistance Λ x y) ∧
    ((F (project Λ u') = project Γ u ∧ F (project Λ v') = project Γ v) ∨
     (F (project Λ u') = project Γ v ∧ F (project Λ v') = project Γ u))

end C179Geometry
end

@[expose] public section
namespace C179Geometry
open Set MeasureTheory Polynomial
open scoped UpperHalfPlane MatrixGroups
attribute [local instance] surfaceBorel

/-- The bounded clock comparison and the separately supplied geometry window share one
conull host port selection. -/
theorem clock_then_pointed_geometry (Γ : Subgroup PGL(2, ℝ))
    [IsMulTorsionFree Γ] [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (Surface Γ)] :
    ∀ᵐ q ∂((canonicalArea Γ).prod (canonicalArea Γ)),
      ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
      ∀ (Λ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Λ] [ProperlyDiscontinuousSMul Λ ℍ]
        [CompactSpace (Surface Λ)] (u' v' : ℍ) (D t : ℝ),
        DiamLe Λ D → 0 < D → 0 ≤ t → ∀ o : Bool, (o = true → PositiveHost Λ) →
        ∀ P Q : ℝ[X], P.natDegree ≤ 2 → Q.natDegree ≤ 2 →
          (∀ x, 0 ≤ x → 0 < P.derivative.eval x) → (∀ x, 0 ≤ x → 0 < Q.derivative.eval x) →
          Q.eval '' (arrivals Λ u' v' ∩ Icc t (t + (if o then 26 * D else 50 * D))) ⊆
            P.eval '' arrivals Γ u v →
          EqOn P.eval Q.eval (Ici 0) ∧
          (∀ I : Set ℝ, GeometryWindow D I →
            Q.eval '' (arrivals Λ u' v' ∩ I) ⊆ P.eval '' arrivals Γ u v →
            PointedCover Γ Λ u v u' v') ∧
          (DiamLe Γ D → ∀ I : Set ℝ, GeometryWindow D I →
            P.eval '' (arrivals Γ u v ∩ I) = Q.eval '' (arrivals Λ u' v' ∩ I) →
            PointedIsometry Γ Λ u v u' v') := by
  sorry

/-- The original finite pointed cover from either of the two calibrated Appendix E windows. -/
theorem proposition8 (Γ : Subgroup PGL(2, ℝ))
    [ProperlyDiscontinuousSMul Γ ℍ] [IsMulTorsionFree Γ] :
    ∀ᵐ z ∂((canonicalArea Γ).prod (canonicalArea Γ)),
      ∀ u v : ℍ, project Γ u = z.1 → project Γ v = z.2 →
      ∀ (Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Λ ℍ]
        (u' v' : ℍ) (D : ℝ), DiamLe Λ D → 0 < D →
        ((arrivals Λ u' v' ∩ Icc 0 (171 * D) ⊆ arrivals Γ u v) ∨
         ∃ a : ℝ, 0 ≤ a ∧ arrivals Λ u' v' ∩ Icc a (a + 344 * D) ⊆ arrivals Γ u v) →
        PointedCover Γ Λ u v u' v' := by
  sorry

/-- The same presented deck transport implies containment of the full calibrated arrival sets. -/
theorem presented_cover_converse (Γ Λ : Subgroup PGL(2, ℝ)) (u v u' v' : ℍ) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ)
    (hPorts : PresentedPorts Γ Λ A u v u' v') :
    arrivals Λ u' v' ⊆ arrivals Γ u v := by
  sorry

/-- Complete equality on one geometry window forces an actual pointed isometry. -/
theorem two_sided_pointed_isometry (Γ : Subgroup PGL(2, ℝ))
    [IsMulTorsionFree Γ] [ProperlyDiscontinuousSMul Γ ℍ] [CompactSpace (Surface Γ)] :
    ∀ᵐ q ∂((canonicalArea Γ).prod (canonicalArea Γ)),
      ∀ u v : ℍ, project Γ u = q.1 → project Γ v = q.2 →
      ∀ (Λ : Subgroup PGL(2, ℝ)) [IsMulTorsionFree Λ] [ProperlyDiscontinuousSMul Λ ℍ]
        [CompactSpace (Surface Λ)] (u' v' : ℍ) (D : ℝ),
        DiamLe Γ D → DiamLe Λ D → 0 < D → ∀ I : Set ℝ, GeometryWindow D I →
        arrivals Γ u v ∩ I = arrivals Λ u' v' ∩ I →
        PointedIsometry Γ Λ u v u' v' := by
  sorry

end C179Geometry
