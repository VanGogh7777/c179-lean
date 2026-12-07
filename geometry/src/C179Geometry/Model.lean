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
