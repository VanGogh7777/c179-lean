/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import C179Geometry.Bridge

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
  simpa only [canonicalArea_eq, diamLe_eq, cover_eq, isometry_eq, project_eq, marks_eq,
    geometryWindow_eq, positiveHost_eq] using
    C179Cover.actual_clock_then_pointed_geometry Γ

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
  simpa only [canonicalArea_eq, diamLe_eq, cover_eq, project_eq, arrivals_eq] using
    C179Cover.c179_E3_original_prop8_canonical_host_area Γ

/-- The same presented deck transport implies containment of the full calibrated arrival sets. -/
theorem presented_cover_converse (Γ Λ : Subgroup PGL(2, ℝ)) (u v u' v' : ℍ) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ)
    (hPorts : PresentedPorts Γ Λ A u v u' v') :
    arrivals Λ u' v' ⊆ arrivals Γ u v := by
  exact C179Cover.c179_E3_native_presented_cover_arrival_converse Γ Λ u v u' v' A hInc
    ((presentedPorts_iff Γ Λ A hInc u v u' v').mp hPorts)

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
  simpa only [canonicalArea_eq, diamLe_eq, isometry_eq, project_eq, arrivals_eq,
    geometryWindow_eq] using
    C179Cover.actual_canonical_area_two_sided_isometry Γ

end C179Geometry
