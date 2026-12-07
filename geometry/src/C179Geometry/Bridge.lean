/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import C179Geometry.Model
public import LeanPool.C179Clock.C179Cover.ClockGeometry

@[expose] public section
noncomputable section

namespace C179Geometry
open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups

attribute [local instance] surfaceBorel upperBorel

theorem project_eq (Γ : Subgroup PGL(2, ℝ)) (x : ℍ) :
    project Γ x = C179Analytic.QuotientPortPairDescent.project Γ x := rfl

theorem arrivals_eq (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    arrivals Γ u v = C179Cover.nativeCalibratedArrivals Γ u v := rfl

theorem marks_eq (Γ : Subgroup PGL(2, ℝ)) (u v : ℍ) :
    arrivals Γ u v = C179Ax.UnmarkedTrain.marks Γ u v := rfl

theorem geometryWindow_eq (D : ℝ) (I : Set ℝ) :
    GeometryWindow D I = C179Cover.GeometryWindow D I := rfl

theorem positiveHost_eq (Γ : Subgroup PGL(2, ℝ)) :
    PositiveHost Γ = A62U5.Deck.PositiveHost Γ := rfl

theorem canonicalArea_eq (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [IsMulTorsionFree Γ] : canonicalArea Γ = C179Cover.c179E3OriginalHostArea Γ := by
  have h : ∃ S : Set ℍ, BorelFundamentalDomain Γ S :=
    C179Cover.c179_E3_original_native_borel_fundamental_domain Γ
  rw [canonicalArea, dite_eq_left h]
  rfl

theorem orbitDistance_eq (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    (p q : Surface Γ) : orbitDistance Γ p q = A62U5.Deck.orbitDistance Γ p q := by
  calc
    orbitDistance Γ p q =
        A62U5.Deck.orbitDistance Γ (Quotient.mk _ p.out) (Quotient.mk _ q.out) := rfl
    _ = _ := by rw [Quotient.out_eq, Quotient.out_eq]

theorem diamLe_eq (Γ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ] (D : ℝ) :
    DiamLe Γ D = A62U5.Deck.DiamLe Γ D := by
  simp only [DiamLe, A62U5.Deck.DiamLe, orbitDistance_eq]

theorem transport_eq (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) :
    transport Γ Λ A = C179Cover.c179E3NativeQuotientMap Γ Λ A hInc := by
  funext q
  calc
    transport Γ Λ A q =
        C179Cover.c179E3NativeQuotientMap Γ Λ A hInc (Quotient.mk _ q.out) := rfl
    _ = _ := by rw [Quotient.out_eq]

theorem presentedPorts_iff (Γ Λ : Subgroup PGL(2, ℝ)) (A : PGL(2, ℝ))
    (hInc : Λ.map (MulAut.conj A).toMonoidHom ≤ Γ) (u v u' v' : ℍ) :
    PresentedPorts Γ Λ A u v u' v' ↔
      let F := C179Cover.c179E3NativeQuotientMap Γ Λ A hInc
      ((F (C179Cover.c179E3NativeOrbitPoint Λ u') = C179Cover.c179E3NativeOrbitPoint Γ u ∧
        F (C179Cover.c179E3NativeOrbitPoint Λ v') = C179Cover.c179E3NativeOrbitPoint Γ v) ∨
       (F (C179Cover.c179E3NativeOrbitPoint Λ u') = C179Cover.c179E3NativeOrbitPoint Γ v ∧
        F (C179Cover.c179E3NativeOrbitPoint Λ v') = C179Cover.c179E3NativeOrbitPoint Γ u)) := by
  rw [PresentedPorts, transport_eq Γ Λ A hInc]
  rfl

theorem cover_eq (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [ProperlyDiscontinuousSMul Λ ℍ] (u v u' v' : ℍ) :
    PointedCover Γ Λ u v u' v' = C179Cover.c179NativeProp8Cover Γ Λ u v u' v' := by
  apply propext
  constructor
  · rintro ⟨A, hInc, hCover, hSurj, hFinite, hLocal, hPorts⟩
    refine ⟨A, hInc, ?_, ?_, ?_, ?_, (presentedPorts_iff Γ Λ A hInc u v u' v').mp hPorts⟩
    · simpa only [transport_eq Γ Λ A hInc] using hCover
    · simpa only [transport_eq Γ Λ A hInc] using hSurj
    · simpa only [transport_eq Γ Λ A hInc] using hFinite
    · simpa only [transport_eq Γ Λ A hInc, orbitDistance_eq] using hLocal
  · rintro ⟨A, hInc, hCover, hSurj, hFinite, hLocal, hPorts⟩
    refine ⟨A, hInc, ?_, ?_, ?_, ?_, (presentedPorts_iff Γ Λ A hInc u v u' v').mpr hPorts⟩ <;>
      simp only [transport_eq Γ Λ A hInc, orbitDistance_eq] <;> assumption

theorem isometry_eq (Γ Λ : Subgroup PGL(2, ℝ)) [ProperlyDiscontinuousSMul Γ ℍ]
    [ProperlyDiscontinuousSMul Λ ℍ] (u v u' v' : ℍ) :
    PointedIsometry Γ Λ u v u' v' = C179Cover.NativePointedIsometry Γ Λ u v u' v' := by
  simp only [PointedIsometry, C179Cover.NativePointedIsometry, orbitDistance_eq,
    project, C179Cover.c179E3NativeOrbitPoint]

end C179Geometry
end
