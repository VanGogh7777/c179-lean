module

public import C179Fold.Model
public import Mathlib.MeasureTheory.Measure.WithDensity
public import C179Analytic.QuotientPortPairDescent
import Mathlib.Tactic.Linarith

public section
noncomputable section
namespace C179Ax.ChartClockCut
open A62U5.Deck Set MeasureTheory MeasureTheory.Measure Matrix
open scoped UpperHalfPlane MatrixGroups ENNReal

@[expose] def chartArea (s : Set Chart) : Measure Chart :=
  (chartLeb.restrict s).withDensity (fun x => ENNReal.ofReal (((x.val 1*x.val 3)^2)⁻¹))

/-- The exact upstairs reference measure used by the new complete-window
call qualifies for the two measure hypotheses of the old rational filter. -/
theorem chart_interface (s : Set Chart) : SFinite (chartArea s) ∧ chartArea s ≪ chartLeb := by
  have op : IsOpen chartSet := (isOpen_lt continuous_const (continuous_apply 1)).inter
    (isOpen_lt continuous_const (continuous_apply 3))
  have : LocallyCompactSpace Chart := op.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : IsFiniteMeasureOnCompacts chartLeb := .comap' _ continuous_subtype_val
    (MeasurableEmbedding.subtype_coe op.measurableSet)
  have : IsLocallyFiniteMeasure chartLeb := inferInstance
  have : SFinite chartLeb := inferInstance
  constructor
  · unfold chartArea;infer_instance
  · exact (withDensity_absolutelyContinuous _ _).trans absolutelyContinuous_restrict

/-- The original chart map and the old product quotient use the Borel
structure on each quotient factor, not Borel applied silently to a different
pair type. This explicit reflexivity ticket is a type-level compatibility check. -/
theorem product_borel (Γ : Subgroup PGL(2,ℝ)) :
    @Prod.instMeasurableSpace (HostSurface Γ) (HostSurface Γ)
      (C179Analytic.QuotientPortPairDescent.surfaceBorel Γ) (C179Analytic.QuotientPortPairDescent.surfaceBorel Γ) =
    @Prod.instMeasurableSpace (Quotient (MulAction.orbitRel Γ ℍ)) (Quotient (MulAction.orbitRel Γ ℍ))
      (borel _) (borel _) := rfl

/-- 12-mark rational filter sees a subset of the actual 13-mark timing window.
No converse inclusion or hidden orientability of the host is asserted. -/
theorem width_subset (o:Bool) (D t:ℝ) (hD:0≤D) :
    Icc t (t+(if o then 24*D else 46*D)) ⊆ Icc t (t+(if o then 26*D else 50*D)) := by
  intro z hz
  exact ⟨hz.1,hz.2.trans (by cases o <;> simp <;> linarith)⟩

end C179Ax.ChartClockCut
