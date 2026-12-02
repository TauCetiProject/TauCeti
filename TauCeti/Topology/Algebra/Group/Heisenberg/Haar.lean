/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.Heisenberg.Bilinear
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.GroupExtension.FactorSet

/-!
# Product Haar measure on bilinear Heisenberg extensions

`TauCeti.HeisenbergGroup.Bilinear.isHaarMeasure_and_isMulRightInvariant_prodMeasure`
proves that the transported product of additive Haar measures is Haar and right invariant
for a measurable bilinear cocycle.
In particular, this covers continuous bilinear forms on finite-dimensional spaces over
nondiscrete local fields, with the Borel measurable structures.
It specializes `TauCeti.FactorSet.isHaarMeasure_prodMeasure` and
`TauCeti.FactorSet.isMulRightInvariant_prodMeasure` using the trivial coefficient action.
-/

public section

open MeasureTheory Multiplicative

namespace TauCeti.HeisenbergGroup.Bilinear

attribute [local instance] trivialMulDistribMulAction

/-- For a jointly measurable bilinear map `B`, the product of the additive Haar measures
`μ` on the central coordinate and `ν` on the vector coordinate is Haar and right invariant
after transport to the Heisenberg extension. The factor measures are s-finite, and the coordinate
product has its Borel measurable structure. See Weil, *Sur certains groupes d'opérateurs
unitaires*, Acta Math. 111 (1964), I, §§2–4. -/
theorem isHaarMeasure_and_isMulRightInvariant_prodMeasure {R C W : Type*} [CommSemiring R]
    [AddCommGroup C] [Module R C] [TopologicalSpace C] [MeasurableSpace C] [MeasurableAdd₂ C]
    [AddCommGroup W] [Module R W] [TopologicalSpace W] [MeasurableSpace W] [MeasurableAdd W]
    [BorelSpace (C × W)] (B : LinearMap.BilinMap R W C)
    (hB : Measurable fun p : W × W ↦ B p.1 p.2)
    (μ : Measure C) (ν : Measure W) [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    [SFinite μ] [SFinite ν] :
    (B.bilinearFactorSet.prodMeasure μ ν).IsHaarMeasure ∧
      (B.bilinearFactorSet.prodMeasure μ ν).IsMulRightInvariant := by
  let : MeasurableMul₂ (Multiplicative C) := ⟨measurable_add (M := C)⟩
  let : MeasurableMul (Multiplicative W) :=
    ⟨measurable_const_add (M := W), measurable_add_const (M := W)⟩
  let : SFinite (α := Multiplicative C) μ := ‹SFinite μ›
  let : SFinite (α := Multiplicative W) ν := ‹SFinite ν›
  let : BorelSpace (Multiplicative C × Multiplicative W) := ‹BorelSpace (C × W)›
  have hcocycle : Measurable ⇑B.bilinearFactorSet := by
    have hcoe : ⇑B.bilinearFactorSet = fun p ↦ ofAdd (B p.1.toAdd p.2.toAdd) :=
      funext fun p ↦ B.bilinearFactorSet_apply p.1 p.2
    rw [hcoe]
    exact measurable_ofAdd.comp (hB.comp
      ((measurable_toAdd.comp measurable_fst).prodMk (measurable_toAdd.comp measurable_snd)))
  let : Measure.IsMulRightInvariant (G := Multiplicative C) μ :=
    IsMulLeftInvariant.isMulRightInvariant (G := Multiplicative C) (μ := μ)
  let : Measure.IsMulRightInvariant (G := Multiplicative W) ν :=
    IsMulLeftInvariant.isMulRightInvariant (G := Multiplicative W) (μ := ν)
  refine ⟨B.bilinearFactorSet.isHaarMeasure_prodMeasure μ ν hcocycle ?_,
    B.bilinearFactorSet.isMulRightInvariant_prodMeasure μ ν hcocycle ?_⟩
  · intro w
    simp only [trivialMulDistribMulAction_smul]
    exact MeasurePreserving.id (α := Multiplicative C) μ
  · intro c
    simp only [trivialMulDistribMulAction_smul]
    exact measurable_const

end TauCeti.HeisenbergGroup.Bilinear
