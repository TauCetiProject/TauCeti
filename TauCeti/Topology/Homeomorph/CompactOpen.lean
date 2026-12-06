/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.CompactOpen

/-!
# The compact-open topology on homeomorphisms

Give `X ≃ₜ Y` the topology induced by `f ↦ (f, f⁻¹)` into `C(X, Y) × C(Y, X)`, with the
compact-open topology on each factor. Inversion `X ≃ₜ Y → Y ≃ₜ X` is continuous because it swaps
the two factors, and composition `(X ≃ₜ Y) × (Y ≃ₜ Z) → X ≃ₜ Z` is continuous for locally compact
`Y` because composition is continuous on `C(X, Y) × C(Y, Z)` (`ContinuousMap.continuous_comp'`).
So for locally compact `X` the homeomorphism group `X ≃ₜ X` is a topological group
(`TauCeti.instIsTopologicalGroupHomeomorph`).

## Main definitions

* `TauCeti.instTopologicalSpaceHomeomorph`: the topology on `X ≃ₜ Y` induced by `f ↦ (f, f⁻¹)`.

## Main results

* `TauCeti.continuous_homeomorph_iff`: a map into `X ≃ₜ Y` is continuous exactly when it and its
  pointwise inverse are continuous into `C(X, Y)` and `C(Y, X)`.
* `TauCeti.continuous_homeomorph_symm`, `TauCeti.continuous_homeomorph_trans`: inversion, and
  composition through a locally compact space, are continuous; `Continuous.homeomorph_trans` is
  the pointwise form, for `fun_prop`.
* `TauCeti.instContinuousEvalHomeomorph`: the exponential law, evaluation
  `(X ≃ₜ Y) × X → Y` is jointly continuous for locally compact `X`, so Mathlib's
  `Continuous.eval` applies to families of homeomorphisms;
  `TauCeti.instContinuousEvalConstHomeomorph` is its hypothesis-free version at a fixed point.
* `TauCeti.instIsTopologicalGroupHomeomorph`: for locally compact `X`, `X ≃ₜ X` is a topological
  group.

## References

* B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton University Press (2012),
  Ch. 1, §1.4.
-/

public section

namespace TauCeti

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The **compact-open topology on homeomorphisms** `X ≃ₜ Y`: the topology induced by
`f ↦ (f, f⁻¹)` into `C(X, Y) × C(Y, X)`, each factor with the compact-open topology. -/
instance instTopologicalSpaceHomeomorph : TopologicalSpace (X ≃ₜ Y) :=
  .induced (fun f ↦ (f.toContinuousMap, f.symm.toContinuousMap)) inferInstance

/-- The topology on `X ≃ₜ Y` is induced by `f ↦ (f, f⁻¹)`. -/
theorem isInducing_homeomorph_toContinuousMap_prod :
    Topology.IsInducing fun f : X ≃ₜ Y ↦ (f.toContinuousMap, f.symm.toContinuousMap) :=
  ⟨rfl⟩

/-- A map into `X ≃ₜ Y` is continuous exactly when it and its pointwise inverse are continuous
into `C(X, Y)` and `C(Y, X)`. -/
theorem continuous_homeomorph_iff {g : Z → X ≃ₜ Y} :
    Continuous g ↔
      Continuous (fun z ↦ (g z).toContinuousMap) ∧
        Continuous (fun z ↦ (g z).symm.toContinuousMap) := by
  rw [isInducing_homeomorph_toContinuousMap_prod.continuous_iff, continuous_prodMk]
  rfl

/-- The inclusion `X ≃ₜ Y → C(X, Y)` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_toContinuousMap :
    Continuous fun f : X ≃ₜ Y ↦ f.toContinuousMap :=
  (continuous_homeomorph_iff.1 continuous_id).1

/-- Inversion followed by the inclusion `Y ≃ₜ X → C(Y, X)` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_symm_toContinuousMap :
    Continuous fun f : X ≃ₜ Y ↦ f.symm.toContinuousMap :=
  (continuous_homeomorph_iff.1 continuous_id).2

/-- Inversion `X ≃ₜ Y → Y ≃ₜ X` is continuous. -/
@[fun_prop]
theorem continuous_homeomorph_symm : Continuous fun f : X ≃ₜ Y ↦ f.symm :=
  continuous_homeomorph_iff.2
    ⟨continuous_homeomorph_symm_toContinuousMap, continuous_homeomorph_toContinuousMap⟩

/-- Pointwise composition `z ↦ (f z).trans (g z)` of continuous families of homeomorphisms is
continuous when `Y` is locally compact (relative to `Z` and to `X`). -/
@[fun_prop]
theorem _root_.Continuous.homeomorph_trans [LocallyCompactPair Y Z] [LocallyCompactPair Y X]
    {T : Type*} [TopologicalSpace T] {f : T → X ≃ₜ Y} {g : T → Y ≃ₜ Z} (hf : Continuous f)
    (hg : Continuous g) :
    Continuous fun t ↦ (f t).trans (g t) :=
  continuous_homeomorph_iff.2
    ⟨(continuous_homeomorph_toContinuousMap.comp hg).compCM
        (continuous_homeomorph_toContinuousMap.comp hf),
      (continuous_homeomorph_symm_toContinuousMap.comp hf).compCM
        (continuous_homeomorph_symm_toContinuousMap.comp hg)⟩

/-- Composition `(X ≃ₜ Y) × (Y ≃ₜ Z) → X ≃ₜ Z` is continuous when `Y` is locally compact
(relative to `Z` and to `X`). -/
theorem continuous_homeomorph_trans [LocallyCompactPair Y Z] [LocallyCompactPair Y X] :
    Continuous fun p : (X ≃ₜ Y) × (Y ≃ₜ Z) ↦ p.1.trans p.2 :=
  continuous_fst.homeomorph_trans continuous_snd

/-- Evaluation `X ≃ₜ Y → Y` at a fixed point is continuous, as it factors through `C(X, Y)`. -/
instance instContinuousEvalConstHomeomorph : ContinuousEvalConst (X ≃ₜ Y) X Y :=
  .of_continuous_forget continuous_homeomorph_toContinuousMap

/-- **Exponential law**: for `X` locally compact (relative to `Y`), evaluation
`(X ≃ₜ Y) × X → Y` is jointly continuous, as it factors through `C(X, Y)`. This gives
`Continuous.eval` (for `fun_prop`) on families of homeomorphisms. -/
instance instContinuousEvalHomeomorph [LocallyCompactPair X Y] : ContinuousEval (X ≃ₜ Y) X Y :=
  .of_continuous_forget continuous_homeomorph_toContinuousMap

/-- **The homeomorphism group of a locally compact space is a topological group** for the
compact-open topology of `f ↦ (f, f⁻¹)`. -/
instance instIsTopologicalGroupHomeomorph [LocallyCompactSpace X] :
    IsTopologicalGroup (X ≃ₜ X) where
  continuous_mul := continuous_homeomorph_trans.comp continuous_swap
  continuous_inv := continuous_homeomorph_symm

end TauCeti
