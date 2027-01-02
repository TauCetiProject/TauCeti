/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Pair.Points
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Hecke
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Reductive
public import TauCeti.NumberTheory.HeckeRing.Commensurated
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Basic
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# Data for the unramified Satake test

A rational Borel pair, with torus split over a finite unramified extension, specifies
the quasi-split group and torus used for normalized induction. A reductive integral
model supplies the hyperspecial subgroup. Only the subgroup is part of the
data, so isomorphic models with the same integral points give the same level.
The Iwasawa decomposition expresses every local point as the product of a Borel
point and an element of the level. Thus every double coset has a finite system of
representatives in the Borel.
-/

public noncomputable section

open ValuativeRel WithConv

namespace TauCeti

open IntegralModel TauCeti.CommHopfAlgCat

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

variable [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

/-- A choice of good data for the Satake relation at one place. -/
@[ext]
structure SatakeData (H : FiniteTypeCommHopfAlgCat.{u, u} k) where
  /-- A rational Borel and a maximal torus in it. -/
  pair : BorelPair H
  /-- The projection to the torus. -/
  projection : pair.TorusProjection
  /-- The torus splits over a finite unramified extension. -/
  unramified : pair.torusObj.IsUnramified
  /-- The compact open subgroup at which to take fixed vectors. -/
  level : Subgroup (WithConv (H →ₐ[k] k))
  /-- The level is the subgroup of integral points of some reductive model. -/
  hyperspecial : IsHyperspecialSubgroup 𝒪[k] level
  /-- The Iwasawa decomposition for this Borel and level. -/
  iwasawa : ∀ g : WithConv (H →ₐ[k] k),
    ∃ b ∈ pair.borelSubgroup k, ∃ x ∈ level, g = b * x

namespace SatakeData

open scoped PointTopology Pointwise

variable (D : SatakeData H)

/-- Any two hyperspecial levels in Satake data give a Hecke triple. -/
instance isHeckeTriple_level (E : SatakeData H) : IsHeckeTriple ⊤ D.level E.level := by
  obtain ⟨M, -, hM⟩ := (isHyperspecialSubgroup_iff _ _).mp D.hyperspecial
  obtain ⟨N, -, hN⟩ := (isHyperspecialSubgroup_iff _ _).mp E.hyperspecial
  rw [← hM, ← hN]
  infer_instance

/-- The double coset of `g` has a finite system of representatives in the Borel,
one for each left coset of the hyperspecial level. -/
theorem exists_isCosetSystem_fin_borelSubgroup (g : WithConv (H →ₐ[k] k)) :
    ∃ b : Fin ((ConjAct.toConjAct g • D.level).relIndex D.level) →
        D.pair.borelSubgroup k,
      D.level.IsCosetSystem D.level g fun i ↦ (b i).val := by
  refine (D.level.exists_isCosetSystem_fin_subtype_iff D.level
    g (D.pair.borelSubgroup k : Set _)).mpr ⟨inferInstance, ?_⟩
  intro x _
  obtain ⟨b, hb, a, ha, eq⟩ := D.iwasawa x
  exact ⟨b, hb, a, ha, eq.symm⟩

/-- The part of the level lying in the Borel, as a subgroup of the Borel's own points. -/
def borelLevel : Subgroup (WithConv (CommHopfAlgCat.quotient H.obj D.pair.borel →ₐ[k] k)) :=
  D.level.comap (quotientPointsHom H.obj D.pair.borel (CommAlgCat.of k k)).hom

/-- The Borel level is the inverse image of the integral level under the Borel inclusion. -/
theorem borelLevel_def :
    D.borelLevel = D.level.comap
      (quotientPointsHom H.obj D.pair.borel (CommAlgCat.of k k)).hom :=
  (rfl)

/-- Membership in the intrinsic Borel level is tested by inclusion in the ambient group. -/
theorem mem_borelLevel {b : WithConv (H.obj.quotient D.pair.borel →ₐ[k] k)} :
    b ∈ D.borelLevel ↔
      quotientPointsHom H.obj D.pair.borel (CommAlgCat.of k k) b ∈ D.level :=
  Iff.rfl

/-- The change of coordinates on Borel points preserves membership in the level. -/
-- Simplify membership before simplification changes the implicit point data.
@[simp↓]
theorem borelSubgroupContinuousMulEquiv_mem_borelLevel_iff (b : D.pair.borelSubgroup k) :
    D.pair.borelSubgroupContinuousMulEquiv k b ∈ D.borelLevel ↔ b.val ∈ D.level := by
  rw [mem_borelLevel, BorelPair.borelSubgroupContinuousMulEquiv,
    PointTopology.quotientPointsHom_quotientPointsSubgroupContinuousMulEquiv_symm]

/-- The intersection of the Borel with the level is compact in the Borel's own topology. -/
theorem isCompact_borelLevel :
    IsCompact (D.borelLevel : Set (WithConv (H.obj.quotient D.pair.borel →ₐ[k] k))) :=
  (PointTopology.isClosedEmbedding_quotientPointsHom k H.obj D.pair.borel).isProperMap
    |>.isCompact_preimage (D.hyperspecial.isCompact
      (isCompact_range isClosedEmbedding_ofId_integer.continuous))

end SatakeData

end TauCeti
