/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.FaltingsMetric.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace
import TauCeti.Topology.Algebra.PointTopology.Scheme.AbelianScheme.AbelianVariety

/-!
# The Faltings metric and isogenies

Let `f : A ⟶ B` be an isogeny of abelian schemes over `Spec ℂ`. The tangent map of `f` at zero is an
isomorphism that carries the period lattice of `A` onto a sublattice of the period lattice of `B`,
whose index is the order `deg f` of the kernel of `A(ℂ) → B(ℂ)`. Hence pulling back invariant
top-degree forms multiplies the Faltings metric by the degree:

`⟨f^* α, f^* β⟩ = deg f ⟨α, β⟩`.

In particular isomorphisms are isometries.

## Main results

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `IsIsogeny.natCard_ker_mapMonoidHom_eq_deg`: the kernel of an isogeny on complex points has
  `deg f` elements.
* `IsIsogeny.faltingsForm_map`: an isogeny multiplies the Faltings metric by its degree.
* `faltingsForm_map_of_isIso`: isomorphisms preserve the Faltings metric.

## References

* G. Faltings, C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter V, the proof of
  Proposition 4.5.
-/

public section

open CategoryTheory AlgebraicGeometry Module exteriorPower ZLattice
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- **The kernel of an isogeny on complex points** has as many elements as the degree. -/
theorem IsIsogeny.natCard_ker_mapMonoidHom_eq_deg {f : A ⟶ B} (hf : IsIsogeny f) :
    Nat.card (mapMonoidHom (R := ℂ) (toOverHom f)).ker =
      AbelianVariety.deg (toAbelianVarietyHom f) := by
  have hf' := (isIsogeny_toAbelianVarietyHom_iff f).2 hf
  have := hf'.etale_of_charZero
  rw [← hf'.natCard_ker_eq_deg ℂ]
  -- The group `Points` is the group of morphisms over `Spec ℂ`, written additively.
  refine (Nat.card_congr (Equiv.subtypeEquiv
    (Additive.ofMul.trans (A.pointsEquiv ℂ).toEquiv) fun P ↦ ?_)).symm
  have h : AbelianVariety.Points.mapHom ℂ (toAbelianVarietyHom f) (.ofMul P) = 0 ↔
      (A.pointsEquiv ℂ (.ofMul P)).toMul ∈ (mapMonoidHom (R := ℂ) (toOverHom f)).ker := by
    rw [← EmbeddingLike.map_eq_zero_iff (f := B.pointsEquiv ℂ), pointsEquiv_mapHom]
    exact .rfl
  have h' : AbelianVariety.Points.mapHom ℂ (toAbelianVarietyHom f) (.ofMul P) = 0 ↔
      P ≫ AbelianVariety.Hom.toOverHom (toAbelianVarietyHom f) = 1 := by
    rw [← toMul_eq_one, AbelianVariety.Points.toMul_mapHom, toMul_ofMul]
  refine Iff.trans ?_ h
  rw [MonoidHom.mem_ker, IsMonHom.monoidHom_apply]
  exact h'.symm

/-- The index of the period lattice of `A` in the preimage of the period lattice of `B` under the
linear lift of an isogeny is the degree. -/
private theorem relIndex_periodLattice_eq_deg {f : A ⟶ B} (hf : IsIsogeny f)
    (F : (Fin (A.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ) →ₗ[ℂ]
      Fin (B.relativeDimension (IsLocalRing.closedPoint ℂ)) → ℂ)
    (hF : ∀ v, B.uniformization (F v) =
      .ofMul (mapMonoidHom (R := ℂ) (toOverHom f) (A.uniformization v).toMul)) :
    A.periodLattice.toAddSubgroup.relIndex
        (B.periodLattice.comap (F.restrictScalars ℤ)).toAddSubgroup =
      AbelianVariety.deg (toAbelianVarietyHom f) := by
  have h : (B.periodLattice.comap (F.restrictScalars ℤ)).toAddSubgroup =
      (mapMonoidHom (R := ℂ) (toOverHom f)).toAdditive.ker.comap A.uniformization := by
    ext v
    have hv : F v ∈ B.periodLattice ↔ A.uniformization v ∈
        (mapMonoidHom (R := ℂ) (toOverHom f)).toAdditive.ker := by
      rw [mem_periodLattice_iff, hF, AddMonoidHom.mem_ker]
      rfl
    exact hv
  rw [h, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.relIndex_ker,
    AddSubgroup.map_comap_eq_self_of_surjective A.isUniformization_uniformization.surjective,
    ← hf.natCard_ker_mapMonoidHom_eq_deg]
  rfl

/-- **An isogeny multiplies the Faltings metric by its degree**: for an isogeny `f : A ⟶ B` of
complex abelian schemes, `⟨f^* α, f^* β⟩ = deg f ⟨α, β⟩`. -/
theorem IsIsogeny.faltingsForm_map {f : A ⟶ B} (hf : IsIsogeny f) {n : ℕ}
    (α β : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) α)
        (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) β) =
      AbelianVariety.deg (toAbelianVarietyHom f) * B.faltingsForm n α β := by
  have hf' := (isIsogeny_toAbelianVarietyHom_iff f).2 hf
  have hA := A.isUniformization_uniformization
  have hB := B.isUniformization_uniformization
  -- The linear lift of `f` to the uniformising spaces is an isomorphism, as the tangent map is.
  have hbij : Function.Bijective (hA.linearLift hB (toOverHom f)) := by
    have h : hA.linearLift hB (toOverHom f) = (toAbelianVarietyTangentSpaceEquiv hB).symm ∘
        AbelianVariety.tangentSpaceMap (toAbelianVarietyHom f) ∘
          toAbelianVarietyTangentSpaceEquiv hA := funext fun v ↦ by
      rw [Function.comp_apply, Function.comp_apply, LinearEquiv.eq_symm_apply,
        toAbelianVarietyTangentSpaceEquiv_linearLift]
    rw [h]
    exact (LinearEquiv.bijective _).comp ((hf'.bijective_tangentSpaceMap
      (Nat.cast_ne_zero.2 (AbelianVariety.deg_pos hf').ne')).comp (LinearEquiv.bijective _))
  let F := LinearEquiv.ofBijective _ hbij
  have hpull (x : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
      uniformizationFormEquiv hA n
          (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) x) =
        (uniformizationFormEquiv hB n x).compLinearMap F.toLinearMap := by
    ext v
    rw [uniformizationFormEquiv_apply, AbelianVariety.exteriorPowerCotangentEquiv_map,
      AlternatingMap.compLinearMap_apply, AlternatingMap.compLinearMap_apply,
      uniformizationFormEquiv_apply]
    exact congrArg _ (funext fun i ↦
      (toAbelianVarietyTangentSpaceEquiv_linearLift hA hB f (v i)).symm)
  have hF (v) : B.uniformization (F v) =
      .ofMul (mapMonoidHom (R := ℂ) (toOverHom f) (A.uniformization v).toMul) := by
    rw [mapMonoidHom_apply]
    exact hA.apply_linearLift hB (toOverHom f) v
  have hle : A.periodLattice ≤ B.periodLattice.comap (F.toLinearMap.restrictScalars ℤ) :=
    fun v hv ↦ hA.linearLift_mem_ker hB (toOverHom f) hv
  rw [faltingsForm_def, faltingsForm_def, hpull, hpull, topFormInner_compLinearMap F hle,
    relIndex_periodLattice_eq_deg hf F.toLinearMap hF]

/-- **Isomorphisms preserve the Faltings metric.** -/
theorem faltingsForm_map_of_isIso (f : A ⟶ B) [IsIso f] {n : ℕ}
    (α β : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) α)
        (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) β) =
      B.faltingsForm n α β := by
  have : IsIso (toAbelianVarietyHom f) := by
    rw [← toAbelianVarietyFunctor_map]
    exact Functor.map_isIso toAbelianVarietyFunctor f
  rw [(isIsogeny_of_isIso f).faltingsForm_map, AbelianVariety.deg_eq_one_of_isIso, Nat.cast_one,
    one_mul]

end TauCeti.AlgebraicGeometry.AbelianScheme
