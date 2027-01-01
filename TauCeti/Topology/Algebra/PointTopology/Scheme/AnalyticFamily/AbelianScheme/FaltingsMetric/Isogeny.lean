/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Degree
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.FaltingsMetric.Basic
import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Isogeny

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

* `IsIsogeny.faltingsForm_map`: an isogeny multiplies the Faltings metric by its degree.
* `faltingsForm_map_of_isIso`: isomorphisms preserve the Faltings metric.

## References

* G. Faltings, C.-L. Chai, *Degeneration of Abelian Varieties*, Chapter V, the proof of
  Lemma 3.4.
-/

public section

open CategoryTheory AlgebraicGeometry Module exteriorPower ZLattice
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A B : AbelianScheme (Spec (.of ℂ))}

/-- **An isogeny multiplies the Faltings metric by its degree**: for an isogeny `f : A ⟶ B` of
complex abelian schemes, `⟨f^* α, f^* β⟩ = deg f ⟨α, β⟩`. -/
theorem IsIsogeny.faltingsForm_map {f : A ⟶ B} (hf : IsIsogeny f) {n : ℕ}
    (α β : ⋀[ℂ]^n B.toAbelianVariety.CotangentSpace) :
    A.faltingsForm n (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) α)
        (map n (AbelianVariety.cotangentSpaceMap (toAbelianVarietyHom f)) β) =
      AbelianVariety.deg (toAbelianVarietyHom f) * B.faltingsForm n α β := by
  have hA := A.isUniformization_uniformization
  have hB := B.isUniformization_uniformization
  -- The linear lift of `f` to the uniformising spaces is an isomorphism.
  let F := LinearEquiv.ofBijective _ (hf.linearLift_bijective hA hB)
  have hF : F.toLinearMap = hA.linearLift hB (toOverHom f) :=
    LinearMap.ext fun v ↦ LinearEquiv.ofBijective_apply _ v
  have hle : A.periodLattice ≤ B.periodLattice.comap (F.toLinearMap.restrictScalars ℤ) := by
    rw [hF]
    exact fun v hv ↦ hA.linearLift_mem_ker hB (toOverHom f) hv
  rw [faltingsForm_def, faltingsForm_def, uniformizationFormEquiv_map hA hB,
    uniformizationFormEquiv_map hA hB, ← hF, topFormInner_compLinearMap F hle, hF,
    hf.relIndex_periodLattice_eq_deg]

/-- **Isomorphisms preserve the Faltings metric.** -/
@[simp]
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
