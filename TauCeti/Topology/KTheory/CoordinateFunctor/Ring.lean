/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.CoordinateFunctor
public import TauCeti.Topology.KTheory.Ring
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor.Tensor

/-!
# Multiplicative coordinate functors on topological `K⁰`

A continuous coordinate functor `Φ : TauCeti.CoordinateFunctor 𝕜 𝕜'` with additive bundle operation
induces an additive homomorphism `TauCeti.CoordinateFunctor.kZeroMap : K⁰(X; 𝕜) →+ K⁰(X; 𝕜')`. When
`Φ` sends lines to lines and its bundle operation commutes with tensor products up to isomorphism,
this homomorphism is a unital ring homomorphism `TauCeti.CoordinateFunctor.kZeroRingHom`.
Complexification and conjugation are of this form, with the isomorphisms supplied by
`TauCeti.CoordinateFunctor.mapAtlasTensorIso`; realification is not, as it sends lines to planes.

## Main definitions

* `TauCeti.CoordinateFunctor.kZeroRingHom`: the ring homomorphism `K⁰(X; 𝕜) →+* K⁰(X; 𝕜')`
  induced by a multiplicative coordinate functor.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2 and §2.1, for bundle operations induced by
  continuous functors and the ring `K(X)`.
-/

public section

namespace TauCeti.CoordinateFunctor

open CategoryTheory MonoidalCategory FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {𝕜' : Type w} [NontriviallyNormedField 𝕜']
  (Φ : CoordinateFunctor 𝕜 𝕜') (X : Type u) [TopologicalSpace X]
  [(Φ.atlasFunctor X).Additive] (h₁ : Φ.rank 1 = 1)
  (hmul : ∀ A D : FiniteRankAtlas 𝕜 X,
    Nonempty (Φ.mapAtlas (A ⊗ D) ≅ Φ.mapAtlas A ⊗ Φ.mapAtlas D))

/-- **A multiplicative coordinate functor on `K⁰`.** The homomorphism
`TauCeti.CoordinateFunctor.kZeroMap` as a unital ring homomorphism, when `Φ` preserves rank one and
its bundle operation commutes with tensor products up to isomorphism. -/
noncomputable def kZeroRingHom : TopologicalKZero 𝕜 X →+* TopologicalKZero 𝕜' X :=
  SplitK0.liftRingHom (SplitK0.lift.symm (Φ.kZeroMap X))
    (by
      rw [SplitK0.lift_symm_apply_obj, kZeroMap_of, SplitK0.one_def]
      exact SplitK0.of_congr (Φ.mapAtlasTensorUnitIso X h₁))
    fun A D ↦ by
      simp only [SplitK0.lift_symm_apply_obj, kZeroMap_of, SplitK0.of_mul_of]
      exact (hmul A D).elim SplitK0.of_congr

/-- The additive homomorphism underlying `Φ.kZeroRingHom X h₁ hmul` is `Φ.kZeroMap X`. -/
@[simp]
theorem kZeroRingHom_toAddMonoidHom :
    (Φ.kZeroRingHom X h₁ hmul : TopologicalKZero 𝕜 X →+ TopologicalKZero 𝕜' X) = Φ.kZeroMap X :=
  (SplitK0.liftRingHom_toAddMonoidHom _ _ _).trans (SplitK0.lift.apply_symm_apply _)

/-- The ring homomorphism `Φ.kZeroRingHom X h₁ hmul` is `Φ.kZeroMap X`. -/
@[simp]
theorem kZeroRingHom_apply (a : TopologicalKZero 𝕜 X) :
    Φ.kZeroRingHom X h₁ hmul a = Φ.kZeroMap X a :=
  DFunLike.congr_fun (Φ.kZeroRingHom_toAddMonoidHom X h₁ hmul) a

end TauCeti.CoordinateFunctor
