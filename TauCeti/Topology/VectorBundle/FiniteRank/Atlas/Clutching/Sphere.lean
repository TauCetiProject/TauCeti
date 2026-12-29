/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Contractible
public import TauCeti.Analysis.Fourier.AddCircle.FourierUnit
public import TauCeti.Topology.Compactification.OnePoint.ClosedDiscs
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Product
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Tensor

/-!
# Clutching bundles over the two-sphere and over products with it

Let `X` be a paracompact regular space, for instance a paracompact Hausdorff space, and consider
real or complex vector bundles. Let `S² = ℂ ∪ {∞}` be the Riemann sphere, glued from the unit disc
`D₀` about `0` and the unit disc `D∞` about `∞` with its reciprocal coordinate. Given bundles `E`
and `F` over `X` and an isomorphism `φ` of their pullbacks to `X × S¹`, generalized clutching puts
`E` over `X × D₀` and `F` over `X × D∞` and glues them by `φ`, from `D₀` to `D∞`
(`TauCeti.FiniteRankAtlas.sphereClutchingFunctor`). For instance `φ = z ↦ z` on the trivial line
over a point has transition function `z` from the coordinate on `D₀` to the coordinate on `D∞`.

* Every bundle over `X × S²` is clutched from an automorphism `f` over `X × S¹` of the pullback of a
  bundle `E` over `X`, and `f` can be chosen to be the identity over `X × {1}`
  (`TauCeti.FiniteRankAtlas.exists_sliceIso_eq_refl_and_nonempty_sphereClutchingFunctor_obj_iso`).
* Two data give isomorphic bundles exactly when they differ by a change of trivialization over
  `X × D₀` and `X × D∞`
  (`TauCeti.FiniteRankAtlas.nonempty_sphereClutchingFunctor_obj_iso_obj_iff`).
* Clutching over the sphere commutes with pullback in `X`
  (`TauCeti.FiniteRankAtlas.nonempty_sphereClutchingFunctor_obj_pullback_iso`).

The sphere functor is an abbreviation of `TauCeti.FiniteRankAtlas.prodClutchingFunctor`, so all the
results on that functor apply to it. Among them are the description of the gluing on vectors, the
clutching of the identity, and the homotopy class of the clutching automorphism
(`TauCeti.FiniteRankAtlas.exists_finiteRankAtlasHomotopic_conj_of_prodClutchingFunctor_obj_iso`).
The last uses that the boundary circles are nullhomotopic in the discs
(`TauCeti.nullhomotopic_circleToClosedBall`).

Over `S²` itself, the line bundle `L` clutched by the function `z ↦ z` on the circle, from `D₀` to
`D∞`, is `TauCeti.sphereLine`. It satisfies `L ⊕ L ≅ L² ⊕ 1`
(`TauCeti.nonempty_whitneySum_sphereLine_iso`).

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter II, §2.2.
* A. Hatcher, *Vector Bundles and K-Theory*, §2.1, the construction of bundles over `X × S²`
  from clutching functions.
-/

public section

open CategoryTheory Matrix OnePoint
open scoped CategoryTheory.Limits.CategoricalPullback

namespace TauCeti.FiniteRankAtlas

universe u v

variable (𝕜 : Type v) [RCLike 𝕜] (X : Type u) [TopologicalSpace X] [ParacompactSpace X]
  [RegularSpace X]

/-- **Generalized clutching over the sphere.** The bundle over `X × S²` glued from the pullback of
`P.fst` to `X × D₀` and the pullback of `P.snd` to `X × D∞` by the isomorphism `P.iso` over
`X × S¹`, from `D₀` to `D∞`. A point `ζ` of the circle has coordinate `ζ` in `D₀` and `ζ⁻¹` in `D∞`.
-/
noncomputable abbrev sphereClutchingFunctor :
    ProdClutchingData 𝕜 X Circle ⥤ FiniteRankAtlas 𝕜 (X × OnePoint ℂ) :=
  prodClutchingFunctor 𝕜 (isPushout_prod_disc X) (isClosedEmbedding_circleToClosedBall zero_lt_one)

variable {𝕜 X}

/-- **Every bundle over `X × S²` is clutched** from an automorphism `f`, over `X × S¹`, of the
pullback of a bundle `E` over `X`, and `f` can be chosen to be the identity over `X × {1}`. -/
theorem exists_sliceIso_eq_refl_and_nonempty_sphereClutchingFunctor_obj_iso
    (D : FiniteRankAtlas 𝕜 (X × OnePoint ℂ)) :
    ∃ (E : FiniteRankAtlas 𝕜 X)
      (f : E.pullback (ContinuousMap.fst : C(X × Circle, X)) ≅ E.pullback ContinuousMap.fst),
      sliceIso f 1 = Iso.refl _ ∧ Nonempty ((sphereClutchingFunctor 𝕜 X).obj ⟨E, E, f⟩ ≅ D) :=
  exists_sliceIso_eq_refl_and_nonempty_prodClutchingFunctor_obj_iso D 1

/-- **Change of trivialization over the sphere.** Two clutching data over `X × S¹` give isomorphic
bundles over `X × S²` exactly when there are isomorphisms `α` over `X × D₀` and `β` over `X × D∞`
with `Q.iso (x, ζ) ∘ α (x, ζ) = β (x, ζ⁻¹) ∘ P.iso (x, ζ)` for all `x : X` and `ζ : S¹`. -/
theorem nonempty_sphereClutchingFunctor_obj_iso_obj_iff {P Q : ProdClutchingData 𝕜 X Circle} :
    Nonempty ((sphereClutchingFunctor 𝕜 X).obj P ≅ (sphereClutchingFunctor 𝕜 X).obj Q) ↔
      ∃ (α : P.fst.pullback (ContinuousMap.fst : C(X × Metric.closedBall (0 : ℂ) 1, X)) ≅
            Q.fst.pullback ContinuousMap.fst)
        (β : P.snd.pullback (ContinuousMap.fst : C(X × Metric.closedBall (0 : ℂ) 1, X)) ≅
            Q.snd.pullback ContinuousMap.fst),
        ∀ (x : X) (ζ : Circle) (v : P.fst.Fiber x),
          Q.iso.hom.fiberMap (x, ζ) (α.hom.fiberMap (x, circleToClosedBall zero_le_one ζ) v) =
            β.hom.fiberMap (x, circleToClosedBall zero_le_one ζ⁻¹)
              (P.iso.hom.fiberMap (x, ζ) v) :=
  nonempty_prodClutchingFunctor_obj_iso_obj_iff

/-- Clutching over the sphere commutes with base change along `h : X' → X`. -/
theorem nonempty_sphereClutchingFunctor_obj_pullback_iso {X' : Type*} [TopologicalSpace X']
    [ParacompactSpace X'] [RegularSpace X'] (h : C(X', X)) (P : ProdClutchingData 𝕜 X Circle) :
    Nonempty ((sphereClutchingFunctor 𝕜 X').obj ⟨P.fst.pullback h, P.snd.pullback h,
      (pullbackFunctor 𝕜 (h.prodMap (.id Circle))).mapIso P.iso⟩ ≅
        ((sphereClutchingFunctor 𝕜 X).obj P).pullback (h.prodMap (.id (OnePoint ℂ)))) :=
  nonempty_prodClutchingFunctor_obj_pullback_iso h P

end TauCeti.FiniteRankAtlas

namespace TauCeti

open FiniteRankAtlas

/-- The line bundle over `S² = ℂ ∪ {∞}` clutched by the function `z ↦ z` on the circle, from the
unit disc `D₀` about `0` to the unit disc `D∞` about `∞`. -/
noncomputable def sphereLine : FiniteRankAtlas ℂ (OnePoint ℂ) :=
  matrixClutching isPushout_disc (isClosedEmbedding_circleToClosedBall zero_lt_one)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)

/-- The line bundle `L` is the bundle clutched by the `1 × 1` matrix `(z)`. -/
theorem sphereLine_def : sphereLine =
    matrixClutching isPushout_disc (isClosedEmbedding_circleToClosedBall zero_lt_one)
      (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit) := (rfl)

/-- The bundle `L` has rank one. -/
@[simp] theorem rank_sphereLine : sphereLine.rank = .const (OnePoint ℂ) 1 := by
  rw [sphereLine_def]
  exact rank_matrixClutching ..

/-- **The rotation isomorphism on the two-sphere** `L ⊕ L ≅ L² ⊕ 1`. -/
theorem nonempty_whitneySum_sphereLine_iso :
    Nonempty (whitneySum sphereLine sphereLine ≅
      whitneySum (tensor sphereLine sphereLine) (trivial ℂ (OnePoint ℂ) (.const _ 1))) := by
  obtain ⟨e⟩ := nonempty_whitneySum_matrixClutching_iso isPushout_disc
    (isClosedEmbedding_circleToClosedBall zero_lt_one)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
  obtain ⟨t⟩ := nonempty_matrixClutching_mul_iso_tensor isPushout_disc
    (isClosedEmbedding_circleToClosedBall zero_lt_one)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
    (GeneralLinearGroup.scalar (Fin 1) circleCoordinateUnit)
  rw [sphereLine_def]
  exact ⟨e ≪≫ whitneyMapIso t (.refl _)⟩

end TauCeti
