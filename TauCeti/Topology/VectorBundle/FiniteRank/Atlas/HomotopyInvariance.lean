/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateHom
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.HomotopyInvariance
public import TauCeti.Topology.Homotopy.Homotopic.PathComponent
public import TauCeti.Topology.PathComponent

/-!
# Homotopy invariance of pullbacks of variable-rank bundle atlases

Over a paracompact R₁ base `X`, for instance a paracompact Hausdorff space, the pullbacks of a
variable-rank atlas `A : FiniteRankAtlas 𝕜 Y` along homotopic maps `f₀ f₁ : C(X, Y)` are isomorphic
(`TauCeti.FiniteRankAtlas.nonempty_pullback_iso_pullback_of_homotopic`). The scalars `𝕜` form a
complete normed `ℝ`-algebra, such as `ℝ` or `ℂ`. No bounded-rank, finite-cover or compactness
hypothesis is needed.

The rank of `A` is locally constant, so it is constant along each track `t ↦ H (t, x)` of a
homotopy `H` from `f₀` to `f₁`. Hence on the clopen locus of `X` where both pulled-back ranks equal
`n`, the homotopy restricts to a homotopy of maps into the rank-`n` stratum of `Y`, and the
constant-rank theorem `TauCeti.FiniteRankBundleCore.nonempty_pullback_iso_pullback_of_homotopic`
applies to the rank-`n` stratum core of `A`, the clopen locus being again paracompact. These
stratumwise isomorphisms assemble by `TauCeti.FiniteRankAtlas.ofStratumCoordinateHom` into a bundle
map which is bijective on every fibre, hence an isomorphism
(`TauCeti.FiniteRankAtlas.isIso_iff_bijective`).

The same criterion shows that a pulled-back bundle map is an isomorphism exactly when the original
map is bijective on the fibres over the image (`TauCeti.FiniteRankAtlas.isIso_pullbackMap_iff`,
`TauCeti.FiniteRankAtlas.pullbackIsoOfBijective`). Two isomorphisms `σ₀ σ₁ : A ≅ D` of atlases over
`X` are *homotopic through isomorphisms* (`CategoryTheory.Iso.FiniteRankAtlasHomotopic`) when they
are the ends of an isomorphism between the pullbacks of `A` and `D` to `X × [0, 1]`. Pullback along
a continuous map preserves this relation (`CategoryTheory.Iso.FiniteRankAtlasHomotopic.pullback`).
The straight line between two bundle maps `f g : A ⟶ D` is a bundle map over `X × [0, 1]`
(`TauCeti.FiniteRankAtlas.lineMapHom`); it gives such a homotopy when it is bijective on fibres.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, §1.2, Theorem 1.6.
-/

public section

open Bundle CategoryTheory

namespace TauCeti.FiniteRankAtlas

section PullbackIso

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X X' : Type*} [TopologicalSpace X]
  [TopologicalSpace X'] (f : C(X', X)) {A D : FiniteRankAtlas 𝕜 X}

/-- A pulled-back bundle morphism is an isomorphism exactly when the original morphism is
bijective on every fibre over the image of the map. -/
theorem isIso_pullbackMap_iff (g : A ⟶ D) :
    IsIso (pullbackMap f g) ↔ ∀ x', Function.Bijective (g.fiberMap (f x')) := by
  simp only [isIso_iff_bijective, fiberMap_pullbackMap]
  -- The fibre `(A.pullback f).Fiber x'` is `A.Fiber (f x')` by definition (the rank of
  -- `pullback` is exposed for this), so the two sides agree after unfolding it.
  exact Iff.rfl

/-- The isomorphism `A.pullback f ≅ D.pullback f` given by a bundle morphism `g : A ⟶ D` that is
bijective on every fibre over the image of `f`. -/
noncomputable def pullbackIsoOfBijective (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) : A.pullback f ≅ D.pullback f :=
  haveI := (isIso_pullbackMap_iff f g).2 hg
  asIso (pullbackMap f g)

@[simp]
theorem pullbackIsoOfBijective_hom (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) :
    (pullbackIsoOfBijective f g hg).hom = pullbackMap f g := (rfl)

theorem fiberMap_pullbackIsoOfBijective_hom (g : A ⟶ D)
    (hg : ∀ x', Function.Bijective (g.fiberMap (f x'))) (x' : X') :
    (pullbackIsoOfBijective f g hg).hom.fiberMap x' = g.fiberMap (f x') := by
  rw [pullbackIsoOfBijective_hom, fiberMap_pullbackMap]

end PullbackIso

section LineMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] {X : Type*}
  [TopologicalSpace X] {A D : FiniteRankAtlas 𝕜 X}

/-- The straight line from a bundle map `f` to a bundle map `g`, as a bundle map over
`X × [0, 1]`. Its fibre map over `(x, t)` is `(1 - t) f_x + t g_x`. -/
noncomputable def lineMapHom (f g : A ⟶ D) :
    A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback ContinuousMap.fst :=
  AffineMap.lineMap (pullbackMap .fst f) (pullbackMap .fst g)
    (⟨fun p ↦ algebraMap ℝ 𝕜 p.2, by fun_prop⟩ : C(X × unitInterval, 𝕜))

/-- The fibre map of the straight line over `(x, t)` is the point at `t` of the straight line
between the fibre maps over `x`. -/
theorem fiberMap_lineMapHom (f g : A ⟶ D) (x : X) (t : unitInterval) :
    (lineMapHom f g).fiberMap (x, t) =
      AffineMap.lineMap (f.fiberMap x) (g.fiberMap x) (algebraMap ℝ 𝕜 t) := by
  simp only [lineMapHom, AffineMap.lineMap_apply_module', fiberMap_add, fiberMap_smul,
    fiberMap_sub, fiberMap_pullbackMap]
  -- The fibres of the pullbacks over `(x, t)` are literally those of `A` and `D` over `x`.
  rfl

@[simp] theorem fiberMap_lineMapHom_zero (f g : A ⟶ D) (x : X) :
    (lineMapHom f g).fiberMap (x, 0) = f.fiberMap x := by
  have h : AffineMap.lineMap (f.fiberMap x) (g.fiberMap x)
      (algebraMap ℝ 𝕜 ((0 : unitInterval) : ℝ)) = f.fiberMap x := by simp
  exact (fiberMap_lineMapHom f g x 0).trans h

@[simp] theorem fiberMap_lineMapHom_one (f g : A ⟶ D) (x : X) :
    (lineMapHom f g).fiberMap (x, 1) = g.fiberMap x := by
  have h : AffineMap.lineMap (f.fiberMap x) (g.fiberMap x)
      (algebraMap ℝ 𝕜 ((1 : unitInterval) : ℝ)) = g.fiberMap x := by simp
  exact (fiberMap_lineMapHom f g x 1).trans h

/-- The straight line from a bundle map to itself is constant. -/
@[simp] theorem lineMapHom_self (f : A ⟶ D) : lineMapHom f f = pullbackMap .fst f :=
  AffineMap.lineMap_same_apply _ _

end LineMap

end TauCeti.FiniteRankAtlas

namespace CategoryTheory.Iso

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {X : Type*} [TopologicalSpace X]
  {A D : FiniteRankAtlas 𝕜 X}

/-- Two isomorphisms `σ₀ σ₁ : A ≅ D` of bundle atlases over `X` are *homotopic through
isomorphisms* when they are the two ends of a continuous path of isomorphisms: an isomorphism of
the pullbacks of `A` and `D` to `X × [0, 1]` whose fibre maps over `(x, 0)` and `(x, 1)` are
those of `σ₀` and `σ₁`. -/
-- Expose the definition so that a homotopy can be built and destructured as an existential.
@[expose]
def FiniteRankAtlasHomotopic (σ₀ σ₁ : A ≅ D) : Prop :=
  ∃ σ : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ≅ D.pullback ContinuousMap.fst,
    ∀ x, σ.hom.fiberMap (x, 0) = σ₀.hom.fiberMap x ∧ σ.hom.fiberMap (x, 1) = σ₁.hom.fiberMap x

/-- Every isomorphism is homotopic to itself through the constant path. -/
theorem FiniteRankAtlasHomotopic.refl (σ : A ≅ D) : σ.FiniteRankAtlasHomotopic σ :=
  ⟨(FiniteRankAtlas.pullbackFunctor 𝕜 ContinuousMap.fst).mapIso σ, fun x ↦
    ⟨FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 0),
      FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 1)⟩⟩

/-- Pulling back along a continuous map preserves homotopies through isomorphisms. -/
theorem FiniteRankAtlasHomotopic.pullback {σ₀ σ₁ : A ≅ D} (h : σ₀.FiniteRankAtlasHomotopic σ₁)
    {X' : Type*} [TopologicalSpace X'] (f : C(X', X)) :
    ((FiniteRankAtlas.pullbackFunctor 𝕜 f).mapIso σ₀).FiniteRankAtlasHomotopic
      ((FiniteRankAtlas.pullbackFunctor 𝕜 f).mapIso σ₁) := by
  obtain ⟨σ, hσ⟩ := h
  -- Pulling `σ` back along `f × id` gives an isomorphism between the pullbacks along
  -- `f ∘ fst`, which are literally the iterated pullbacks (`FiniteRankAtlas.pullback_comp`).
  refine ⟨(FiniteRankAtlas.pullbackFunctor 𝕜 (f.prodMap (.id unitInterval))).mapIso σ,
    fun x ↦ ⟨?_, ?_⟩⟩
  · exact (FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 0)).trans <|
      (hσ (f x)).1.trans (FiniteRankAtlas.fiberMap_pullbackMap f σ₀.hom x).symm
  · exact (FiniteRankAtlas.fiberMap_pullbackMap _ σ.hom (x, 1)).trans <|
      (hσ (f x)).2.trans (FiniteRankAtlas.fiberMap_pullbackMap f σ₁.hom x).symm

end CategoryTheory.Iso

open unitInterval

namespace TauCeti.FiniteRankAtlas

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
  (A : FiniteRankAtlas 𝕜 Y) {f₀ f₁ : C(X, Y)}

variable [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜] [R1Space X] [ParacompactSpace X]

/-- On the locus where both pulled-back ranks are `n`, the pullbacks of the rank-`n` stratum core
of `A` along the two ends of a homotopy are isomorphic. -/
private theorem nonempty_stratumIso (H : f₀.Homotopy f₁) (n : ℕ) :
    Nonempty (((A.pullback f₀).stratumCore n).pullback
        (stratumPairFst (A.pullback f₀) (A.pullback f₁) n n) ≅
      ((A.pullback f₁).stratumCore n).pullback
        (stratumPairSnd (A.pullback f₀) (A.pullback f₁) n n)) := by
  have hS : IsClosed {x : X | (A.pullback f₀).rank x = n ∧ (A.pullback f₁).rank x = n} :=
    ((A.pullback f₀).rank.isLocallyConstant.isClopen_fiber n).isClosed.inter
      ((A.pullback f₁).rank.isLocallyConstant.isClopen_fiber n).isClosed
  have : ParacompactSpace (StratumPair (A.pullback f₀) (A.pullback f₁) n n) :=
    hS.isClosedEmbedding_subtypeVal.paracompactSpace
  -- The stratum cores of the two pullbacks are pullbacks of the stratum core of `A`
  -- (`stratumCore_pullback`), and a pullback of a pullback is literally the pullback along the
  -- composite (`FiniteRankBundleCore.pullback_comp`); both hold by `rfl`. On this locus, `H`
  -- runs inside the rank-`n` stratum of `Y`, so it restricts to a homotopy into that stratum.
  exact (A.stratumCore n).nonempty_pullback_iso_pullback_of_homotopic <|
    .codRestrict (A.rank.isLocallyConstant.isClopen_fiber n).pathComponent_subset
      (f₀ := (f₀.restrictPreimage _).comp (stratumPairFst (A.pullback f₀) (A.pullback f₁) n n))
      (f₁ := (f₁.restrictPreimage _).comp (stratumPairSnd (A.pullback f₀) (A.pullback f₁) n n))
      ⟨(H.compContinuousMap ⟨Subtype.val, continuous_subtypeVal⟩).cast
        (ContinuousMap.ext fun x ↦ congrArg (Subtype.val ∘ f₀.restrictPreimage {y | A.rank y = n})
          (stratumPairFst_apply (A.pullback f₀) (A.pullback f₁) n n x).symm)
        (ContinuousMap.ext fun x ↦ congrArg (Subtype.val ∘ f₁.restrictPreimage {y | A.rank y = n})
          (stratumPairSnd_apply (A.pullback f₀) (A.pullback f₁) n n x).symm)⟩

/-- The coordinate morphisms on the joint rank strata of the two pullbacks: the chosen
isomorphism on the diagonal strata, and zero on the others, which are empty. -/
private noncomputable def stratumHom (H : f₀.Homotopy f₁) (m n : ℕ) :
    StratumCoordinateHom (A.pullback f₀) (A.pullback f₁) m n :=
  if h : m = n then by subst h; exact (A.nonempty_stratumIso H m).some.hom else 0

/-- The coordinate morphisms `stratumHom` are bijective on every fibre: the joint rank strata off
the diagonal are empty, and on the diagonal they are isomorphisms. -/
private theorem bijective_fiberMap_stratumHom (H : f₀.Homotopy f₁) (m n : ℕ)
    (x : StratumPair (A.pullback f₀) (A.pullback f₁) m n) :
    Function.Bijective ((A.stratumHom H m n).fiberMap x) := by
  obtain rfl : m = n :=
    (ContinuousMap.Homotopic.apply_mem ⟨H⟩
      (A.rank.isLocallyConstant.isClopen_fiber m).pathComponent_subset
      x.property.1 : A.rank (f₁ x.val) = m).symm.trans x.property.2
  simp only [stratumHom, ↓reduceDIte]
  exact (FiniteRankBundleCore.isIso_iff_bijective _).1 inferInstance x

/-- **Homotopy invariance of variable-rank bundles.** Over a paracompact R₁ base, the pullbacks of
a variable-rank atlas along homotopic maps are isomorphic. -/
theorem nonempty_pullback_iso_pullback_of_homotopic (h : f₀.Homotopic f₁) :
    Nonempty (A.pullback f₀ ≅ A.pullback f₁) := by
  obtain ⟨H⟩ := h
  have := (isIso_iff_bijective (ofStratumCoordinateHom (A.stratumHom H))).2 fun x ↦ by
    rw [fiberMap_ofStratumCoordinateHom, ContinuousLinearMap.coe_coe]
    exact A.bijective_fiberMap_stratumHom H _ _ _
  exact ⟨asIso (ofStratumCoordinateHom (A.stratumHom H))⟩

end TauCeti.FiniteRankAtlas
