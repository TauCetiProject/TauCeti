/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Cohomology.Infinite
public import TauCeti.Topology.Grassmannian.Infinite.Classification
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.AlgebraicTopology.Cohomology.Point

/-!
# The first Stiefel–Whitney class of a real line bundle

Over a paracompact `R₁` space `X`, homotopy classes of maps `X → RP∞` classify real line bundles,
where `RP∞` is the rank-one infinite Grassmannian `TauCeti.infiniteGrassmannian ℝ 1`
(`TauCeti.infiniteGrassmannian.classificationEquiv`). The **first Stiefel–Whitney class**
`w₁(L) ∈ H¹(X; 𝔽₂)` of a real line bundle `L`
(`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass`, for a rank-one core) is the pullback
`f^* a` of the generator `a` of `H¹(RP∞; 𝔽₂)` (`TauCeti.RealProjectiveSpace.Infinite.generator`, the
unique nonzero class) along a classifying map `f : X → RP∞` of `L`, one along which the
tautological line pulls back to `L`. Two classifying maps of `L` are homotopic, so they pull `a`
back to the same class: `w₁(L) = f^* a` for every classifying map `f`
(`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_eq_of_iso_pullback`).

It has the following first properties.

* Isomorphic line bundles have the same class
  (`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_eq_of_iso`).
* It is natural under pullback along continuous maps of paracompact `R₁` spaces,
  `w₁(g^* L) = g^* w₁(L)` (`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_pullback`).
* The trivial line has `w₁ = 0` (`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_trivial`):
  it is classified by a constant map.
* The tautological line over `RP∞` has `w₁ = a`
  (`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_tautologicalCore`): it is classified by
  the identity.
* The tautological line over `RPⁿ`, pulled back along the stage `RPⁿ → RP∞`, has nonzero `w₁` for
  `n ≥ 1`
  (`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_pullback_toInfiniteGrassmannian_ne_zero`),
  since restriction `H¹(RP∞; 𝔽₂) → H¹(RPⁿ; 𝔽₂)` is injective. For `n = 1` this is the Möbius line
  over the circle `RP¹`, the basic example of a line bundle that is not trivial. The same holds
  for the tautological line of the finite Grassmannian `Gr₁(ℝⁿ⁺²)`
  (`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_ofBundle_finiteTautological_ne_zero`).

The class `w₁` of the tautological line of the projectivization `P(E)` of a real vector bundle `E`
is the degree-one class of the Leray–Hirsch description of `H*(P(E); 𝔽₂)`, whose relation defines
the higher Stiefel–Whitney classes of `E`.

## Main definitions

* `TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass`: `w₁(L) ∈ H¹(X; 𝔽₂)` of a rank-one real
  core `L` over a paracompact `R₁` space.

## References

* J. Milnor and J. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76, Princeton
  (1974), §5 and §7 (Theorem 7.1 and the axioms of §4).
* A. Hatcher, *Vector Bundles and K-Theory*, §3.1 (Theorem 3.1 and Proposition 3.10).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.FiniteRankBundleCore

open infiniteGrassmannian RealProjectiveSpace.Infinite

variable {X : Type} [TopologicalSpace X]

/-- Homotopic maps into `RP∞` pull the generator of `H¹(RP∞; 𝔽₂)` back to the same class. -/
private theorem singularCohomologyMap_generator_eq_of_homotopic
    {f g : C(X, infiniteGrassmannian ℝ 1)} (h : f.Homotopic g) :
    TopCat.singularCohomologyMap (TopCat.ofHom f) 1 generator =
      TopCat.singularCohomologyMap (TopCat.ofHom g) 1 generator := by
  rw [TopCat.Homotopy.congr_singularCohomologyMap (f := TopCat.ofHom f) (g := TopCat.ofHom g)
    h.some]

variable [ParacompactSpace X] [R1Space X]

/-- **The first Stiefel–Whitney class** `w₁(L) ∈ H¹(X; 𝔽₂)` of a real line bundle `L`, presented by
a rank-one core over a paracompact `R₁` space `X`: the pullback of the generator of `H¹(RP∞; 𝔽₂)`
along a classifying map of `L`
(`TauCeti.FiniteRankBundleCore.firstStiefelWhitneyClass_eq_of_iso_pullback`). -/
def firstStiefelWhitneyClass (L : FiniteRankBundleCore ℝ X) (hL : L.rank = 1) :
    (TopCat.of X).singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 1 :=
  Quotient.lift (s := ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩)
    (fun f : C(X, infiniteGrassmannian ℝ 1) ↦
      TopCat.singularCohomologyMap (TopCat.ofHom f) 1 generator)
    (fun _ _ h ↦ singularCohomologyMap_generator_eq_of_homotopic h)
    ((classificationEquiv ℝ X 1).symm (Quotient.mk _ ⟨L, hL⟩))

/-- **`w₁` is the pullback of the generator along any classifying map**: if the tautological line
pulls back along `f : X → RP∞` to a line isomorphic to `L`, then `w₁(L) = f^* a`. -/
theorem firstStiefelWhitneyClass_eq_of_iso_pullback {L : FiniteRankBundleCore ℝ X}
    (hL : L.rank = 1) {f : C(X, infiniteGrassmannian ℝ 1)}
    (e : (tautologicalCore ℝ 1).pullback f ≅ L) :
    L.firstStiefelWhitneyClass hL = TopCat.singularCohomologyMap (TopCat.ofHom f) 1 generator := by
  have hf : (classificationEquiv ℝ X 1).symm (Quotient.mk _ ⟨L, hL⟩) = Quotient.mk _ f := by
    rw [Equiv.symm_apply_eq, classificationEquiv_mk]
    exact Quotient.sound ⟨e.symm⟩
  rw [firstStiefelWhitneyClass, hf]
  exact (Quotient.lift_mk _ _ f)

/-- The first Stiefel–Whitney class of the pullback of the tautological line along `f : X → RP∞`
is the pullback `f^* a` of the generator of `H¹(RP∞; 𝔽₂)`. -/
theorem firstStiefelWhitneyClass_pullback_tautologicalCore (f : C(X, infiniteGrassmannian ℝ 1))
    (hL : ((tautologicalCore ℝ 1).pullback f).rank = 1) :
    ((tautologicalCore ℝ 1).pullback f).firstStiefelWhitneyClass hL =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 1 generator :=
  firstStiefelWhitneyClass_eq_of_iso_pullback hL (Iso.refl _)

/-- **Isomorphic line bundles have the same first Stiefel–Whitney class.** -/
theorem firstStiefelWhitneyClass_eq_of_iso {L L' : FiniteRankBundleCore ℝ X} (e : L ≅ L')
    (hL : L.rank = 1) (hL' : L'.rank = 1) :
    L.firstStiefelWhitneyClass hL = L'.firstStiefelWhitneyClass hL' := by
  obtain ⟨f, ⟨e₀⟩⟩ := exists_pullback_tautologicalCore_iso L hL
  rw [firstStiefelWhitneyClass_eq_of_iso_pullback hL e₀,
    firstStiefelWhitneyClass_eq_of_iso_pullback hL' (e₀ ≪≫ e)]

/-- **Naturality of the first Stiefel–Whitney class**: for a continuous map `g : X' → X` of
paracompact `R₁` spaces and a real line bundle `L` over `X`, `w₁(g^* L) = g^* w₁(L)`. -/
theorem firstStiefelWhitneyClass_pullback {X' : Type} [TopologicalSpace X'] [ParacompactSpace X']
    [R1Space X'] (L : FiniteRankBundleCore ℝ X) (hL : L.rank = 1) (g : C(X', X))
    (hL' : (L.pullback g).rank = 1) :
    (L.pullback g).firstStiefelWhitneyClass hL' =
      TopCat.singularCohomologyMap (TopCat.ofHom g) 1 (L.firstStiefelWhitneyClass hL) := by
  obtain ⟨f, ⟨e⟩⟩ := exists_pullback_tautologicalCore_iso L hL
  -- Pulling back `e` along `g` exhibits `f ∘ g` as a classifying map of `g^* L`, since
  -- `((tautologicalCore ℝ 1).pullback f).pullback g` is
  -- `(tautologicalCore ℝ 1).pullback (f.comp g)` (`pullback_comp`).
  have e' : (tautologicalCore ℝ 1).pullback (f.comp g) ≅ L.pullback g :=
    (pullbackFunctor g).mapIso e
  rw [firstStiefelWhitneyClass_eq_of_iso_pullback hL' e',
    firstStiefelWhitneyClass_eq_of_iso_pullback hL e, TopCat.ofHom_comp,
    TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]

/-- **The trivial line has vanishing first Stiefel–Whitney class**: it is classified by a constant
map, which is nullhomotopic. -/
@[simp]
theorem firstStiefelWhitneyClass_trivial (hL : (trivial ℝ X 1).rank = 1) :
    (trivial ℝ X 1).firstStiefelWhitneyClass hL = 0 := by
  rw [firstStiefelWhitneyClass_eq_of_iso_pullback hL
    (eqToIso ((tautologicalCore ℝ 1).pullback_const (basepoint ℝ 1))),
    TopCat.singularCohomologyMap_eq_zero_of_nullhomotopic
      (f := TopCat.ofHom (ContinuousMap.const X (basepoint ℝ 1)))
      ⟨basepoint ℝ 1, ContinuousMap.Homotopic.refl _⟩ one_ne_zero]
  simp only [ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **The tautological line over `RP∞` has first Stiefel–Whitney class the generator** of
`H¹(RP∞; 𝔽₂)`: it is classified by the identity. -/
@[simp]
theorem firstStiefelWhitneyClass_tautologicalCore (hL : (tautologicalCore ℝ 1).rank = 1) :
    (tautologicalCore ℝ 1).firstStiefelWhitneyClass hL = generator := by
  rw [firstStiefelWhitneyClass_eq_of_iso_pullback hL
    (eqToIso ((tautologicalCore ℝ 1).pullback_id)), TopCat.ofHom_id,
    TopCat.singularCohomologyMap_id, ConcreteCategory.id_apply]

/-- The first Stiefel–Whitney class of the tautological line of the finite Grassmannian
`Gr₁(ℝⁿ)` is the pullback of the generator of `H¹(RP∞; 𝔽₂)` along the stage `Gr₁(ℝⁿ) → RP∞`. -/
theorem firstStiefelWhitneyClass_ofBundle_finiteTautological (n : ℕ)
    (hL : (ofBundle ℝ 1 (finiteGrassmannian.Tautological ℝ 1 n)).rank = 1) :
    (ofBundle ℝ 1 (finiteGrassmannian.Tautological ℝ 1 n)).firstStiefelWhitneyClass hL =
      TopCat.singularCohomologyMap (TopCat.ofHom finiteGrassmannian.toInfiniteContinuousMap) 1
        generator :=
  firstStiefelWhitneyClass_eq_of_iso_pullback hL
    (finiteGrassmannian.pullbackTautologicalCoreIso 1 n)

/-- **The tautological line over `RPⁿ`, `n ≥ 1`, has nonzero first Stiefel–Whitney class**: its
class is the restriction of the generator of `H¹(RP∞; 𝔽₂)` along the stage `RPⁿ → RP∞`, which is
injective on `H¹`. For `n = 1` this is the Möbius line over the circle `RP¹`. -/
theorem firstStiefelWhitneyClass_pullback_toInfiniteGrassmannian_ne_zero {n : ℕ} (hn : n ≠ 0)
    (hL : ((tautologicalCore ℝ 1).pullback (RealProjectiveSpace.toInfiniteGrassmannian n)).rank =
      1) :
    ((tautologicalCore ℝ 1).pullback
      (RealProjectiveSpace.toInfiniteGrassmannian n)).firstStiefelWhitneyClass hL ≠ 0 := by
  rw [firstStiefelWhitneyClass_pullback_tautologicalCore]
  exact singularCohomologyMap_generator_ne_zero hn

/-- **The tautological line of `Gr₁(ℝⁿ⁺²)` has nonzero first Stiefel–Whitney class.** Through
`RPⁿ⁺¹ ≃ Gr₁(ℝⁿ⁺²)` its class restricts to that of the tautological line over `RPⁿ⁺¹`. -/
theorem firstStiefelWhitneyClass_ofBundle_finiteTautological_ne_zero (n : ℕ)
    (hL : (ofBundle ℝ 1 (finiteGrassmannian.Tautological ℝ 1 (n + 2))).rank = 1) :
    (ofBundle ℝ 1 (finiteGrassmannian.Tautological ℝ 1 (n + 2))).firstStiefelWhitneyClass hL ≠
      0 := by
  rw [firstStiefelWhitneyClass_ofBundle_finiteTautological]
  intro h
  apply singularCohomologyMap_generator_ne_zero n.succ_ne_zero
  -- The stage `RPⁿ⁺¹ → RP∞` is `RPⁿ⁺¹ ≃ Gr₁(ℝⁿ⁺²)` followed by the stage `Gr₁(ℝⁿ⁺²) → RP∞`.
  have hcomp :
      TopCat.ofHom (RealProjectiveSpace.homeomorphFiniteGrassmannian (n + 1)).toContinuousMap ≫
        TopCat.ofHom finiteGrassmannian.toInfiniteContinuousMap =
          TopCat.ofHom (RealProjectiveSpace.toInfiniteGrassmannian (n + 1)) :=
    TopCat.ext fun p ↦ (RealProjectiveSpace.toInfiniteGrassmannian_apply (n + 1) p).symm
  rw [← hcomp, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, h, map_zero]

end TauCeti.FiniteRankBundleCore
