/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inhomogeneous.Comparison
public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality

import TauCeti.Data.Fin.PartialProd
import TauCeti.Topology.Discrete

/-!
# Functoriality of continuous inhomogeneous cochains

Let `φ : H →ₜ* G` be a continuous group homomorphism, `X` a topological representation of `G` and
`Y` one of `H`, both with jointly continuous action maps, and `f : res φ X ⟶ Y` a morphism of
topological `H`-representations. Postcomposing with `f` and precomposing with `φ` in every entry
sends a continuous inhomogeneous cochain `c : C(Gⁿ, X)` to `f ∘ c ∘ φⁿ : C(Hⁿ, Y)`. This file
shows that these maps commute with the inhomogeneous differentials, giving the cochain map
`TopRep.continuousInhomogeneousCochainsMap φ f hX hY`, and that it is compatible with identities
and composition in the same way as Mathlib's `ContinuousCohomology.cochainsResMap`.

Over locally compact groups, the identification `TopRep.continuousInhomogeneousCochainsIso` of the
continuous inhomogeneous cochains with Mathlib's homogeneous cochains is natural: it carries
`TopRep.continuousInhomogeneousCochainsMap φ f hX hY` to `ContinuousCohomology.cochainsResMap φ f`
(`TopRep.continuousInhomogeneousCochainsIso_hom_naturality`). Consequently the identification
`TopRep.continuousInhomogeneousCochainsHomologyIso` of the cohomology of the inhomogeneous complex
with continuous cohomology carries the induced map on homology to
`ContinuousCohomology.resMap φ f n`
(`TopRep.continuousInhomogeneousCochainsHomologyIso_hom_naturality`). Taking `φ` to be the
identity gives the naturality in continuous equivariant coefficient maps alone.

When the coefficients are discrete, a surjective coefficient map induces surjections on continuous
inhomogeneous cochains in every degree
(`TopRep.continuousInhomogeneousCochainsMap_f_surjective_of_discrete`). This is the inhomogeneous
counterpart of
`TauCeti.ContinuousCohomology.continuousCochainsFunctor_map_f_surjective_of_discrete`.

## Main definitions

* `TopRep.continuousInhomogeneousCochainsMap`: the cochain map `c ↦ f ∘ c ∘ φⁿ` between the
  complexes of continuous inhomogeneous cochains induced by a compatible pair `(φ, f)`.

## Main results

* `TopRep.continuousInhomogeneousCochainsMap_id`, `TopRep.continuousInhomogeneousCochainsMap_comp`:
  the cochain maps are compatible with identities and composition.
* `TopRep.continuousInhomogeneousCochainsMap_f_surjective_of_discrete`: surjections onto discrete
  coefficients induce surjections on continuous inhomogeneous cochains.
* `TopRep.homogeneousCochainsLinearEquiv_cochainsMap`: dehomogenization commutes with the cochain
  maps, in each degree.
* `TopRep.continuousInhomogeneousCochainsIso_hom_naturality`: the comparison with the homogeneous
  cochains is natural.
* `TopRep.continuousInhomogeneousCochainsHomologyIso_hom_naturality`: the comparison of
  cohomology is natural.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2, Remark 2.2.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I §5.
-/

public section

namespace TopRep

open CategoryTheory ContinuousCohomology

universe u v w

variable {k : Type u} {G H K : Type v} [Ring k] [TopologicalSpace k]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  {X : TopRep.{max v w} k G} {Y : TopRep.{max v w} k H} {Z : TopRep.{max v w} k K}

/-- The `k`-linear map `C(Gⁿ, X) → C(Hⁿ, Y)`, `c ↦ f ∘ c ∘ φⁿ`, induced by a continuous group
homomorphism `φ : H →ₜ* G` and a morphism `f : res φ X ⟶ Y`. -/
private noncomputable def cochainsMapLinear (φ : H →ₜ* G) (f : res φ X ⟶ Y) (n : ℕ) :
    C(Fin n → G, X.V) →ₗ[k] C(Fin n → H, Y.V) :=
  (f.hom.toContinuousLinearMap.compLeftContinuous k (Fin n → H) ∘L
    ContinuousMap.compCLM k X.V
      (ContinuousMap.piMap fun _ : Fin n ↦ φ.toContinuousMap)).toLinearMap

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private theorem cochainsMapLinear_apply (φ : H →ₜ* G) (f : res φ X ⟶ Y) (n : ℕ)
    (c : C(Fin n → G, X.V)) (g : Fin n → H) :
    cochainsMapLinear φ f n c g = f.hom (c fun i ↦ φ (g i)) :=
  (rfl)

variable (X Y) in
/-- **Functoriality of continuous inhomogeneous cochains.** A continuous group homomorphism
`φ : H →ₜ* G` and a morphism of topological `H`-representations `f : res φ X ⟶ Y`, where `X` and
`Y` have jointly continuous action maps, induce the cochain map
`C(Gⁿ, X) → C(Hⁿ, Y)`, `c ↦ f ∘ c ∘ φⁿ`, between the complexes of continuous inhomogeneous
cochains. -/
noncomputable def continuousInhomogeneousCochainsMap (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2) :
    continuousInhomogeneousCochains X hX ⟶ continuousInhomogeneousCochains Y hY :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (cochainsMapLinear φ f n))
    fun n ↦ by
      ext c g
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        cochainsMapLinear_apply, CochainComplex.of_d, continuousInhomogeneousCochainsD_apply]
      rw [map_add, map_sum]
      congr 1
      -- `(res φ X).ρ h` is `X.ρ (φ h)` by definition (`ContRepresentation.restrict_apply`), and
      -- `Fin.tail` commutes with `φ` by definition, so this is the intertwining property of `f`.
      · exact f.hom.isIntertwining (g 0) _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul]
      exact congrArg (fun x ↦ (-1 : ℤ) ^ ((j : ℕ) + 1) • f.hom (c x))
        (Fin.comp_contractNth (· * ·) (· * ·) (map_mul φ) j g).symm

/-- In degree `n`, the cochain map sends `c` to `f ∘ c ∘ φⁿ`. -/
@[simp]
theorem continuousInhomogeneousCochainsMap_f_apply (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2) (n : ℕ) (c : C(Fin n → G, X.V))
    (g : Fin n → H) :
    ((continuousInhomogeneousCochainsMap X Y φ f hX hY).f n).hom c g =
      f.hom (c fun i ↦ φ (g i)) :=
  (rfl)

/-- The identity pair induces the identity cochain map. -/
@[simp]
theorem continuousInhomogeneousCochainsMap_id (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2) :
    continuousInhomogeneousCochainsMap X X (ContinuousMonoidHom.id G) (𝟙 X) hX hX = 𝟙 _ := by
  ext n c g
  -- Both sides send `c` to `c`; the statement itself identifies `res (id) X` with `X` by
  -- definition, as Mathlib's `ContinuousCohomology.cochainsResMap_id` does, so no rewrite applies.
  rfl

/-- The cochain map of a composite pair is the composite of the cochain maps. -/
@[reassoc]
theorem continuousInhomogeneousCochainsMap_comp (φ : H →ₜ* G) (ψ : K →ₜ* H) (f : res φ X ⟶ Y)
    (g : res ψ Y ⟶ Z) (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2)
    (hZ : Continuous fun p : K × Z.V ↦ Z.ρ p.1 p.2) :
    continuousInhomogeneousCochainsMap X Z (φ.comp ψ)
        ((resFunctor (ψ : K →* H)).map f ≫ g) hX hZ =
      continuousInhomogeneousCochainsMap X Y φ f hX hY ≫
        continuousInhomogeneousCochainsMap Y Z ψ g hY hZ := by
  ext n c x
  -- Both sides send `c` to `x ↦ g (f (c (φ (ψ x))))`, by
  -- `continuousInhomogeneousCochainsMap_f_apply` and the definition of restriction along `ψ`.
  rfl

/-! ### Surjectivity for discrete coefficients -/

/-- **Lifting continuous cochains along discrete surjections.** A surjective coefficient map onto a
representation with the discrete topology induces a surjection on continuous inhomogeneous
cochains in every degree: a continuous map `Gⁿ → Y` lifts along `f`. -/
theorem continuousInhomogeneousCochainsMap_f_surjective_of_discrete {X Y : TopRep.{max v w} k G}
    [DiscreteTopology Y.V] (f : X ⟶ Y) (hf : Function.Surjective f.hom)
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : G × Y.V ↦ Y.ρ p.1 p.2) (n : ℕ) :
    Function.Surjective
      ((continuousInhomogeneousCochainsMap X Y (ContinuousMonoidHom.id G) f hX hY).f n).hom := by
  intro (b : C(Fin n → G, Y.V))
  obtain ⟨e, he, hfe⟩ := TauCeti.exists_continuous_lift hf b.continuous
  exact ⟨(⟨e, he⟩ : C(Fin n → G, X.V)), ContinuousMap.ext fun g ↦
    (continuousInhomogeneousCochainsMap_f_apply (ContinuousMonoidHom.id G) f hX hY n _ g).trans
      (hfe g)⟩

/-! ### Naturality of the comparison with homogeneous cochains -/

variable [LocallyCompactSpace G] [LocallyCompactSpace H]

/-- **Dehomogenization commutes with the cochain maps.** For a compatible pair `(φ, f)`, the
dehomogenization of `cochainsMap φ f F` is `f ∘ F' ∘ φⁿ`, where `F'` is the dehomogenization of
the homogeneous cochain `F`. -/
theorem homogeneousCochainsLinearEquiv_cochainsMap (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2) (n : ℕ) (F : (homogeneousCochains X).X n) :
    homogeneousCochainsLinearEquiv Y hY n (((cochainsResMap φ f).f n).hom F) =
      ((continuousInhomogeneousCochainsMap X Y φ f hX hY).f n).hom
        (homogeneousCochainsLinearEquiv X hX n F) := by
  ext g
  -- A group homomorphism carries the partial products of `g` to those of `φ ∘ g`.
  rw [homogeneousCochainsLinearEquiv_apply, continuousInhomogeneousCochainsMap_f_apply,
    homogeneousCochainsLinearEquiv_apply,
    TauCeti.ContinuousCohomology.cochainsResMap_f_eq_invariantsResMap, TopRep.invariantsResMap,
    TopModuleCat.hom_ofHom,
    ContIntertwiningMap.mapInvariantsOfRes_apply, resolutionEval_resolutionResMap,
    funext (Fin.map_partialProd φ g)]
  -- The two sides differ only by unfolding `φ ∘ g` to `fun i ↦ φ (g i)`.
  rfl

/-- **Naturality of dehomogenization.** The inverse of
`TopRep.continuousInhomogeneousCochainsIso`, dehomogenization, carries the cochain map
`ContinuousCohomology.cochainsResMap φ f` of homogeneous cochains to the cochain map
`TopRep.continuousInhomogeneousCochainsMap φ f hX hY` of continuous inhomogeneous cochains. -/
@[reassoc]
theorem continuousInhomogeneousCochainsIso_inv_naturality (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2) :
    ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).map (cochainsResMap φ f) ≫
        (continuousInhomogeneousCochainsIso Y hY).inv =
      (continuousInhomogeneousCochainsIso X hX).inv ≫
        continuousInhomogeneousCochainsMap X Y φ f hX hY := by
  ext n F : 3
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    Functor.mapHomologicalComplex_map_f]
  rw [continuousInhomogeneousCochainsIso_inv_f_apply,
    continuousInhomogeneousCochainsIso_inv_f_apply]
  exact homogeneousCochainsLinearEquiv_cochainsMap φ f hX hY n F

/-- **Naturality of the comparison with homogeneous cochains.** Over locally compact groups, the
isomorphism `TopRep.continuousInhomogeneousCochainsIso` between the continuous inhomogeneous
cochains and Mathlib's homogeneous cochains, with topology forgotten, carries the cochain map
`TopRep.continuousInhomogeneousCochainsMap φ f hX hY` to `ContinuousCohomology.cochainsResMap φ f`.
-/
@[reassoc]
theorem continuousInhomogeneousCochainsIso_hom_naturality (φ : H →ₜ* G) (f : res φ X ⟶ Y)
    (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2) :
    continuousInhomogeneousCochainsMap X Y φ f hX hY ≫
        (continuousInhomogeneousCochainsIso Y hY).hom =
      (continuousInhomogeneousCochainsIso X hX).hom ≫
        ((forget₂ (TopModuleCat k) (ModuleCat k)).mapHomologicalComplex _).map
          (cochainsResMap φ f) := by
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv,
    continuousInhomogeneousCochainsIso_inv_naturality]

/-- **Naturality of the comparison of cohomology.** Over locally compact groups, the
identification `TopRep.continuousInhomogeneousCochainsHomologyIso` of the cohomology of the
continuous inhomogeneous cochains with continuous cohomology carries the map induced on homology
by `TopRep.continuousInhomogeneousCochainsMap φ f hX hY` to `ContinuousCohomology.resMap φ f n`. -/
@[reassoc]
theorem continuousInhomogeneousCochainsHomologyIso_hom_naturality (φ : H →ₜ* G)
    (f : res φ X ⟶ Y) (hX : Continuous fun p : G × X.V ↦ X.ρ p.1 p.2)
    (hY : Continuous fun p : H × Y.V ↦ Y.ρ p.1 p.2) (n : ℕ) :
    HomologicalComplex.homologyMap (continuousInhomogeneousCochainsMap X Y φ f hX hY) n ≫
        (continuousInhomogeneousCochainsHomologyIso Y hY n).hom =
      (continuousInhomogeneousCochainsHomologyIso X hX n).hom ≫
        (forget₂ (TopModuleCat k) (ModuleCat k)).map (ContinuousCohomology.resMap φ f n) := by
  rw [continuousInhomogeneousCochainsHomologyIso_hom,
    continuousInhomogeneousCochainsHomologyIso_hom, ← HomologicalComplex.homologyMap_comp_assoc,
    continuousInhomogeneousCochainsIso_hom_naturality, HomologicalComplex.homologyMap_comp,
    Category.assoc]
  exact congrArg (_ ≫ ·) (ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor _ _ n).map (cochainsResMap φ f))
    (forget₂ (TopModuleCat k) (ModuleCat k)))

end TopRep
