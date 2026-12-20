/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Pi.Cup
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Functoriality

/-!
# Splitting off the first factor of a class on a tensor product of contracted resolutions

Let `M i` be finitely many contracted graded smooth discrete representations of a locally compact
group `G` in characteristic two, with coefficients `X i`. Their tensor product is contracted onto
`⨂ i, X i` (`TauCeti.smoothPiTensorProductContraction`), and a homogeneous invariant cocycle of it
has a class in the cohomology of `⨂ i, X i`. This file shows how such classes split into cup
products one factor at a time, so that the class of a tensor of cocycles over `Fin (k + 1)` is an
iterated cup product of the classes of the factors.

* The class does not depend on how the factors are indexed: reindexing the family along an
  equivalence `e : I ≃ J`, with any orders on `I` and `J`, carries classes to classes
  (`TauCeti.coeffMap_piTensorProductReindex_gradedCohomologyClass`).
* Over a single index `i₀`, the class is the class of the corresponding cocycle of the factor
  `M i₀`, computed through any contraction of that factor with the same augmentation
  (`TauCeti.coeffMap_piTensorProductSubsingletonEquiv_gradedCohomologyClass`, and
  `TauCeti.gradedCohomologyClass_subsingletonEquiv_symm` for a cocycle of the factor).
* Over `Fin (k + 1)`, the class of the tensor `PiTensorProduct.finConsEquiv` of a cocycle `x` of
  `M 0` with a cocycle `y` of the remaining factors is the cup product of the class of `x` with the
  class of `y`, for the prepending pairing `X 0 × ⨂ j, X j.succ → ⨂ i, X i`
  (`TauCeti.gradedCohomologyClass_smoothPiTensorProductConsPairing`).

The last statement reindexes `Fin (k + 1)` as the lexicographic sum of `{0}` and the remaining
indices (`OrderIso.finSuccSumLex`, `TauCeti.PiTensorProduct.reindex_finConsEquiv`) and applies the
splitting over two blocks (`TauCeti.gradedCohomologyClass_smoothPiTensorProductLexPairing`), whose
first block is a tensor product with a single factor. In the double-coset formula for Evens' norm
the factors are the tensor-induced resolutions of the Mackey subgroups, one for each double coset,
and the class of each factor is the norm of a cocycle from that subgroup; splitting off the factors
one at a time writes the restricted norm as a cup product of these norms.

## Main definitions

* `TauCeti.smoothPiTensorProductConsPairing`: the coefficient pairing
  `X 0 × ⨂ j, X j.succ → ⨂ i, X i` prepending the first factor.

## Main results

* `TauCeti.coeffMap_piTensorProductReindex_gradedCohomologyClass`: classes are invariant under
  reindexing the factors.
* `TauCeti.coeffMap_piTensorProductSubsingletonEquiv_gradedCohomologyClass` and
  `TauCeti.gradedCohomologyClass_subsingletonEquiv_symm`: over a single index, classes in the
  tensor product are classes in the factor.
* `TauCeti.smoothPiTensorProductConsPairing_bil_mem_totalDegreePiece` and
  `TauCeti.smoothPiTensorProductDifferential_consPairing_eq_zero`: degrees add under the
  prepending pairing, and it pairs cocycles to cocycles.
* `TauCeti.smoothPiTensorProductDifferential_consPairing`: the Leibniz rule for the
    prepending pairing.
* `TauCeti.gradedCohomologyClass_smoothPiTensorProductConsPairing`: the class of the tensor of a
  cocycle of the first factor with a cocycle of the remaining factors is the cup product of their
  classes.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*, Trans. Amer. Math.
  Soc. **108** (1963), §6, Proposition 2, for products of orbitwise classes.
* K. S. Brown, *Cohomology of Groups*, GTM 87, Springer (1982), Chapter V, §3, for the cup
  product and its independence of the resolution.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w x

variable {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

section Reindex

variable {I J : Type x} [Fintype I] [Fintype J]
  (M : I → DiscreteRep.{u, v, max v w} R G) (d : ∀ i, M i ⟶ M i)
  (hM : ∀ i (v : (M i).V), v + v = 0)
  (hdd : ∀ i, (d i).toLinearMap ∘ₗ (d i).toLinearMap = 0)
  (X : I → DiscreteRep.{u, v, max v w} R G)
  (ℳ : ∀ i, ℤ → Submodule R (M i).V)
  (hρ : ∀ i n g v, v ∈ ℳ i n → (M i).ρ g v ∈ ℳ i n)
  (hd : ∀ i, LinearMap.IsHomogeneous (d i).toLinearMap (ℳ i) (ℳ i) 1)
  (a : ∀ i, X i ⟶ M i) (ha : ∀ i v, (a i).toLinearMap v ∈ ℳ i 0)
  (π : ∀ i, (M i).V →ₗ[R] (X i).V) (h : ∀ i, Module.End R (M i).V)
  (hh : ∀ i, LinearMap.IsHomogeneous (h i) (ℳ i) (ℳ i) (-1))
  (hπa : ∀ i v, π i ((a i).toLinearMap v) = v)
  (hπ : ∀ i p, 0 < p → ∀ v ∈ ℳ i p, π i v = 0)
  (hneg : ∀ i p, p < 0 → ℳ i p = ⊥)
  (hdh : ∀ i v, (d i).toLinearMap (h i v) + h i ((d i).toLinearMap v) =
    v - (a i).toLinearMap (π i v))
  [LinearOrder I] [LinearOrder J] (e : I ≃ J)

/-- The contraction of the tensor product over `I`. -/
local notation "cI" => smoothPiTensorProductContraction M d hM hdd X ℳ hρ hd a ha π h
    hh hπa hπ hneg hdh

/-- The contraction of the tensor product over `J`, of the family reindexed along `e`. -/
local notation "cJ" => smoothPiTensorProductContraction (fun j ↦ M (e.symm j))
  (fun j ↦ d (e.symm j)) (fun j ↦ hM (e.symm j)) (fun j ↦ hdd (e.symm j)) (fun j ↦ X (e.symm j))
  (fun j ↦ ℳ (e.symm j)) (fun j ↦ hρ (e.symm j)) (fun j ↦ hd (e.symm j)) (fun j ↦ a (e.symm j))
  (fun j ↦ ha (e.symm j)) (fun j ↦ π (e.symm j)) (fun j ↦ h (e.symm j)) (fun j ↦ hh (e.symm j))
  (fun j ↦ hπa (e.symm j)) (fun j ↦ hπ (e.symm j)) (fun j ↦ hneg (e.symm j))
  (fun j ↦ hdh (e.symm j))

/-- **Classes do not depend on how the factors are indexed.** Reindexing the factors of a tensor
product of contracted resolutions along `e : I ≃ J`, with any orders on `I` and on `J`, carries
the class of a homogeneous invariant cocycle `z` to the class of the reindexed cocycle, read
through the reindexing of the coefficients. -/
theorem coeffMap_piTensorProductReindex_gradedCohomologyClass [LocallyCompactSpace G] {n : ℕ}
    {z : ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct M)).obj.V}
    (hz : z ∈ PiTensorProduct.totalDegreePiece I ℳ n)
    (hinv : ∀ g, ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct M)).obj.ρ g z = z)
    (hdz : (smoothPiTensorProductDifferential M d).hom.hom z = 0) :
    (continuousCohomologyFunctor _ _ n).map
        ((toSmoothDiscrete R G).map
            (DiscreteRep.piTensorProductReindex X e : DiscreteRep.piTensorProduct X ⟶
                DiscreteRep.piTensorProduct fun j ↦ X (e.symm j))).hom
        ((cI).gradedCohomologyClass z hz hinv hdz) =
      (cJ).gradedCohomologyClass (PiTensorProduct.reindex R (fun i ↦ (M i).V) e z)
        ((PiTensorProduct.reindex_mem_totalDegreePiece_iff ℳ e n z).2 hz)
        (fun g ↦ (DiscreteRep.piTensorProduct_ρ_reindex M e g z).trans (congrArg _ (hinv g)))
        ((smoothPiTensorProductDifferential_reindex M d e z).trans
          ((congrArg _ hdz).trans (map_zero _))) := by
  -- The reindexing of the resolutions is a chain map of degree zero over the reindexing of the
  -- coefficients.
  let F := ((toSmoothDiscrete R G).map
    (DiscreteRep.piTensorProductReindex M e : DiscreteRep.piTensorProduct M ⟶
      DiscreteRep.piTensorProduct fun j ↦ M (e.symm j))).hom
  have hFz (z) : F.hom z = PiTensorProduct.reindex R (fun i ↦ (M i).V) e z :=
    toSmoothDiscrete_map_piTensorProductReindex_hom_hom_apply M e z
  have hF : LinearMap.IsHomogeneous F.hom.toLinearMap (PiTensorProduct.totalDegreePiece I ℳ)
      (PiTensorProduct.totalDegreePiece J fun j ↦ ℳ (e.symm j)) 0 := by
    rw [show F.hom.toLinearMap = (PiTensorProduct.reindex R (fun i ↦ (M i).V) e).toLinearMap from
      LinearMap.ext hFz]
    exact PiTensorProduct.isHomogeneous_reindex e
  refine ((cI).coeffMap_gradedCohomologyClass (cJ) _ F hF
    (ConcreteCategory.hom_ext _ _ fun z ↦ by
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact ((congrArg _ (hFz z)).trans <| (smoothPiTensorProductDifferential_reindex M d e z).trans
        (hFz _).symm).symm)
    (fun x ↦ (hFz _).trans <| (congrArg (PiTensorProduct.reindex R (fun i ↦ (M i).V) e)
      (smoothPiTensorProductContraction_ι_apply ..)).trans <|
        (PiTensorProduct.map_reindex _ e x).symm.trans <| Eq.trans ?_
          (smoothPiTensorProductContraction_ι_apply ..).symm)
    hz hinv hdz).trans ?_
  · exact congrArg _ (toSmoothDiscrete_map_piTensorProductReindex_hom_hom_apply X e x).symm
  · congr 1
    exact hFz z

end Reindex

section Subsingleton

variable {I : Type x} [Fintype I] [Subsingleton I]
  (M : I → DiscreteRep.{u, v, max u v w x} R G) (d : ∀ i, M i ⟶ M i)
  (hM : ∀ i (v : (M i).V), v + v = 0)
  (hdd : ∀ i, (d i).toLinearMap ∘ₗ (d i).toLinearMap = 0)
  (X : I → DiscreteRep.{u, v, max u v w x} R G)
  (ℳ : ∀ i, ℤ → Submodule R (M i).V)
  (hρ : ∀ i n g v, v ∈ ℳ i n → (M i).ρ g v ∈ ℳ i n)
  (hd : ∀ i, LinearMap.IsHomogeneous (d i).toLinearMap (ℳ i) (ℳ i) 1)
  (a : ∀ i, X i ⟶ M i) (ha : ∀ i v, (a i).toLinearMap v ∈ ℳ i 0)
  (π : ∀ i, (M i).V →ₗ[R] (X i).V) (h : ∀ i, Module.End R (M i).V)
  (hh : ∀ i, LinearMap.IsHomogeneous (h i) (ℳ i) (ℳ i) (-1))
  (hπa : ∀ i v, π i ((a i).toLinearMap v) = v)
  (hπ : ∀ i p, 0 < p → ∀ v ∈ ℳ i p, π i v = 0)
  (hneg : ∀ i p, p < 0 → ℳ i p = ⊥)
  (hdh : ∀ i v, (d i).toLinearMap (h i v) + h i ((d i).toLinearMap v) =
    v - (a i).toLinearMap (π i v))
  [LinearOrder I] (i₀ : I)

omit [IsTopologicalGroup G] [LinearOrder I] in
/-- On a tensor product with a single factor `i₀`, the inverse of the identification with that
factor carries the differential of the factor to the slot differential. -/
theorem smoothPiTensorProductDifferential_subsingletonEquiv_symm
    (x : ((toSmoothDiscrete R G).obj (M i₀)).obj.V) :
    (smoothPiTensorProductDifferential.{u, v, max u w x, x} M d).hom.hom
        ((PiTensorProduct.subsingletonEquiv (R := R) (s := fun i ↦ (M i).V) i₀).symm x) =
      (PiTensorProduct.subsingletonEquiv (R := R) (s := fun i ↦ (M i).V) i₀).symm
        (((toSmoothDiscrete R G).map (d i₀)).hom.hom x) := by
  classical
  refine (PiTensorProduct.subsingletonEquiv (R := R) (s := fun i ↦ (M i).V) i₀).injective ?_
  exact (congrArg _ (smoothPiTensorProductDifferential_apply.{u, v, max u w x, x} M d _)).trans <|
    (PiTensorProduct.subsingletonEquiv_slotSum i₀ _ _).trans <|
      (congrArg _ (LinearEquiv.apply_symm_apply _ x)).trans
        (LinearEquiv.apply_symm_apply _ _).symm

/-- **A tensor product with a single factor.** Over an index type with a single element `i₀`, the
class of a homogeneous invariant cocycle `z` of the tensor product is, read through the
identification of `⨂ i, X i` with `X i₀`, the class of the corresponding cocycle of the factor
`M i₀`, computed through any contraction `c` of that factor whose augmentation is `a i₀`. -/
theorem coeffMap_piTensorProductSubsingletonEquiv_gradedCohomologyClass [LocallyCompactSpace G]
    (c : TopRep.ResolutionContraction ((toSmoothDiscrete R G).obj (X i₀)).obj
      (((toSmoothDiscrete R G).obj (M i₀)).obj.gradedCochainComplex (ℳ i₀) (hρ i₀)
        ((toSmoothDiscrete R G).map (d i₀)).hom (hd i₀)
        (ConcreteCategory.hom_ext _ _ fun v ↦ LinearMap.congr_fun (hdd i₀) v)))
    (hc : ∀ v, (c.ι.hom v).val = (a i₀).toLinearMap v) {n : ℕ}
    {z : ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct M)).obj.V}
    (hz : z ∈ PiTensorProduct.totalDegreePiece I ℳ n)
    (hinv : ∀ g, ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct M)).obj.ρ g z = z)
    (hdz : (smoothPiTensorProductDifferential M d).hom.hom z = 0) :
    (continuousCohomologyFunctor _ _ n).map
        ((toSmoothDiscrete R G).map
            (DiscreteRep.mkIso (DiscreteRep.piTensorProductSubsingletonEquiv X i₀)).hom).hom
        ((smoothPiTensorProductContraction.{u, v, max u w x, x} M d hM hdd X ℳ hρ hd a ha π h hh
          hπa hπ hneg hdh).gradedCohomologyClass z hz hinv hdz) =
      c.gradedCohomologyClass (PiTensorProduct.subsingletonEquiv i₀ z)
        (by
          have hz' := (PiTensorProduct.isHomogeneous_subsingletonEquiv (ℳ := ℳ) i₀).map_mem hz
          rw [add_zero] at hz'
          exact hz')
        (fun g ↦ (DiscreteRep.subsingletonEquiv_piTensorProduct_ρ M i₀ g z).symm.trans
          (congrArg _ (hinv g)))
        (by
          classical
          rw [toSmoothDiscrete_map_hom_hom_apply,
            ← PiTensorProduct.subsingletonEquiv_slotSum i₀ (fun i ↦ (d i).toLinearMap) z,
            ← smoothPiTensorProductDifferential_apply.{u, v, max u w x, x} M d z, hdz]
          exact map_zero (PiTensorProduct.subsingletonEquiv i₀)) := by
  -- The identification of the tensor product with its factor is a chain map of degree zero over
  -- the identification of the coefficients.
  have hFz {A : I → DiscreteRep.{u, v, max u v w x} R G} (z : ⨂[R] i, (A i).V) :
      ((toSmoothDiscrete R G).map (DiscreteRep.mkIso
        (DiscreteRep.piTensorProductSubsingletonEquiv A i₀)).hom).hom.hom z =
        PiTensorProduct.subsingletonEquiv i₀ z :=
    toSmoothDiscrete_map_mkIso_piTensorProductSubsingletonEquiv_hom_hom_apply.{u, v,
        max v w, x} A i₀ z
  let F := ((toSmoothDiscrete R G).map (DiscreteRep.mkIso
    (DiscreteRep.piTensorProductSubsingletonEquiv M i₀)).hom).hom
  have hF : LinearMap.IsHomogeneous F.hom.toLinearMap (PiTensorProduct.totalDegreePiece I ℳ)
      (ℳ i₀) 0 := by
    rw [show F.hom.toLinearMap = (PiTensorProduct.subsingletonEquiv i₀).toLinearMap from
      LinearMap.ext hFz]
    exact PiTensorProduct.isHomogeneous_subsingletonEquiv i₀
  classical
  refine ((smoothPiTensorProductContraction.{u, v, max u w x, x} M d hM hdd X ℳ hρ hd a ha π h hh
    hπa hπ hneg hdh).coeffMap_gradedCohomologyClass c _ F hF
    (ConcreteCategory.hom_ext _ _ fun z ↦ ?_) (fun y ↦ ?_) hz hinv hdz).trans ?_
  · rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    refine (hFz _).trans <| (congrArg _
      (smoothPiTensorProductDifferential_apply.{u, v, max u w x, x} M d z)).trans <|
        (PiTensorProduct.subsingletonEquiv_slotSum i₀ _ z).trans ?_
    exact (congrArg _ (hFz z)).symm
  · refine (hFz _).trans <| (congrArg _
      (smoothPiTensorProductContraction_ι_apply.{u, v, max u w x, x} ..)).trans <|
        (PiTensorProduct.subsingletonEquiv_map i₀ _ y).trans ?_
    exact (congrArg _ (hFz y)).symm.trans (hc _).symm
  · congr 1
    exact hFz z

/-- **A cocycle of the factor, as a cocycle of a tensor product with a single factor.** Over an
index type with a single element `i₀`, a homogeneous invariant cocycle `x` of the factor `M i₀`
is one of the tensor product, and its class there is the class of `x`, computed through any
contraction `c` of the factor whose augmentation is `a i₀`, read through the identification of
`X i₀` with `⨂ i, X i`. -/
theorem gradedCohomologyClass_subsingletonEquiv_symm [LocallyCompactSpace G]
    (c : TopRep.ResolutionContraction ((toSmoothDiscrete R G).obj (X i₀)).obj
      (((toSmoothDiscrete R G).obj (M i₀)).obj.gradedCochainComplex (ℳ i₀) (hρ i₀)
        ((toSmoothDiscrete R G).map (d i₀)).hom (hd i₀)
        (ConcreteCategory.hom_ext _ _ fun v ↦ LinearMap.congr_fun (hdd i₀) v)))
    (hc : ∀ v, (c.ι.hom v).val = (a i₀).toLinearMap v) {n : ℕ}
    {x : ((toSmoothDiscrete R G).obj (M i₀)).obj.V} (hx : x ∈ ℳ i₀ n)
    (hxinv : ∀ g, ((toSmoothDiscrete R G).obj (M i₀)).obj.ρ g x = x)
    (hdx : ((toSmoothDiscrete R G).map (d i₀)).hom.hom x = 0) :
    (smoothPiTensorProductContraction.{u, v, max u w x, x} M d hM hdd X ℳ hρ hd a ha π h hh
        hπa hπ hneg hdh).gradedCohomologyClass
        ((PiTensorProduct.subsingletonEquiv (R := R) (s := fun i ↦ (M i).V) i₀).symm x)
        (PiTensorProduct.subsingletonEquiv_symm_mem_totalDegreePiece i₀ hx)
        (fun g ↦ (DiscreteRep.piTensorProduct_ρ_subsingletonEquiv_symm M i₀ g x).trans
          (congrArg _ (hxinv g)))
        ((smoothPiTensorProductDifferential_subsingletonEquiv_symm.{u, v, w, x} M d
          i₀ x).trans ((congrArg _ hdx).trans (map_zero _))) =
      (continuousCohomologyFunctor _ _ n).map
          ((toSmoothDiscrete R G).map
              (DiscreteRep.mkIso (DiscreteRep.piTensorProductSubsingletonEquiv X i₀)).inv).hom
        (c.gradedCohomologyClass x hx hxinv hdx) := by
  -- The identification of the coefficients carries the class to the class of the factor.
  have h := (coeffMap_piTensorProductSubsingletonEquiv_gradedCohomologyClass.{u, v, w, x} M d hM
    hdd X ℳ hρ hd a ha π h hh hπa hπ hneg hdh i₀ c hc
    (PiTensorProduct.subsingletonEquiv_symm_mem_totalDegreePiece i₀ hx)
    (fun g ↦ (DiscreteRep.piTensorProduct_ρ_subsingletonEquiv_symm M i₀ g x).trans
      (congrArg _ (hxinv g)))
    ((smoothPiTensorProductDifferential_subsingletonEquiv_symm.{u, v, w, x} M d i₀ x).trans
      ((congrArg _ hdx).trans (map_zero _)))).trans
    (c.gradedCohomologyClass_degreeCast rfl (LinearEquiv.apply_symm_apply _ x) hx _ hxinv _ hdx _)
  rw [ContinuousCohomology.degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply] at h
  -- Its inverse carries it back, since the coefficient maps form a functor.
  rw [← h]
  exact ((toSmoothDiscrete R G ⋙ ObjectProperty.ι _ ⋙
    continuousCohomologyFunctor R G n).mapIso
      (DiscreteRep.mkIso
          (DiscreteRep.piTensorProductSubsingletonEquiv X i₀))).hom_inv_id_apply _ |>.symm

end Subsingleton

section Prepend

variable {k : ℕ}

section Pairing

variable (X : Fin (k + 1) → DiscreteRep.{u, v, max u v w} R G)

/-- **The prepending pairing.** A vector of the first representation `X 0` and a tensor over the
remaining representations `X j.succ` give a tensor over the whole family, by
`PiTensorProduct.finConsEquiv`. This is an equivariant coefficient pairing. -/
noncomputable def smoothPiTensorProductConsPairing :
    TopPairing ((toSmoothDiscrete R G).obj (X 0)).obj
      ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun j : Fin k ↦ X j.succ)).obj
      ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct X)).obj where
  bil := (TensorProduct.mk R _ _).compr₂
    (PiTensorProduct.finConsEquiv R fun i ↦ (X i).V).toLinearMap
  cont := by
    have := ((toSmoothDiscrete R G).obj (X 0)).property.discreteTopology
    have := ((toSmoothDiscrete R G).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ X j.succ)).property.discreteTopology
    exact continuous_of_discreteTopology
  equivariant g a b := by
    -- On the tensor products, `g` acts by the factorwise map.
    refine (congrArg (fun b ↦ PiTensorProduct.finConsEquiv R (fun i ↦ (X i).V)
      ((X 0).ρ g a ⊗ₜ b)) (DiscreteRep.piTensorProduct_ρ_apply _ g b)).trans <|
      Eq.trans ?_ (DiscreteRep.piTensorProduct_ρ_apply _ g _).symm
    exact (PiTensorProduct.map_finConsEquiv R (fun i ↦ (X i).ρ g) (a ⊗ₜ b)).symm

omit [IsTopologicalGroup G] in
/-- The prepending pairing is `PiTensorProduct.finConsEquiv`. -/
@[simp]
theorem smoothPiTensorProductConsPairing_bil_apply
    (a : ((toSmoothDiscrete R G).obj (X 0)).obj.V)
    (b : ((toSmoothDiscrete R G).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ X j.succ)).obj.V) :
    (smoothPiTensorProductConsPairing X).bil a b =
      PiTensorProduct.finConsEquiv R (fun i ↦ (X i).V) (a ⊗ₜ b) :=
  (rfl)

omit [IsTopologicalGroup G] in
/-- Degrees add under the prepending pairing. -/
theorem smoothPiTensorProductConsPairing_bil_mem_totalDegreePiece
    {ℳ : ∀ i, ℤ → Submodule R (X i).V} {p q : ℕ} {a : ((toSmoothDiscrete R G).obj (X 0)).obj.V}
    (ha : a ∈ ℳ 0 p)
    {b : ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun j : Fin k ↦ X j.succ)).obj.V}
    (hb : b ∈ PiTensorProduct.totalDegreePiece (Fin k) (fun j ↦ ℳ j.succ) q) :
    (smoothPiTensorProductConsPairing X).bil a b ∈
      PiTensorProduct.totalDegreePiece (Fin (k + 1)) ℳ ((p + q : ℕ) : ℤ) := by
  rw [smoothPiTensorProductConsPairing_bil_apply, Nat.cast_add]
  exact PiTensorProduct.finConsEquiv_mem_totalDegreePiece ha hb

end Pairing

omit [IsTopologicalGroup G] in
/-- Reindexed along `OrderIso.finSuccSumLex`, the prepending pairing is the lexicographic pairing
with the single-factor tensor product of the first factor. -/
private theorem reindex_smoothPiTensorProductConsPairing_bil
    (X : Fin (k + 1) → DiscreteRep.{u, v, max u v w} R G)
    (b : ((toSmoothDiscrete R G).obj (X 0)).obj.V)
    (b' : ((toSmoothDiscrete R G).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ X j.succ)).obj.V) :
    PiTensorProduct.reindex R (fun i ↦ (X i).V) (OrderIso.finSuccSumLex k).toEquiv
        ((smoothPiTensorProductConsPairing X).bil b b') =
      (smoothPiTensorProductLexPairing.{u, v, max u w, 0}
        fun s ↦ X ((OrderIso.finSuccSumLex k).symm (toLex s))).bil
        ((PiTensorProduct.subsingletonEquiv (R := R)
          (s := fun i : Unit ↦ (X ((OrderIso.finSuccSumLex k).symm (toLex (.inl i)))).V) ()).symm
          b)
        b' := by
  -- Fix the instances on the factors before passing the vectors, whose carriers are the tensor
  -- products only up to unfolding.
  have hr := PiTensorProduct.reindex_finConsEquiv (R := R) (M := fun i ↦ (X i).V)
  exact (congrArg _ (smoothPiTensorProductConsPairing_bil_apply X b b')).trans <|
    (hr b b').trans (LinearMap.congr_fun₂ (smoothPiTensorProductLexPairing_bil.{u, v, max u w, 0}
      fun s ↦ X ((OrderIso.finSuccSumLex k).symm (toLex s))) _ b').symm

section Differential

variable (M : Fin (k + 1) → DiscreteRep.{u, v, max u v w} R G) (d : ∀ i, M i ⟶ M i)

omit [IsTopologicalGroup G] in
/-- **The Leibniz rule for the prepending pairing.** The slot differential of the tensor of `a`
with `b` is the tensor of the differential of `a` with `b`, plus the tensor of `a` with the slot
differential of `b`. In characteristic two no signs appear. -/
theorem smoothPiTensorProductDifferential_consPairing
    (a : ((toSmoothDiscrete R G).obj (M 0)).obj.V)
    (b : ((toSmoothDiscrete R G).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ M j.succ)).obj.V) :
    (smoothPiTensorProductDifferential.{u, v, max u w, 0} M d).hom.hom
        ((smoothPiTensorProductConsPairing M).bil a b) =
      (smoothPiTensorProductConsPairing M).bil ((d 0).toLinearMap a) b +
        (smoothPiTensorProductConsPairing M).bil a
          ((smoothPiTensorProductDifferential.{u, v, max u w, 0} (fun j : Fin k ↦ M j.succ)
          (fun j : Fin k ↦ d j.succ)).hom.hom b) := by
  classical
  refine (smoothPiTensorProductDifferential_apply.{u, v, max u w, 0} M d _).trans <|
    (PiTensorProduct.slotSum_finConsEquiv (fun i ↦ (d i).toLinearMap) a b).trans ?_
  exact congrArg (PiTensorProduct.finConsEquiv R (fun i ↦ (M i).V) ((d 0).toLinearMap a ⊗ₜ b) + ·)
    (congrArg (fun b' ↦ PiTensorProduct.finConsEquiv R (fun i ↦ (M i).V) (a ⊗ₜ b'))
      (smoothPiTensorProductDifferential_apply.{u, v, max u w, 0} (fun j : Fin k ↦ M j.succ)
        (fun j : Fin k ↦ d j.succ) b).symm)

omit [IsTopologicalGroup G] in
/-- The prepending pairing pairs cocycles to cocycles. -/
theorem smoothPiTensorProductDifferential_consPairing_eq_zero
    {a : ((toSmoothDiscrete R G).obj (M 0)).obj.V}
    (ha : ((toSmoothDiscrete R G).map (d 0)).hom.hom a = 0)
    {b : ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun j : Fin k ↦ M j.succ)).obj.V}
    (hb : (smoothPiTensorProductDifferential.{u, v, max u w, 0} (fun j : Fin k ↦ M j.succ)
      (fun j : Fin k ↦ d j.succ)).hom.hom b = 0) :
    (smoothPiTensorProductDifferential.{u, v, max u w, 0} M d).hom.hom
      ((smoothPiTensorProductConsPairing M).bil a b) = 0 := by
  rw [smoothPiTensorProductDifferential_consPairing, hb, map_zero, add_zero]
  exact (congrArg (fun z ↦ (smoothPiTensorProductConsPairing M).bil z b) ha).trans
    (LinearMap.map_zero₂ _ b)

end Differential

section Contraction

variable (M : Fin (k + 1) → DiscreteRep.{u, v, max u v w} R G) (d : ∀ i, M i ⟶ M i)
  (hM : ∀ i (v : (M i).V), v + v = 0)
  (hdd : ∀ i, (d i).toLinearMap ∘ₗ (d i).toLinearMap = 0)
  (X : Fin (k + 1) → DiscreteRep.{u, v, max u v w} R G)
  (ℳ : ∀ i, ℤ → Submodule R (M i).V)
  (hρ : ∀ i n g v, v ∈ ℳ i n → (M i).ρ g v ∈ ℳ i n)
  (hd : ∀ i, LinearMap.IsHomogeneous (d i).toLinearMap (ℳ i) (ℳ i) 1)
  (a : ∀ i, X i ⟶ M i) (ha : ∀ i v, (a i).toLinearMap v ∈ ℳ i 0)
  (π : ∀ i, (M i).V →ₗ[R] (X i).V) (h : ∀ i, Module.End R (M i).V)
  (hh : ∀ i, LinearMap.IsHomogeneous (h i) (ℳ i) (ℳ i) (-1))
  (hπa : ∀ i v, π i ((a i).toLinearMap v) = v)
  (hπ : ∀ i p, 0 < p → ∀ v ∈ ℳ i p, π i v = 0)
  (hneg : ∀ i p, p < 0 → ℳ i p = ⊥)
  (hdh : ∀ i v, (d i).toLinearMap (h i v) + h i ((d i).toLinearMap v) =
    v - (a i).toLinearMap (π i v))

/-- **Splitting off the first factor of a class as a cup product.** Let `x` be a homogeneous
invariant cocycle of degree `p` of the first factor `M 0`, and `y` one of degree `q` of the tensor
product of the remaining factors. The class of their tensor, computed through the contraction of
the tensor product over `Fin (k + 1)`, is the cup product, for the prepending pairing of the
coefficients, of the class of `x`, computed through any contraction `c` of `M 0` whose augmentation
is `a 0`, with the class of `y`. -/
theorem gradedCohomologyClass_smoothPiTensorProductConsPairing [LocallyCompactSpace G]
    (c : TopRep.ResolutionContraction ((toSmoothDiscrete R G).obj (X 0)).obj
      (((toSmoothDiscrete R G).obj (M 0)).obj.gradedCochainComplex (ℳ 0) (hρ 0)
        ((toSmoothDiscrete R G).map (d 0)).hom (hd 0)
        (ConcreteCategory.hom_ext _ _ fun v ↦ LinearMap.congr_fun (hdd 0) v)))
    (hc : ∀ v, (c.ι.hom v).val = (a 0).toLinearMap v) {p q : ℕ}
    {x : ((toSmoothDiscrete R G).obj (M 0)).obj.V} (hx : x ∈ ℳ 0 p)
    (hxinv : ∀ g, ((toSmoothDiscrete R G).obj (M 0)).obj.ρ g x = x)
    (hdx : ((toSmoothDiscrete R G).map (d 0)).hom.hom x = 0)
    {y : ((toSmoothDiscrete R G).obj (DiscreteRep.piTensorProduct fun j : Fin k ↦ M j.succ)).obj.V}
    (hy : y ∈ PiTensorProduct.totalDegreePiece (Fin k) (fun j ↦ ℳ j.succ) q)
    (hyinv : ∀ g, ((toSmoothDiscrete R G).obj
      (DiscreteRep.piTensorProduct fun j : Fin k ↦ M j.succ)).obj.ρ g y = y)
    (hdy : (smoothPiTensorProductDifferential.{u, v, max u w, 0} (fun j : Fin k ↦ M j.succ)
          (fun j : Fin k ↦ d j.succ)).hom.hom y =
      0) :
    (smoothPiTensorProductContraction.{u, v, max u w, 0} M d hM hdd X ℳ hρ hd a ha π h hh hπa hπ
        hneg hdh).gradedCohomologyClass ((smoothPiTensorProductConsPairing M).bil x y)
        (smoothPiTensorProductConsPairing_bil_mem_totalDegreePiece M hx hy)
        (fun g ↦ by rw [← (smoothPiTensorProductConsPairing M).equivariant, hxinv, hyinv])
        (smoothPiTensorProductDifferential_consPairing_eq_zero M d hdx hdy) =
      (smoothPiTensorProductConsPairing X).cup p q (c.gradedCohomologyClass x hx hxinv hdx)
        ((smoothPiTensorProductContraction.{u, v, max u w, 0} (fun j : Fin k ↦ M j.succ)
          (fun j : Fin k ↦ d j.succ) (fun j ↦ hM j.succ) (fun j ↦ hdd j.succ) (fun j ↦ X j.succ)
          (fun j ↦ ℳ j.succ) (fun j ↦ hρ j.succ) (fun j ↦ hd j.succ) (fun j ↦ a j.succ)
          (fun j ↦ ha j.succ) (fun j ↦ π j.succ) (fun j ↦ h j.succ) (fun j ↦ hh j.succ)
          (fun j ↦ hπa j.succ) (fun j ↦ hπ j.succ) (fun j ↦ hneg j.succ)
          (fun j ↦ hdh j.succ)).gradedCohomologyClass y hy hyinv hdy) := by
  -- Reindexed as `{0} ⊕ₗ Fin k`, the class is that of a lexicographic tensor, which splits as a
  -- cup product over the two blocks; the first block is a tensor product with a single factor.
  let e := (OrderIso.finSuccSumLex k).toEquiv
  let ι : Unit ⊕ Fin k → Fin (k + 1) := fun s ↦ e.symm (toLex s)
  -- Reindexing the coefficients is an isomorphism, so it is injective on cohomology.
  apply (ConcreteCategory.bijective_of_isIso ((continuousCohomologyFunctor R G
    (p + q)).map ((toSmoothDiscrete R G).map (DiscreteRep.piTensorProductReindex X e :
      DiscreteRep.piTensorProduct X ⟶ DiscreteRep.piTensorProduct fun j ↦ X (e.symm j))).hom)).1
  refine (coeffMap_piTensorProductReindex_gradedCohomologyClass.{u, v, max u w, 0} M d hM hdd X ℳ
    hρ hd a ha π h hh hπa hπ hneg hdh e _ _ _).trans ?_
  refine Eq.trans ?_ (TopPairing.cup_coeffMap _
    (smoothPiTensorProductLexPairing.{u, v, max u w, 0} fun s ↦ X (ι s))
    ((toSmoothDiscrete R G).map (DiscreteRep.mkIso (DiscreteRep.piTensorProductSubsingletonEquiv
      (fun i ↦ X (ι (.inl i))) ())).inv).hom (𝟙 _) _ (fun b b' ↦ ?_) p q _ _).symm
  · rw [CategoryTheory.Functor.map_id]
    -- The first factor, as a tensor product with a single factor.
    refine Eq.trans ?_ (congrArg₂ (fun t t' ↦ (smoothPiTensorProductLexPairing.{u, v, max u w, 0}
      fun s ↦ X (ι s)).cup p q t t')
      (gradedCohomologyClass_subsingletonEquiv_symm.{u, v, w, 0}
        (fun i ↦ M (ι (.inl i))) (fun i ↦ d (ι (.inl i))) (fun i ↦ hM (ι (.inl i)))
        (fun i ↦ hdd (ι (.inl i))) (fun i ↦ X (ι (.inl i))) (fun i ↦ ℳ (ι (.inl i)))
        (fun i ↦ hρ (ι (.inl i))) (fun i ↦ hd (ι (.inl i))) (fun i ↦ a (ι (.inl i)))
        (fun i ↦ ha (ι (.inl i))) (fun i ↦ π (ι (.inl i))) (fun i ↦ h (ι (.inl i)))
        (fun i ↦ hh (ι (.inl i))) (fun i ↦ hπa (ι (.inl i))) (fun i ↦ hπ (ι (.inl i)))
        (fun i ↦ hneg (ι (.inl i))) (fun i ↦ hdh (ι (.inl i))) () c hc hx hxinv hdx) rfl)
    -- The class of the lexicographic tensor is the cup product of the classes of the two blocks.
    refine Eq.trans ?_ ((gradedCohomologyClass_smoothPiTensorProductLexPairing.{u, v, max u w, 0}
      (fun s ↦ M (ι s)) (fun s ↦ d (ι s)) (fun s ↦ hM (ι s)) (fun s ↦ hdd (ι s))
      (fun s ↦ X (ι s)) (fun s ↦ ℳ (ι s)) (fun s ↦ hρ (ι s)) (fun s ↦ hd (ι s)) (fun s ↦ a (ι s))
      (fun s ↦ ha (ι s)) (fun s ↦ π (ι s)) (fun s ↦ h (ι s)) (fun s ↦ hh (ι s))
      (fun s ↦ hπa (ι s)) (fun s ↦ hπ (ι s)) (fun s ↦ hneg (ι s)) (fun s ↦ hdh (ι s))
      (PiTensorProduct.subsingletonEquiv_symm_mem_totalDegreePiece
        (ℳ := fun i ↦ ℳ (ι (.inl i))) () hx)
      (fun g ↦ (DiscreteRep.piTensorProduct_ρ_subsingletonEquiv_symm
        (fun i ↦ M (ι (.inl i))) () g x).trans (congrArg _ (hxinv g)))
      ((smoothPiTensorProductDifferential_subsingletonEquiv_symm.{u, v, w, 0}
        (fun i ↦ M (ι (.inl i))) (fun i ↦ d (ι (.inl i))) () x).trans
          ((congrArg _ hdx).trans (map_zero _))) hy hyinv hdy).trans ?_)
    · congr 1
      exact reindex_smoothPiTensorProductConsPairing_bil M x y
    · -- The remaining factors are indexed by `j.succ` by definition of `e`.
      rfl
  · -- On the coefficients, the reindexed prepending pairing is the lexicographic pairing.
    refine (toSmoothDiscrete_map_piTensorProductReindex_hom_hom_apply X e _).trans <|
      (reindex_smoothPiTensorProductConsPairing_bil X b b').trans ?_
    rw [ConcreteCategory.id_apply,
      toSmoothDiscrete_map_mkIso_piTensorProductSubsingletonEquiv_inv_hom_apply.{u, v, max v w, 0}]
    -- The two families agree by definition of `e`.
    rfl

end Contraction

end Prepend

end TauCeti
