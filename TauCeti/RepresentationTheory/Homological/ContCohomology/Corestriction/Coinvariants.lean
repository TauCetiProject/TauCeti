/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.Restriction
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Conjugation.Representation
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.TraceExact

/-!
# Corestriction on the coinvariants of a normal subgroup

Let `U` be an open normal subgroup of a profinite group `G` and `M` a discrete `G`-module.
Corestriction `Hⁿ(U, M) → Hⁿ(G, M)` is invariant under the conjugation action of `G` on `Hⁿ(U, M)`,
so it induces a map on the coinvariants

```text
Hⁿ(U, M)_G → Hⁿ(G, M),
```

`TauCeti.ContinuousCohomology.corestrictionCoinvariants`. As `U` acts trivially, these are also the
coinvariants of `G ⧸ U`
(`TauCeti.ContinuousCohomology.coinvariantsKer_quotientConjNormalRepresentation`).

This map is an isomorphism as soon as two discrete `G`-modules made from `M` have no cohomology in
degree `n + 1`. It is surjective if the kernel of the trace `Coind_U^G M → M` has none. It is
injective if the kernel of the cover `∏_{G ⧸ U} Coind_U^G M → ker (trace)` by the differences
`conj σ - 1` has none: a class with trivial corestriction then comes from a family of classes `w_σ`
of `Hⁿ(U, M)`, and equals the sum of the differences `(σ⁻¹)_* w_σ - w_σ`.

## Main definitions

* `TauCeti.ContinuousCohomology.corestrictionCoinvariants`: the map `Hⁿ(U, M)_G → Hⁿ(G, M)`
  induced by corestriction.
* `TauCeti.ContinuousCohomology.corestrictionCoinvariantsEquiv` and
  `TauCeti.ContinuousCohomology.quotientCorestrictionCoinvariantsEquiv`: the isomorphism with
  `Hⁿ(G, M)` when this map is bijective, for the coinvariants of any quotient of `G` through which
  the conjugation action factors, and for those of `G ⧸ U`.

## Main results

* `TauCeti.ContinuousCohomology.shapiroMap_coeffMap_traceKerCover`: the cover of the kernel of the
  trace, on cohomology.
* `TauCeti.ContinuousCohomology.corestrictionCoinvariants_surjective_of_subsingleton` and
  `TauCeti.ContinuousCohomology.corestrictionCoinvariants_injective_of_subsingleton`: the two
  vanishing criteria.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., proof of (3.3.11).
-/

public section

namespace TauCeti.ContinuousCohomology

open CategoryTheory TauCeti.ContCohomology

open _root_.Representation (Coinvariants)

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (U : Subgroup G) [U.Normal] [U.FiniteIndex] (M : Type u) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]

section Cover

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

/-- Evaluation at `x`, as a morphism `∏_{G ⧸ U} Coind_U^G M ⟶ Coind_U^G M` of coefficients. -/
private noncomputable abbrev coindEvalHom (x : G ⧸ U) :
    ofDiscreteModule ℤ G (G ⧸ U → DiscreteCoind G U M) ⟶
      ofDiscreteModule ℤ G (DiscreteCoind G U M) :=
  ofDiscreteModuleMap (Pi.evalAddMonoidHom (fun _ => DiscreteCoind G U M) x).toIntLinearMap
    fun _ _ => rfl

/-- Conjugation by `x.out⁻¹`, as an endomorphism of the coefficients `Coind_U^G M`. -/
private noncomputable abbrev coindConjHom (x : G ⧸ U) :
    ofDiscreteModule ℤ G (DiscreteCoind G U M) ⟶ ofDiscreteModule ℤ G (DiscreteCoind G U M) :=
  ofDiscreteModuleMap (DiscreteCoind.conj U U M x.out⁻¹
      (show U.map (MulAut.conj x.out⁻¹).toMonoidHom = U from
        Subgroup.Normal.map_conj_eq U _).ge).toAddMonoidHom.toIntLinearMap
    fun h F => _root_.map_smul (DiscreteCoind.conj U U M x.out⁻¹
      (show U.map (MulAut.conj x.out⁻¹).toMonoidHom = U from
        Subgroup.Normal.map_conj_eq U _).ge) h F

omit [CompactSpace G] in
/-- On coefficients, the cover followed by the inclusion of the kernel of the trace is the sum of
the components followed by `conj σ - 1`. -/
private theorem traceKerCover_comp_incl_eq_sum (hU : IsOpen (U : Set G)) :
    ofDiscreteModuleMap (DiscreteCoind.traceKerCoverShortExact U M hU).proj.toIntLinearMap
        (DiscreteCoind.traceKerCoverShortExact U M hU).proj_equivariant ≫
      ofDiscreteModuleMap (DiscreteCoind.traceShortExact G U M hU).incl.toIntLinearMap
        (DiscreteCoind.traceShortExact G U M hU).incl_equivariant =
      ∑ x : G ⧸ U, (coindEvalHom U M x ≫ coindConjHom U M x - coindEvalHom U M x) := by
  refine TopRep.hom_ext (DFunLike.ext _ _ fun (φ : G ⧸ U → DiscreteCoind G U M) => ?_)
  -- Evaluation at `φ` is additive in the morphism.
  let E : (ofDiscreteModule ℤ G (G ⧸ U → DiscreteCoind G U M) ⟶
      ofDiscreteModule ℤ G (DiscreteCoind G U M)) →+ DiscreteCoind G U M :=
    AddMonoidHom.mk' (fun f => f.hom φ) fun _ _ => rfl
  have h₁ : (ofDiscreteModuleMap
        (DiscreteCoind.traceKerCoverShortExact U M hU).proj.toIntLinearMap
        (DiscreteCoind.traceKerCoverShortExact U M hU).proj_equivariant ≫
      ofDiscreteModuleMap (DiscreteCoind.traceShortExact G U M hU).incl.toIntLinearMap
        (DiscreteCoind.traceShortExact G U M hU).incl_equivariant).hom φ =
        DiscreteCoind.traceKerCover U M φ := by
    rw [← DiscreteCoind.traceKerCoverShortExact_proj_apply U M hU φ]
    -- `ofDiscreteModuleMap` evaluates as its underlying map (`ofDiscreteModuleMap_hom_apply`,
    -- which holds by `rfl`), here the inclusion of the kernel of the trace.
    exact (TopRep.comp_apply (ofDiscreteModuleMap _ _) (ofDiscreteModuleMap _ _) φ).trans (by
      simp only [DiscreteCoind.traceShortExact_incl]
      rfl)
  have h₂ (x : G ⧸ U) : E (coindEvalHom U M x ≫ coindConjHom U M x - coindEvalHom U M x) =
      DiscreteCoind.conj U U M x.out⁻¹ (show U.map (MulAut.conj x.out⁻¹).toMonoidHom = U from
        Subgroup.Normal.map_conj_eq U _).ge (φ x) - φ x :=
    -- As above, the two morphisms evaluate as evaluation at `x` and conjugation, by `rfl`.
    (map_sub E _ _).trans
      (congrArg₂ (· - ·) (TopRep.comp_apply (coindEvalHom U M x) (coindConjHom U M x) φ) rfl)
  exact h₁.trans ((DiscreteCoind.traceKerCover_apply U M φ).trans
    ((Finset.sum_congr rfl fun x _ => (h₂ x).symm).trans (map_sum E _ Finset.univ).symm))

/-- **The cover on cohomology**: the coefficient map of the cover of the kernel of the trace,
followed by Shapiro's map, is the sum over `σ ∈ G ⧸ U` of `(σ.out⁻¹)_* - 1` on the Shapiro images
of the components. -/
theorem shapiroMap_coeffMap_traceKerCover (hU : IsOpen (U : Set G)) (n : ℕ)
    (a : continuousCohomology n (ofDiscreteModule ℤ G (G ⧸ U → DiscreteCoind G U M))) :
    shapiroMap U M n
        ((continuousCohomologyFunctor _ _ n).map
          (ofDiscreteModuleMap (DiscreteCoind.traceShortExact G U M hU).incl.toIntLinearMap
          (DiscreteCoind.traceShortExact G U M hU).incl_equivariant)
        ((continuousCohomologyFunctor _ _ n).map (ofDiscreteModuleMap
          (DiscreteCoind.traceKerCoverShortExact U M hU).proj.toIntLinearMap
          (DiscreteCoind.traceKerCoverShortExact U M hU).proj_equivariant) a)) =
      ∑ x : G ⧸ U,
        (conjNormalMap U M x.out⁻¹ n (shapiroMap U M n ((continuousCohomologyFunctor _ _ n).map
          (ofDiscreteModuleMap (Pi.evalAddMonoidHom (fun _ => DiscreteCoind G U M) x).toIntLinearMap
            fun _ _ => rfl) a)) -
        shapiroMap U M n ((continuousCohomologyFunctor _ _ n).map
          (ofDiscreteModuleMap (Pi.evalAddMonoidHom (fun _ => DiscreteCoind G U M) x).toIntLinearMap
            fun _ _ => rfl) a)) := by
  have hcoeff := congrArg (continuousCohomologyFunctor ℤ G n).map
    (traceKerCover_comp_incl_eq_sum U M hU)
  simp only [Functor.map_comp, Functor.map_sum, Functor.map_sub] at hcoeff
  -- Evaluation at `a` is additive in the morphism.
  let E : (continuousCohomology n (ofDiscreteModule ℤ G (G ⧸ U → DiscreteCoind G U M)) ⟶
      continuousCohomology n (ofDiscreteModule ℤ G (DiscreteCoind G U M))) →+
      continuousCohomology n (ofDiscreteModule ℤ G (DiscreteCoind G U M)) :=
    AddMonoidHom.mk' (fun f => f a) fun _ _ => rfl
  have hE := congrArg (fun z ↦ shapiroMap U M n (E z)) hcoeff
  simp only [map_sum, map_sub] at hE
  -- The two sides are those of `hE`, as composites evaluate at `a` by `rfl`
  -- (`ConcreteCategory.comp_apply`), up to the commutation of Shapiro's map with conjugation.
  refine hE.trans (Finset.sum_congr rfl fun x _ => congrArg (· - _) ?_)
  exact (ConcreteCategory.congr_hom (shapiroMap_comp_conjNormalMap U M x.out⁻¹ n)
    ((continuousCohomologyFunctor _ _ n).map (coindEvalHom U M x) a)).symm

end Cover

variable [TotallyDisconnectedSpace G] (hU : IsOpen (U : Set G)) (n : ℕ)

/-- **Corestriction on the coinvariants**: the map `Hⁿ(U, M)_G → Hⁿ(G, M)` induced by corestriction
from an open normal subgroup `U`, the coinvariants being those of the conjugation action. -/
noncomputable def corestrictionCoinvariants :
    (conjNormalRepresentation U M n).Coinvariants →+
      continuousCohomology n (ofDiscreteModule ℤ G M) :=
  (Coinvariants.lift _ (corestriction U M hU n).hom.toLinearMap fun g ↦ LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, conjNormalRepresentation_apply]
    exact ConcreteCategory.congr_hom (conjNormalMap_comp_corestriction U M hU g n) x).toAddMonoidHom

/-- The induced map sends the class of `x` to its corestriction. -/
@[simp]
theorem corestrictionCoinvariants_mk (x : continuousCohomology n (ofDiscreteModule ℤ U M)) :
    corestrictionCoinvariants U M hU n (Coinvariants.mk _ x) = corestriction U M hU n x :=
  (rfl)

/-- The map induced on the coinvariants is surjective exactly when corestriction is. -/
theorem corestrictionCoinvariants_surjective_iff :
    Function.Surjective (corestrictionCoinvariants U M hU n) ↔
      Function.Surjective (corestriction U M hU n) :=
  (Coinvariants.mk_surjective _).of_comp_iff (corestrictionCoinvariants U M hU n) |>.symm

/-- The map induced on the coinvariants is injective exactly when every class with trivial
corestriction is a sum of differences `(g)_* w - w`. -/
theorem corestrictionCoinvariants_injective_iff :
    Function.Injective (corestrictionCoinvariants U M hU n) ↔
      ∀ y, corestriction U M hU n y = 0 →
        y ∈ Coinvariants.ker (conjNormalRepresentation U M n) := by
  rw [injective_iff_map_eq_zero, (Coinvariants.mk_surjective _).forall]
  simp only [corestrictionCoinvariants_mk, Coinvariants.mk_eq_zero]

variable {M} in
/-- **Naturality in the coefficients**: the map induced on the coinvariants commutes with the
coefficient maps of a `G`-equivariant map `f : M → N`. -/
theorem corestrictionCoinvariants_map {N : Type u} [AddCommGroup N] [TopologicalSpace N]
    [DiscreteTopology N] [DistribMulAction G N] [ContinuousSMul G N] (f : M →+[G] N)
    (x : (conjNormalRepresentation U M n).Coinvariants) :
    corestrictionCoinvariants U N hU n
        (Coinvariants.map _ _ (conjNormalIntertwiningMap U f n) x) =
      (continuousCohomologyFunctor _ _ n).map
        (ofDiscreteModuleMap f.toAddMonoidHom.toIntLinearMap fun g m ↦ _root_.map_smul f g m)
        (corestrictionCoinvariants U M hU n x) := by
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective _ x
  rw [Coinvariants.map_mk, corestrictionCoinvariants_mk, corestrictionCoinvariants_mk,
    conjNormalIntertwiningMap_apply]
  exact (ConcreteCategory.congr_hom (corestriction_naturality U M hU f n) x).symm

/-- **Surjectivity on the coinvariants**: the map `Hⁿ(U, M)_G → Hⁿ(G, M)` is surjective if the
kernel of the trace `Coind_U^G M → M` has no cohomology in degree `n + 1`. -/
theorem corestrictionCoinvariants_surjective_of_subsingleton
    [Subsingleton
      (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (DiscreteCoind.traceKer G U M)))] :
    Function.Surjective (corestrictionCoinvariants U M hU n) :=
  (corestrictionCoinvariants_surjective_iff U M hU n).2
    (corestriction_surjective_of_subsingleton U M hU n)

/-- **Injectivity on the coinvariants**: the map `Hⁿ(U, M)_G → Hⁿ(G, M)` is injective if the kernel
of the cover `∏_{G ⧸ U} Coind_U^G M → ker (trace)` has no cohomology in degree `n + 1`. -/
theorem corestrictionCoinvariants_injective_of_subsingleton
    [Subsingleton
      (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (DiscreteCoind.traceKerCoverKer U M)))] :
    Function.Injective (corestrictionCoinvariants U M hU n) := by
  refine (corestrictionCoinvariants_injective_iff U M hU n).2 fun y hy ↦ ?_
  -- `y` comes from a class `b` of the kernel of the trace, and `b` from a class `a` of the cover
  obtain ⟨b, rfl⟩ := (corestriction_eq_zero_iff U M hU n).1 hy
  obtain ⟨a, rfl⟩ := ((DiscreteCoind.traceKerCoverShortExact U M hU).longExact_exact₃ n b).1
    (Subsingleton.elim _ _)
  rw [shapiroMap_coeffMap_traceKerCover]
  exact Submodule.sum_mem _ fun x _ ↦
    conjNormalMap_sub_mem_coinvariantsKer U M n _ _

section Equiv

variable {U M hU n} {Q : Type*} [Group Q]
  {σ : Representation ℤ Q (continuousCohomology n (ofDiscreteModule ℤ U M))} (ψ : G →* Q)

/-- **Corestriction as an isomorphism on coinvariants**, when the map `Hⁿ(U, M)_G → Hⁿ(G, M)` is
bijective: the isomorphism `Hⁿ(U, M)_Q ≃ Hⁿ(G, M)` for a representation `σ` of a quotient
`ψ : G → Q` through which the conjugation action of `G` factors. -/
noncomputable def corestrictionCoinvariantsEquiv (hψ : Function.Surjective ψ)
    (hσ : conjNormalRepresentation U M n = σ.comp ψ)
    (h : Function.Bijective (corestrictionCoinvariants U M hU n)) :
    σ.Coinvariants ≃+ continuousCohomology n (ofDiscreteModule ℤ G M) :=
  (AddEquiv.ofBijective (Coinvariants.compMap σ ψ hσ) (Coinvariants.compMap_bijective σ ψ hσ
    fun q ↦ (hψ q).imp fun g hg ↦ by rw [hσ, MonoidHom.comp_apply, hg])).symm.trans
      (AddEquiv.ofBijective _ h)

/-- The isomorphism sends the class of `x` to its corestriction. -/
@[simp]
theorem corestrictionCoinvariantsEquiv_mk (hψ : Function.Surjective ψ)
    (hσ : conjNormalRepresentation U M n = σ.comp ψ)
    (h : Function.Bijective (corestrictionCoinvariants U M hU n))
    (x : continuousCohomology n (ofDiscreteModule ℤ U M)) :
    corestrictionCoinvariantsEquiv ψ hψ hσ h (Coinvariants.mk σ x) = corestriction U M hU n x := by
  rw [corestrictionCoinvariantsEquiv, AddEquiv.trans_apply, AddEquiv.ofBijective_apply,
    ← corestrictionCoinvariants_mk]
  exact congrArg _ ((AddEquiv.symm_apply_eq _).2 (Coinvariants.compMap_mk σ ψ hσ x).symm)

/-- The inverse isomorphism sends the corestriction of `x` to the class of `x`. -/
@[simp]
theorem corestrictionCoinvariantsEquiv_symm_corestriction (hψ : Function.Surjective ψ)
    (hσ : conjNormalRepresentation U M n = σ.comp ψ)
    (h : Function.Bijective (corestrictionCoinvariants U M hU n))
    (x : continuousCohomology n (ofDiscreteModule ℤ U M)) :
    (corestrictionCoinvariantsEquiv ψ hψ hσ h).symm (corestriction U M hU n x) =
      Coinvariants.mk σ x := by
  rw [AddEquiv.symm_apply_eq, corestrictionCoinvariantsEquiv_mk]

variable [LocallyCompactSpace U]

/-- **Corestriction as an isomorphism on the coinvariants of `G ⧸ U`**, when the map
`Hⁿ(U, M)_G → Hⁿ(G, M)` is bijective. -/
noncomputable def quotientCorestrictionCoinvariantsEquiv
    (h : Function.Bijective (corestrictionCoinvariants U M hU n)) :
    (quotientConjNormalRepresentation U M n).Coinvariants ≃+
      continuousCohomology n (ofDiscreteModule ℤ G M) :=
  corestrictionCoinvariantsEquiv (QuotientGroup.mk' U) (QuotientGroup.mk'_surjective U)
    (quotientConjNormalRepresentation_comp_mk' U M n).symm h

/-- The isomorphism sends the class of `x` to its corestriction. -/
@[simp]
theorem quotientCorestrictionCoinvariantsEquiv_mk
    (h : Function.Bijective (corestrictionCoinvariants U M hU n))
    (x : continuousCohomology n (ofDiscreteModule ℤ U M)) :
    quotientCorestrictionCoinvariantsEquiv h (Coinvariants.mk _ x) = corestriction U M hU n x :=
  corestrictionCoinvariantsEquiv_mk ..

/-- The inverse isomorphism sends the corestriction of `x` to the class of `x`. -/
@[simp]
theorem quotientCorestrictionCoinvariantsEquiv_symm_corestriction
    (h : Function.Bijective (corestrictionCoinvariants U M hU n))
    (x : continuousCohomology n (ofDiscreteModule ℤ U M)) :
    (quotientCorestrictionCoinvariantsEquiv h).symm (corestriction U M hU n x) =
      Coinvariants.mk _ x :=
  corestrictionCoinvariantsEquiv_symm_corestriction ..

end Equiv

end TauCeti.ContinuousCohomology
