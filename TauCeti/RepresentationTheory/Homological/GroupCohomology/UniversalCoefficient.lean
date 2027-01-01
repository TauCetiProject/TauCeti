/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Injective.Divisible
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.UniversalCoefficient.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Kronecker
public import TauCeti.RepresentationTheory.Homological.GroupHomology.InhomogeneousChains

/-!
# The universal coefficient sequence for group cohomology

Let `G` be a group, `k` a commutative ring and `N` a `k`-module with trivial action of `G`.
Suppose that every `k`-module has projective dimension at most one, for example that `k` is a
principal ideal domain (`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`). Then

`0 ⟶ Ext¹(Hₙ(G, k), N) ⟶ Hⁿ⁺¹(G, N) ⟶ Hom(Hₙ₊₁(G, k), N) ⟶ 0`

is exact and splits. The second map evaluates cocycles on cycles. The splitting depends on a
choice. More generally, if `A` is a representation of `G` that is projective over `k`, then

`0 ⟶ Ext¹(Hₙ(G, A), N) ⟶ Hⁿ⁺¹(G, Homₖ(A, N)) ⟶ Hom(Hₙ₊₁(G, A), N) ⟶ 0`

is exact and splits, and the first sequence is the case `A = k`, read through `N ≅ Homₖ(k, N)`.

The inhomogeneous chains `C(G; A)` are projective `k`-modules, and the inhomogeneous cochains with
values in `Homₖ(A, N)` are their linear dual `Hom(C(G; A), N)`
(`Rep.inhomogeneousCochainsDualIso`). The sequence is the algebraic universal coefficient
sequence of `TauCeti.Algebra.Homology.UniversalCoefficient.Basic` for this complex. Two statements
hold over every commutative ring `k`: the evaluation is bijective in degree `0`, and it is
bijective in all degrees when `N` is injective.

## Main declarations

For a representation `A` whose inhomogeneous chains have projective cycles and split inclusions
`Zₙ ⟶ Cₙ` in the degrees that occur; each declaration has only the conditions that it needs.
Instance search finds these conditions when `A` is projective over `k` and every `k`-module has
projective dimension at most one:

* `Rep.extToGroupCohomology`: the map `Ext¹(Hₙ(G, A), N) →ₗ[k] Hⁿ⁺¹(G, Homₖ(A, N))`, characterized
  by `Rep.extToGroupCohomology_extClass_comp_mk₀`.
* `Rep.extToGroupCohomology_injective`,
  `Rep.exact_extToGroupCohomology_groupCohomologyKronecker` and
  `Rep.groupCohomologyKronecker_surjective`: the exact sequence.
* `Rep.groupCohomologyUniversalCoefficientEquiv`: the resulting decomposition
  `Hⁿ⁺¹(G, Homₖ(A, N)) ≃ₗ[k] Ext¹(Hₙ(G, A), N) × (Hₙ₊₁(G, A) ⟶ N)`.

For trivial coefficients, with the same conditions for `A = k`:

* `groupCohomology.trivialCochainsDualIso`: the inhomogeneous cochains with values in `N` are the
  linear dual of the inhomogeneous chains. It is `Rep.inhomogeneousCochainsDualIso` for `A = k`.
* `groupCohomology.cohomologyEvaluation`: the evaluation `Hⁿ(G, N) →ₗ[k] (Hₙ(G, k) ⟶ N)`,
  computed on representatives by `groupCohomology.cohomologyEvaluation_π_π`. It is defined for every
  `k`, and `groupCohomology.cohomologyEvaluation_apply` compares it with
  `Rep.groupCohomologyKronecker`.
* `groupCohomology.extToCohomology`: the map `Ext¹(Hₙ(G, k), N) →ₗ[k] Hⁿ⁺¹(G, N)`, characterized
  by `groupCohomology.extToCohomology_extClass_comp_mk₀`. The comparison with
  `Rep.extToGroupCohomology` is `groupCohomology.map_unitIsoSelf_inv_extToCohomology`.
* `groupCohomology.universalCoefficient_cohomology`: the sequence is exact and splits.
* `groupCohomology.universalCoefficientEquiv`: the resulting decomposition
  `Hⁿ⁺¹(G, N) ≃ₗ[k] Ext¹(Hₙ(G, k), N) × (Hₙ₊₁(G, k) ⟶ N)`.
* `groupCohomology.cohomologyEvaluation_bijective_zero` and
  `groupCohomology.cohomologyEvaluation_bijective_of_injective`: the two bijective cases, from
  the statements for every representation `A` in
  `TauCeti.RepresentationTheory.Homological.GroupCohomology.Kronecker`.

## References

* C. Löh, *Group Cohomology*, lecture notes (2019), Corollary 3.2.20, Corollary 3.2.21 and
  Outlook 3.2.26.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press (1994), Theorem 3.6.5.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Abelian

universe u

variable {k G : Type u} [CommRing k] [Group G]

namespace Rep

variable (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N] (n : ℕ)

section KroneckerSection

variable [IsSplitMono ((groupHomology.inhomogeneousChains A).iCycles n)]

/-- A `k`-linear right inverse of the pairing `Rep.groupCohomologyKronecker`. It depends on a chosen
retraction of the chains onto the cycles. -/
def groupCohomologyKroneckerSection :
    (groupHomology A n ⟶ ModuleCat.of k N) →ₗ[k]
      groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n :=
  (A.groupCohomologyDualEquiv N n).symm.toLinearMap.comp
    (TauCeti.ChainComplex.kroneckerSection k (groupHomology.inhomogeneousChains A)
      (ModuleCat.of k N) n)

variable {N}

/-- Under the duality of cochains and chains, `Rep.groupCohomologyKroneckerSection` is the section
`TauCeti.ChainComplex.kroneckerSection` of the inhomogeneous chains. -/
theorem homologyMap_groupCohomologyKroneckerSection
    (g : groupHomology A n ⟶ ModuleCat.of k N) :
    homologyMap (A.inhomogeneousCochainsDualIso N).hom n
        (A.groupCohomologyKroneckerSection N n g) =
      TauCeti.ChainComplex.kroneckerSection k (groupHomology.inhomogeneousChains A)
        (ModuleCat.of k N) n g := by
  rw [← groupCohomologyDualEquiv_apply]
  exact (A.groupCohomologyDualEquiv N n).apply_symm_apply _

/-- `Rep.groupCohomologyKroneckerSection` is a right inverse of the pairing. -/
@[simp]
theorem groupCohomologyKronecker_groupCohomologyKroneckerSection
    (g : groupHomology A n ⟶ ModuleCat.of k N) :
    A.groupCohomologyKronecker N n (A.groupCohomologyKroneckerSection N n g) = g := by
  rw [groupCohomologyKronecker_eq_kronecker, homologyMap_groupCohomologyKroneckerSection]
  exact TauCeti.ChainComplex.kronecker_kroneckerSection n g

/-- Every morphism `Hₙ(G, A) ⟶ N` is the pairing with a class in `Hⁿ(G, Homₖ(A, N))`. -/
theorem groupCohomologyKronecker_surjective :
    Function.Surjective (A.groupCohomologyKronecker N n) :=
  fun g ↦ ⟨A.groupCohomologyKroneckerSection N n g,
    A.groupCohomologyKronecker_groupCohomologyKroneckerSection n g⟩

end KroneckerSection

section Ext

variable [Projective ((groupHomology.inhomogeneousChains A).cycles n)]
  [IsSplitMono ((groupHomology.inhomogeneousChains A).iCycles n)]

/-- **The `Ext` term of the universal coefficient sequence**: the class of a morphism `β` from the
boundaries of the inhomogeneous chains of `A` in degree `n` goes to the class of the cocycle given
by the boundary map followed by `β`; see `Rep.extToGroupCohomology_extClass_comp_mk₀`. -/
def extToGroupCohomology :
    Ext.{u} (groupHomology A n) (ModuleCat.of k N) 1 →ₗ[k]
      groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) (n + 1) :=
  (A.groupCohomologyDualEquiv N (n + 1)).symm.toLinearMap.comp
    (TauCeti.ChainComplex.extToHomology k (groupHomology.inhomogeneousChains A)
      (ModuleCat.of k N) (n + 1) n)

variable {N}

/-- Under the duality of cochains and chains, `Rep.extToGroupCohomology` is the map
`TauCeti.ChainComplex.extToHomology` of the inhomogeneous chains. -/
theorem homologyMap_extToGroupCohomology
    (e : Ext.{u} (groupHomology A n) (ModuleCat.of k N) 1) :
    homologyMap (A.inhomogeneousCochainsDualIso N).hom (n + 1) (A.extToGroupCohomology N n e) =
      TauCeti.ChainComplex.extToHomology k (groupHomology.inhomogeneousChains A)
        (ModuleCat.of k N) (n + 1) n e := by
  rw [← groupCohomologyDualEquiv_apply]
  exact (A.groupCohomologyDualEquiv N (n + 1)).apply_symm_apply _

/-- **The characterization of `Rep.extToGroupCohomology`**: if the cocycle `κ` has the value
`a ↦ β (∂(a [g]))` at each tuple `g`, then the class of `β` in `Ext¹(Hₙ(G, A), N)` goes to the class
of `κ`. -/
theorem extToGroupCohomology_extClass_comp_mk₀
    (β : kernel (groupHomology.π A n) ⟶ ModuleCat.of k N)
    (κ : groupCohomology.cocycles ((Rep.ihom A).obj (Rep.trivial k G N)) (n + 1))
    (hκ : ∀ (g : Fin (n + 1) → G) (a : A),
      DFunLike.coe (F := A →ₗ[k] N) (groupCohomology.iCocycles _ (n + 1) κ g) a =
        β ((groupHomology.inhomogeneousChains A).toBoundaries (n + 1) n (Finsupp.single g a))) :
    A.extToGroupCohomology N n
        ((TauCeti.kernelSequence_shortExact (groupHomology.π A n)).extClass.comp
          (Ext.mk₀ β) (add_zero 1)) = groupCohomology.π _ (n + 1) κ := by
  let X := groupHomology.inhomogeneousChains A
  let D := (A.inhomogeneousCochainsDualIso N).hom
  -- An `(n + 1)`-cochain of `X.linearYonedaObj k N` is by definition a morphism `X.X (n + 1) ⟶ N`,
  -- and `X.X (n + 1)` is `(Fin (n + 1) → G) →₀ A`. So two of them agree when they agree on the
  -- chains `a [g]`.
  have hφ : (X.linearYonedaObj k (ModuleCat.of k N)).iCycles (n + 1) (cyclesMap D (n + 1) κ) =
      X.toBoundaries (n + 1) n ≫ β := by
    refine (ConcreteCategory.congr_hom (cyclesMap_i D (n + 1)) κ).trans
      (ModuleCat.hom_ext (Finsupp.lhom_ext fun g (a : A) ↦ ?_))
    exact (A.inhomogeneousCochainsDualIso_hom_f_single N (n + 1) _ g a).trans (hκ g a)
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [groupCohomologyDualEquiv_apply]
  exact (TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀ (n + 1) n β _ hφ).trans
    (ConcreteCategory.congr_hom (homologyπ_naturality D (n + 1)) κ).symm

/-- The map `Ext¹(Hₙ(G, A), N) ⟶ Hⁿ⁺¹(G, Homₖ(A, N))` is injective. -/
theorem extToGroupCohomology_injective :
    Function.Injective (A.extToGroupCohomology N n) :=
  (A.groupCohomologyDualEquiv N (n + 1)).symm.injective.comp
    (TauCeti.ChainComplex.extToHomology_injective rfl)

/-- A class in `Hⁿ⁺¹(G, Homₖ(A, N))` pairs to zero with `Hₙ₊₁(G, A)` exactly when it comes from
`Ext¹(Hₙ(G, A), N)`. -/
theorem exact_extToGroupCohomology_groupCohomologyKronecker :
    Function.Exact (A.extToGroupCohomology N n) (A.groupCohomologyKronecker N (n + 1)) := by
  intro x
  rw [groupCohomologyKronecker_eq_kronecker, ← groupCohomologyDualEquiv_apply]
  refine (TauCeti.ChainComplex.exact_extToHomology_kronecker.{u} rfl _).trans ?_
  exact exists_congr fun e ↦
    (LinearEquiv.symm_apply_eq (A.groupCohomologyDualEquiv N (n + 1))).symm

variable [IsSplitMono ((groupHomology.inhomogeneousChains A).iCycles (n + 1))]

variable (N) in
/-- **The splitting of the universal coefficient sequence**: a `k`-linear equivalence
`Hⁿ⁺¹(G, Homₖ(A, N)) ≃ₗ[k] Ext¹(Hₙ(G, A), N) × (Hₙ₊₁(G, A) ⟶ N)` whose second component is the
pairing (`Rep.groupCohomologyUniversalCoefficientEquiv_apply_snd`) and whose inverse restricts to
`Rep.extToGroupCohomology` on the first factor
(`Rep.groupCohomologyUniversalCoefficientEquiv_symm_inl`) and to
`Rep.groupCohomologyKroneckerSection` on the second
(`Rep.groupCohomologyUniversalCoefficientEquiv_symm_inr`). It depends on a chosen retraction of the
chains onto the cycles. -/
def groupCohomologyUniversalCoefficientEquiv :
    groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) (n + 1) ≃ₗ[k]
      Ext.{u} (groupHomology A n) (ModuleCat.of k N) 1 ×
        (groupHomology A (n + 1) ⟶ ModuleCat.of k N) :=
  (A.groupCohomologyDualEquiv N (n + 1)).trans
    (TauCeti.ChainComplex.universalCoefficientEquiv k (groupHomology.inhomogeneousChains A)
      (ModuleCat.of k N) rfl)

/-- The inverse of `Rep.groupCohomologyUniversalCoefficientEquiv` restricts to
`Rep.extToGroupCohomology` on the `Ext` term. -/
@[simp]
theorem groupCohomologyUniversalCoefficientEquiv_symm_inl
    (e : Ext.{u} (groupHomology A n) (ModuleCat.of k N) 1) :
    (A.groupCohomologyUniversalCoefficientEquiv N n).symm (e, 0) =
      A.extToGroupCohomology N n e :=
  -- By definition, the decomposition is `Rep.groupCohomologyDualEquiv` followed by the one for the
  -- chain complex, so its inverse applies `Rep.groupCohomologyDualEquiv.symm` last.
  congrArg (A.groupCohomologyDualEquiv N (n + 1)).symm
    (TauCeti.ChainComplex.universalCoefficientEquiv_symm_inl rfl e)

/-- The inverse of `Rep.groupCohomologyUniversalCoefficientEquiv` restricts to
`Rep.groupCohomologyKroneckerSection` on the second factor. -/
@[simp]
theorem groupCohomologyUniversalCoefficientEquiv_symm_inr
    (g : groupHomology A (n + 1) ⟶ ModuleCat.of k N) :
    (A.groupCohomologyUniversalCoefficientEquiv N n).symm (0, g) =
      A.groupCohomologyKroneckerSection N (n + 1) g :=
  -- By definition, the decomposition is `Rep.groupCohomologyDualEquiv` followed by the one for the
  -- chain complex, so its inverse applies `Rep.groupCohomologyDualEquiv.symm` last.
  congrArg (A.groupCohomologyDualEquiv N (n + 1)).symm
    (TauCeti.ChainComplex.universalCoefficientEquiv_symm_inr rfl g)

/-- The second component of `Rep.groupCohomologyUniversalCoefficientEquiv` is the pairing. -/
@[simp]
theorem groupCohomologyUniversalCoefficientEquiv_apply_snd
    (x : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) (n + 1)) :
    (A.groupCohomologyUniversalCoefficientEquiv N n x).2 =
      A.groupCohomologyKronecker N (n + 1) x := by
  rw [groupCohomologyKronecker_eq_kronecker, ← groupCohomologyDualEquiv_apply]
  -- By definition, the decomposition is `Rep.groupCohomologyDualEquiv` followed by the one for the
  -- chain complex.
  exact TauCeti.ChainComplex.universalCoefficientEquiv_apply_snd rfl _

end Ext

end Rep

namespace groupCohomology

variable (k G) (N : Type u) [AddCommGroup N] [Module k N]

/-- The inhomogeneous cochains with values in a module `N` with trivial action are the linear dual
`Hom(C(G; k), N)` of the inhomogeneous chains. -/
def trivialCochainsDualIso :
    inhomogeneousCochains (Rep.trivial k G N) ≅
      (groupHomology.inhomogeneousChains (Rep.trivial k G k)).linearYonedaObj k
        (ModuleCat.of k N) :=
  (cochainsFunctor k G).mapIso (Y := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N))
      (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).symm ≪≫
    (Rep.trivial k G k).inhomogeneousCochainsDualIso N

/-- The duality for trivial coefficients is the duality for `Homₖ(k, N)` after the identification
`N ≅ Homₖ(k, N)` on coefficients. -/
theorem trivialCochainsDualIso_hom :
    (trivialCochainsDualIso k G N).hom =
      cochainsMap (A := Rep.trivial k G N)
          (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
          (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv ≫
        ((Rep.trivial k G k).inhomogeneousCochainsDualIso N).hom :=
  (rfl)

variable {k G N} in
/-- In degree `n`, the map of cochains along the isomorphism `N ≅ Homₖ(k, N)`, the inverse of
`MonoidalClosed.unitIsoSelf`, applies this isomorphism to each value of the cochain. -/
private theorem cochainsMap_unitIsoSelf_inv_f_apply (n : ℕ) (κ : (Fin n → G) → N) :
    (cochainsMap (A := Rep.trivial k G N)
        (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
        (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv).f n κ =
      (fun g ↦ (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv.hom (κ g) :
        (Fin n → G) → (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) :=
  LinearMap.congr_fun (cochainsMap_id_f_hom_eq_compLeft (A := Rep.trivial k G N)
    (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N))
    (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n) κ

variable {k G N} in
/-- The linear form of a cochain `κ` sends a chain `∑ r_g [g]` to `∑ r_g • κ g`. -/
theorem trivialCochainsDualIso_hom_f_apply (n : ℕ) (κ : (Fin n → G) → N)
    (c : (Fin n → G) →₀ k) :
    ConcreteCategory.hom (X := (groupHomology.inhomogeneousChains (Rep.trivial k G k)).X n)
        (Y := ModuleCat.of k N) ((trivialCochainsDualIso k G N).hom.f n κ) c =
      c.sum (fun g r ↦ r • κ g) := by
  -- the cochain with values in `Homₖ(k, N)` that corresponds to `κ`
  let κ' : (Fin n → G) → (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N) :=
    fun g ↦ (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv.hom (κ g)
  -- The first factor of `trivialCochainsDualIso` sends `κ` to `κ'`.
  have hκ : (cochainsMap (A := Rep.trivial k G N)
      (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
      (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv).f n κ = κ' :=
    cochainsMap_unitIsoSelf_inv_f_apply n κ
  have h : (trivialCochainsDualIso k G N).hom.f n κ =
      ((Rep.trivial k G k).inhomogeneousCochainsDualIso N).hom.f n κ' := by
    rw [trivialCochainsDualIso_hom, HomologicalComplex.comp_f, ← hκ]
    exact ConcreteCategory.comp_apply _ _ _
  rw [h]
  exact ((Rep.trivial k G k).inhomogeneousCochainsDualIso_hom_f_apply N n κ' c).trans <|
    Finsupp.sum_congr fun g _ ↦
      Rep.unitIsoSelf_inv_hom_apply (Rep.trivial k G N) (κ g) (c g)

variable {k G N} in
/-- The linear form of a cochain `κ` sends `r [g]` to `r • κ g`. -/
-- `simp↓`: the lemma is tried before `simp` rewrites the types of the chain complexes in it.
@[simp↓]
theorem trivialCochainsDualIso_hom_f_single (n : ℕ) (κ : (Fin n → G) → N) (g : Fin n → G)
    (r : k) :
    ConcreteCategory.hom (X := (groupHomology.inhomogeneousChains (Rep.trivial k G k)).X n)
        (Y := ModuleCat.of k N) ((trivialCochainsDualIso k G N).hom.f n κ)
          (Finsupp.single g r) = r • κ g :=
  (trivialCochainsDualIso_hom_f_apply n κ _).trans (Finsupp.sum_single_index (zero_smul k _))

/-- The isomorphism `Hⁿ(G, N) ≅ Hⁿ(G, Homₖ(k, N))` given by `N ≅ Homₖ(k, N)`. -/
private def unitEquiv (n : ℕ) :
    groupCohomology (Rep.trivial k G N) n ≃ₗ[k]
      groupCohomology ((Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) n :=
  ((functor k G n).mapIso (Y := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N))
    (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).symm).toLinearEquiv

private theorem unitEquiv_apply (n : ℕ) (x : groupCohomology (Rep.trivial k G N) n) :
    unitEquiv k G N n x =
      map (A := Rep.trivial k G N) (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N))
        (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n x :=
  rfl

private theorem homologyMap_trivialCochainsDualIso (n : ℕ)
    (x : groupCohomology (Rep.trivial k G N) n) :
    homologyMap (trivialCochainsDualIso k G N).hom n x =
      homologyMap ((Rep.trivial k G k).inhomogeneousCochainsDualIso N).hom n
        (unitEquiv k G N n x) := by
  rw [trivialCochainsDualIso_hom, homologyMap_comp, unitEquiv_apply]
  exact ConcreteCategory.comp_apply _ _ _

variable {k G N} in
/-- The cocycle with values in `Homₖ(k, N)` that corresponds to `κ` has the value `r ↦ r • κ g` at
the tuple `g`. -/
private theorem iCocycles_cocyclesMap_unitIsoSelf_inv_apply (n : ℕ)
    (κ : cocycles (Rep.trivial k G N) n) (g : Fin n → G) (r : k) :
    DFunLike.coe (F := k →ₗ[k] N)
        (iCocycles ((Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) n
          (cocyclesMap (A := Rep.trivial k G N)
            (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
            (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n κ) g) r =
      r • (iCocycles (Rep.trivial k G N) n κ g : N) := by
  have h := (ConcreteCategory.comp_apply _ _ _).symm.trans <|
    (ConcreteCategory.congr_hom (cyclesMap_i (cochainsMap (A := Rep.trivial k G N)
      (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
      (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv) n) κ).trans <|
    (ConcreteCategory.comp_apply _ _ _).trans <|
    cochainsMap_unitIsoSelf_inv_f_apply n (iCocycles (Rep.trivial k G N) n κ)
  exact (congrArg (fun c : (Fin n → G) → (k →ₗ[k] N) ↦ c g r) h).trans
    (Rep.unitIsoSelf_inv_hom_apply (Rep.trivial k G N) (iCocycles (Rep.trivial k G N) n κ g) r)

private theorem unitEquiv_π (n : ℕ) (κ : cocycles (Rep.trivial k G N) n) :
    unitEquiv k G N n (π _ n κ) =
      π _ n (cocyclesMap (A := Rep.trivial k G N)
        (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
        (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n κ) :=
  ConcreteCategory.congr_hom (π_map (A := Rep.trivial k G N)
    (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
    (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n) κ

/-- **The evaluation of group cohomology on group homology** for trivial coefficients: the pairing
`Rep.groupCohomologyKronecker` for `A = k`, read through `N ≅ Homₖ(k, N)`. -/
def cohomologyEvaluation (n : ℕ) :
    groupCohomology (Rep.trivial k G N) n →ₗ[k]
      (groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) :=
  ((Rep.trivial k G k).groupCohomologyKronecker N n).comp
    (map (A := Rep.trivial k G N) (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N))
      (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n).hom

variable {k G N}

/-- The evaluation of a class is the pairing `Rep.groupCohomologyKronecker` for `A = k` with the
image of the class under `N ≅ Homₖ(k, N)`. -/
-- Not a `simp` lemma: `simp` evaluates on representatives with `cohomologyEvaluation_π_π`.
theorem cohomologyEvaluation_apply (n : ℕ) (x : groupCohomology (Rep.trivial k G N) n) :
    cohomologyEvaluation k G N n x =
      (Rep.trivial k G k).groupCohomologyKronecker N n
        (map (A := Rep.trivial k G N)
          (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N)) (MonoidHom.id G)
          (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n x) := by
  rw [cohomologyEvaluation]
  exact LinearMap.comp_apply _ _ _

/-- The evaluation is the Kronecker map of the complex of inhomogeneous chains. -/
theorem cohomologyEvaluation_eq_kronecker (n : ℕ) (x : groupCohomology (Rep.trivial k G N) n) :
    cohomologyEvaluation k G N n x =
      TauCeti.ChainComplex.kronecker k (groupHomology.inhomogeneousChains (Rep.trivial k G k))
        (ModuleCat.of k N) n (homologyMap (trivialCochainsDualIso k G N).hom n x) := by
  rw [cohomologyEvaluation_apply, ← unitEquiv_apply, homologyMap_trivialCochainsDualIso]
  exact (Rep.trivial k G k).groupCohomologyKronecker_eq_kronecker N n _

/-- On representatives, the evaluation of a cocycle `κ` on a cycle `∑ r_g [g]` is
`∑ r_g • κ g`. -/
@[simp]
theorem cohomologyEvaluation_π_π (n : ℕ) (κ : cocycles (Rep.trivial k G N) n)
    (c : groupHomology.cycles (Rep.trivial k G k) n) :
    cohomologyEvaluation k G N n (π _ n κ) (groupHomology.π _ n c) =
      Finsupp.sum (M := k) (groupHomology.iCycles (Rep.trivial k G k) n c)
        (fun g r ↦ r • (iCocycles (Rep.trivial k G N) n κ g : N)) := by
  rw [cohomologyEvaluation_apply, ← unitEquiv_apply, unitEquiv_π]
  exact ((Rep.trivial k G k).groupCohomologyKronecker_π_π n _ c).trans <|
    Finsupp.sum_congr fun g _ ↦ iCocycles_cocyclesMap_unitIsoSelf_inv_apply n κ g _

open Finsupp in
/-- The pairing of a degree-one class with the bar cycle `r [g]` is `r` times the value
of its character at `g`. -/
@[simp]
theorem cohomologyEvaluation_H1π_single (x : groupCohomology (Rep.trivial k G N) 1)
    (g : G) (r : k) :
    cohomologyEvaluation k G N 1 x
        (groupHomology.H1π (Rep.trivial k G k)
          ((groupHomology.cycles₁IsoOfIsTrivial (Rep.trivial k G k)).inv (single g r))) =
      r • ((H1IsoOfIsTrivial (Rep.trivial k G N)).hom x (Additive.ofMul g) : N) := by
  induction x using H1_induction_on with
  | h f =>
    rw [H1IsoOfIsTrivial_H1π_apply_apply, H1π, groupHomology.H1π]
    rw [ModuleCat.comp_apply, ModuleCat.comp_apply, cohomologyEvaluation_π_π]
    rw [groupHomology.isoCycles₁_inv_comp_iCycles_apply, isoCocycles₁_inv_comp_iCocycles_apply]
    -- The inclusions of the concrete cycles and cocycles are subtype projections.
    simp only [groupHomology.chainsIso₁, LinearEquiv.toModuleIso_inv, ModuleCat.hom_ofHom,
      domLCongr_symm, LinearEquiv.coe_toLinearMap]
    erw [domLCongr_single (i := g) (m := (r : Rep.trivial k G k)), sum_single_index (by simp)]
    -- The inverse of cochainsIso₁ reads a one-entry tuple at its unique entry.
    rfl

/-- The evaluation is bijective when the pairing `Rep.groupCohomologyKronecker` for `A = k` is,
since the two differ by the isomorphism `N ≅ Homₖ(k, N)` on coefficients. -/
private theorem cohomologyEvaluation_bijective {n : ℕ}
    (h : Function.Bijective ((Rep.trivial k G k).groupCohomologyKronecker N n)) :
    Function.Bijective (cohomologyEvaluation k G N n) := by
  have he : ⇑(cohomologyEvaluation k G N n) =
      (Rep.trivial k G k).groupCohomologyKronecker N n ∘ unitEquiv k G N n :=
    funext fun x ↦ by rw [cohomologyEvaluation_apply, ← unitEquiv_apply, Function.comp_apply]
  rw [he]
  exact h.comp (unitEquiv k G N n).bijective

/-- **Degree zero**: over every commutative ring, `H⁰(G, N) ⟶ Hom(H₀(G, k), N)` is bijective. -/
theorem cohomologyEvaluation_bijective_zero :
    Function.Bijective (cohomologyEvaluation k G N 0) :=
  cohomologyEvaluation_bijective ((Rep.trivial k G k).groupCohomologyKronecker_bijective_zero N)

/-- **Injective coefficients**: over every commutative ring, if `N` is an injective module, then
the evaluation `Hⁿ(G, N) ⟶ Hom(Hₙ(G, k), N)` is bijective in every degree. For `k = ℤ` this applies
to every divisible group `N`, for example `ℚ/ℤ`, by `ModuleCat.injective_of_isDivisibleBy`. -/
theorem cohomologyEvaluation_bijective_of_injective [Injective (ModuleCat.of k N)] (n : ℕ) :
    Function.Bijective (cohomologyEvaluation k G N n) :=
  cohomologyEvaluation_bijective
    ((Rep.trivial k G k).groupCohomologyKronecker_bijective_of_injective N n)

/-- Divisible coefficients are covered for `k = ℤ`, by instance search. -/
example (G N : Type) [Group G] [AddCommGroup N] [IsDivisibleBy N ℕ] (n : ℕ) :
    Function.Bijective (cohomologyEvaluation ℤ G N n) :=
  cohomologyEvaluation_bijective_of_injective n

section KroneckerSection

variable (n : ℕ) [IsSplitMono ((groupHomology.inhomogeneousChains (Rep.trivial k G k)).iCycles n)]

variable (k G N) in
/-- A `k`-linear right inverse of the evaluation. It depends on a chosen retraction of the chains
onto the cycles. -/
def cohomologyEvaluationSection :
    (groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) →ₗ[k]
      groupCohomology (Rep.trivial k G N) n :=
  (unitEquiv k G N n).symm.toLinearMap.comp
    ((Rep.trivial k G k).groupCohomologyKroneckerSection N n)

/-- Under `N ≅ Homₖ(k, N)`, `groupCohomology.cohomologyEvaluationSection` is the section
`Rep.groupCohomologyKroneckerSection` for `A = k`. -/
theorem map_unitIsoSelf_inv_cohomologyEvaluationSection
    (g : groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) :
    map (A := Rep.trivial k G N) (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N))
        (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv n
        (cohomologyEvaluationSection k G N n g) =
      (Rep.trivial k G k).groupCohomologyKroneckerSection N n g := by
  rw [← unitEquiv_apply]
  exact (unitEquiv k G N n).apply_symm_apply _

/-- Under the duality of cochains and chains, `groupCohomology.cohomologyEvaluationSection` is the
section `TauCeti.ChainComplex.kroneckerSection` of the inhomogeneous chains. -/
theorem homologyMap_cohomologyEvaluationSection
    (g : groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) :
    homologyMap (trivialCochainsDualIso k G N).hom n (cohomologyEvaluationSection k G N n g) =
      TauCeti.ChainComplex.kroneckerSection k
        (groupHomology.inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k N) n g := by
  rw [homologyMap_trivialCochainsDualIso, unitEquiv_apply,
    map_unitIsoSelf_inv_cohomologyEvaluationSection]
  exact (Rep.trivial k G k).homologyMap_groupCohomologyKroneckerSection n g

/-- `groupCohomology.cohomologyEvaluationSection` is a right inverse of the evaluation. -/
@[simp]
theorem cohomologyEvaluation_cohomologyEvaluationSection
    (g : groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) :
    cohomologyEvaluation k G N n (cohomologyEvaluationSection k G N n g) = g := by
  rw [cohomologyEvaluation_eq_kronecker, homologyMap_cohomologyEvaluationSection]
  exact TauCeti.ChainComplex.kronecker_kroneckerSection n g

/-- Every morphism `Hₙ(G, k) ⟶ N` is the evaluation of a class in `Hⁿ(G, N)`. -/
theorem cohomologyEvaluation_surjective :
    Function.Surjective (cohomologyEvaluation k G N n) :=
  fun g ↦
    ⟨cohomologyEvaluationSection k G N n g, cohomologyEvaluation_cohomologyEvaluationSection n g⟩

end KroneckerSection

section Ext

variable (n : ℕ) [Projective ((groupHomology.inhomogeneousChains (Rep.trivial k G k)).cycles n)]
  [IsSplitMono ((groupHomology.inhomogeneousChains (Rep.trivial k G k)).iCycles n)]

variable (k G N) in
/-- **The `Ext` term of the universal coefficient sequence**: the class of a morphism `β` from the
boundaries of `C(G; k)` in degree `n` goes to the class of the cocycle given by the boundary map
followed by `β`; see `groupCohomology.extToCohomology_extClass_comp_mk₀`. -/
def extToCohomology :
    Ext.{u} (groupHomology (Rep.trivial k G k) n) (ModuleCat.of k N) 1 →ₗ[k]
      groupCohomology (Rep.trivial k G N) (n + 1) :=
  (unitEquiv k G N (n + 1)).symm.toLinearMap.comp ((Rep.trivial k G k).extToGroupCohomology N n)

/-- Under `N ≅ Homₖ(k, N)`, `groupCohomology.extToCohomology` is the map `Rep.extToGroupCohomology`
for `A = k`. -/
theorem map_unitIsoSelf_inv_extToCohomology
    (e : Ext.{u} (groupHomology (Rep.trivial k G k) n) (ModuleCat.of k N) 1) :
    map (A := Rep.trivial k G N) (B := (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N))
        (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := Rep.trivial k G N)).inv (n + 1)
        (extToCohomology k G N n e) = (Rep.trivial k G k).extToGroupCohomology N n e := by
  rw [← unitEquiv_apply]
  exact (unitEquiv k G N (n + 1)).apply_symm_apply _

/-- Under the duality of cochains and chains, `groupCohomology.extToCohomology` is the map
`TauCeti.ChainComplex.extToHomology` of the inhomogeneous chains. -/
theorem homologyMap_extToCohomology
    (e : Ext.{u} (groupHomology (Rep.trivial k G k) n) (ModuleCat.of k N) 1) :
    homologyMap (trivialCochainsDualIso k G N).hom (n + 1) (extToCohomology k G N n e) =
      TauCeti.ChainComplex.extToHomology k (groupHomology.inhomogeneousChains (Rep.trivial k G k))
        (ModuleCat.of k N) (n + 1) n e := by
  rw [homologyMap_trivialCochainsDualIso, unitEquiv_apply, map_unitIsoSelf_inv_extToCohomology]
  exact (Rep.trivial k G k).homologyMap_extToGroupCohomology n e

/-- **The characterization of `groupCohomology.extToCohomology`**: if the cocycle `κ` has the value
`β (∂[g])` at each tuple `g`, then the class of `β` in `Ext¹(Hₙ(G, k), N)` goes to the class
of `κ`. -/
theorem extToCohomology_extClass_comp_mk₀
    (β : kernel (groupHomology.π (Rep.trivial k G k) n) ⟶ ModuleCat.of k N)
    (κ : cocycles (Rep.trivial k G N) (n + 1))
    (hκ : ∀ g : Fin (n + 1) → G, iCocycles (Rep.trivial k G N) (n + 1) κ g =
      β ((groupHomology.inhomogeneousChains (Rep.trivial k G k)).toBoundaries (n + 1) n
        (Finsupp.single g (1 : k)))) :
    extToCohomology k G N n
        ((TauCeti.kernelSequence_shortExact (groupHomology.π (Rep.trivial k G k) n)).extClass.comp
          (Ext.mk₀ β) (add_zero 1)) = π (Rep.trivial k G N) (n + 1) κ := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [unitEquiv_π]
  refine (Rep.trivial k G k).extToGroupCohomology_extClass_comp_mk₀ n β _ fun g r ↦ ?_
  -- both sides are linear in the coefficient `r`
  refine (iCocycles_cocyclesMap_unitIsoSelf_inv_apply (n + 1) κ g r).trans
    ((congrArg (r • ·) (hκ g)).trans ?_)
  have hr : Finsupp.single g r = r • Finsupp.single g (1 : k) := by simp
  rw [hr]
  exact (((groupHomology.inhomogeneousChains (Rep.trivial k G k)).toBoundaries (n + 1) n ≫
    β).hom.map_smul r _).symm

/-- The map `Ext¹(Hₙ(G, k), N) ⟶ Hⁿ⁺¹(G, N)` is injective. -/
theorem extToCohomology_injective : Function.Injective (extToCohomology k G N n) :=
  (unitEquiv k G N (n + 1)).symm.injective.comp
    ((Rep.trivial k G k).extToGroupCohomology_injective n)

/-- A class in `Hⁿ⁺¹(G, N)` evaluates to zero on `Hₙ₊₁(G, k)` exactly when it comes from
`Ext¹(Hₙ(G, k), N)`. -/
theorem exact_extToCohomology_cohomologyEvaluation :
    Function.Exact (extToCohomology k G N n) (cohomologyEvaluation k G N (n + 1)) := by
  intro x
  rw [cohomologyEvaluation_apply, ← unitEquiv_apply]
  refine ((Rep.trivial k G k).exact_extToGroupCohomology_groupCohomologyKronecker n _).trans ?_
  exact exists_congr fun e ↦ (LinearEquiv.symm_apply_eq (unitEquiv k G N (n + 1))).symm

variable [IsSplitMono ((groupHomology.inhomogeneousChains (Rep.trivial k G k)).iCycles (n + 1))]

/-- **The universal coefficient theorem for group cohomology**: let `G` act trivially on `N`. If the
cycles `Zₙ` of `C(G; k)` are projective and the inclusions `Zₙ ⟶ Cₙ` and `Zₙ₊₁ ⟶ Cₙ₊₁` split, then
`0 ⟶ Ext¹(Hₙ(G, k), N) ⟶ Hⁿ⁺¹(G, N) ⟶ Hom(Hₙ₊₁(G, k), N) ⟶ 0` is exact, and the evaluation has a
`k`-linear right inverse. -/
theorem universalCoefficient_cohomology :
    Function.Injective (extToCohomology k G N n) ∧
      Function.Exact (extToCohomology k G N n) (cohomologyEvaluation k G N (n + 1)) ∧
      ∃ s : (groupHomology (Rep.trivial k G k) (n + 1) ⟶ ModuleCat.of k N) →ₗ[k]
          groupCohomology (Rep.trivial k G N) (n + 1),
        cohomologyEvaluation k G N (n + 1) ∘ₗ s = LinearMap.id :=
  ⟨extToCohomology_injective n, exact_extToCohomology_cohomologyEvaluation n,
    cohomologyEvaluationSection k G N (n + 1),
    LinearMap.ext (cohomologyEvaluation_cohomologyEvaluationSection (n + 1))⟩

variable (k G N) in
/-- **The splitting of the universal coefficient sequence**: a `k`-linear equivalence
`Hⁿ⁺¹(G, N) ≃ₗ[k] Ext¹(Hₙ(G, k), N) × (Hₙ₊₁(G, k) ⟶ N)` whose second component is the evaluation
(`groupCohomology.universalCoefficientEquiv_apply_snd`) and whose inverse restricts to
`groupCohomology.extToCohomology` on the first factor
(`groupCohomology.universalCoefficientEquiv_symm_inl`) and to
`groupCohomology.cohomologyEvaluationSection` on the second
(`groupCohomology.universalCoefficientEquiv_symm_inr`). It depends on a chosen retraction of the
chains onto the cycles. -/
def universalCoefficientEquiv :
    groupCohomology (Rep.trivial k G N) (n + 1) ≃ₗ[k]
      Ext.{u} (groupHomology (Rep.trivial k G k) n) (ModuleCat.of k N) 1 ×
        (groupHomology (Rep.trivial k G k) (n + 1) ⟶ ModuleCat.of k N) :=
  (unitEquiv k G N (n + 1)).trans
    ((Rep.trivial k G k).groupCohomologyUniversalCoefficientEquiv N n)

/-- The inverse of `groupCohomology.universalCoefficientEquiv` restricts to
`groupCohomology.extToCohomology` on the `Ext` term. -/
@[simp]
theorem universalCoefficientEquiv_symm_inl
    (e : Ext.{u} (groupHomology (Rep.trivial k G k) n) (ModuleCat.of k N) 1) :
    (universalCoefficientEquiv k G N n).symm (e, 0) = extToCohomology k G N n e :=
  -- By definition, the decomposition is `unitEquiv` followed by the decomposition for
  -- the representation `k`, so its inverse applies `unitEquiv.symm` last.
  congrArg (unitEquiv k G N (n + 1)).symm
    ((Rep.trivial k G k).groupCohomologyUniversalCoefficientEquiv_symm_inl n e)

/-- The inverse of `groupCohomology.universalCoefficientEquiv` restricts to
`groupCohomology.cohomologyEvaluationSection` on the second factor. -/
@[simp]
theorem universalCoefficientEquiv_symm_inr
    (g : groupHomology (Rep.trivial k G k) (n + 1) ⟶ ModuleCat.of k N) :
    (universalCoefficientEquiv k G N n).symm (0, g) =
      cohomologyEvaluationSection k G N (n + 1) g :=
  -- By definition, the decomposition is `unitEquiv` followed by the decomposition for
  -- the representation `k`, so its inverse applies `unitEquiv.symm` last.
  congrArg (unitEquiv k G N (n + 1)).symm
    ((Rep.trivial k G k).groupCohomologyUniversalCoefficientEquiv_symm_inr n g)

/-- The second component of `groupCohomology.universalCoefficientEquiv` is the evaluation. -/
@[simp]
theorem universalCoefficientEquiv_apply_snd
    (x : groupCohomology (Rep.trivial k G N) (n + 1)) :
    (universalCoefficientEquiv k G N n x).2 = cohomologyEvaluation k G N (n + 1) x := by
  rw [cohomologyEvaluation_apply, ← unitEquiv_apply]
  -- By definition, the decomposition is `unitEquiv` followed by the decomposition for the
  -- representation `k`.
  exact (Rep.trivial k G k).groupCohomologyUniversalCoefficientEquiv_apply_snd n _

end Ext

/-- The conditions on the cycles hold when every `k`-module has projective dimension at most one, by
instance search. -/
example [∀ V : ModuleCat.{u} k, HasProjectiveDimensionLE V 1] (n : ℕ) :
    groupCohomology (Rep.trivial k G N) (n + 1) ≃ₗ[k]
      Ext.{u} (groupHomology (Rep.trivial k G k) n) (ModuleCat.of k N) 1 ×
        (groupHomology (Rep.trivial k G k) (n + 1) ⟶ ModuleCat.of k N) :=
  universalCoefficientEquiv k G N n

/-- The conditions on the cycles hold for `k = ℤ`, by instance search. -/
example (G A : Type) [Group G] [AddCommGroup A] (n : ℕ) :
    Function.Exact (extToCohomology ℤ G A n) (cohomologyEvaluation ℤ G A (n + 1)) :=
  exact_extToCohomology_cohomologyEvaluation n

end groupCohomology
