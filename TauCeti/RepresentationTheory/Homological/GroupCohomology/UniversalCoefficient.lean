/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.Category.ModuleCat.Projective.Dimension
public import TauCeti.Algebra.Homology.UniversalCoefficient.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Kronecker
import Mathlib.Algebra.Category.Grp.Injective
import TauCeti.RepresentationTheory.Homological.GroupHomology.Resolution

/-!
# The universal coefficient sequence for group cohomology

Let `G` be a group, `k` a commutative ring and `N` a `k`-module with trivial action of `G`.
Suppose that every `k`-module has projective dimension at most one, for example that `k` is a
principal ideal domain (`ModuleCat.hasProjectiveDimensionLE_one_of_isPrincipalIdealRing`). Then

`0 ⟶ Ext¹(Hₙ(G, k), N) ⟶ Hⁿ⁺¹(G, N) ⟶ Hom(Hₙ₊₁(G, k), N) ⟶ 0`

is exact and splits. The second map evaluates cocycles on cycles. The splitting depends on a
choice.

The inhomogeneous chains `C(G; k)` are free `k`-modules, and the inhomogeneous cochains with
values in `N` are their linear dual `Hom(C(G; k), N)`
(`groupCohomology.trivialCochainsDualIso`). The sequence is the algebraic universal coefficient
sequence of `TauCeti.Algebra.Homology.UniversalCoefficient.Basic` for this complex. Two statements
hold over every commutative ring `k`: the evaluation is bijective in degree `0`, and it is
bijective in all degrees when `N` is injective.

## Main declarations

* `Rep.inhomogeneousCochainsDualIso`: the cochains with values in `Homₖ(A, N)` are the linear dual
  of the inhomogeneous chains of `A`.
* `groupCohomology.cohomologyEvaluation`: the evaluation `Hⁿ(G, N) →ₗ[k] (Hₙ(G, k) ⟶ N)`,
  computed on representatives by `groupCohomology.cohomologyEvaluation_π_π`.
* `groupCohomology.extToCohomology`: the map `Ext¹(Hₙ(G, k), N) →ₗ[k] Hⁿ⁺¹(G, N)`, characterized
  by `groupCohomology.extToCohomology_extClass_comp_mk₀`.
* `groupCohomology.universalCoefficient_cohomology`: the sequence is exact and splits.
* `groupCohomology.cohomologyEvaluation_bijective_zero` and
  `groupCohomology.cohomologyEvaluation_bijective_of_injective`: the two bijective cases.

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

/-- The inhomogeneous chains with coefficients in a projective `k`-module are projective. -/
instance groupHomology.projective_inhomogeneousChains_X (A : Rep.{u} k G) [Module.Projective k A]
    (n : ℕ) : Projective ((groupHomology.inhomogeneousChains A).X n) := by
  have h : Projective (ModuleCat.of k ((Fin n → G) →₀ A)) := inferInstance
  exact h

namespace Rep

variable (A : Rep.{u} k G) (N : Type u) [AddCommGroup N] [Module k N]

/-- **Cochains are the dual of chains**: the inhomogeneous cochains with values in `Homₖ(A, N)`
are the linear dual with values in `N` of the inhomogeneous chains with coefficients in `A`. -/
def inhomogeneousCochainsDualIso :
    groupCohomology.inhomogeneousCochains ((Rep.ihom A).obj (Rep.trivial k G N)) ≅
      (groupHomology.inhomogeneousChains A).linearYonedaObj k (ModuleCat.of k N) :=
  A.inhomogeneousCochainsIhomIso N ≪≫
    (TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).mapIso
      (groupHomology.inhomogeneousChainsIso A).op

/-- The linear form of a cochain sums the values of the cochain at the tuples of a chain, applied
to their coefficients. -/
theorem inhomogeneousCochainsDualIso_hom_f_apply (n : ℕ)
    (κ : (Fin n → G) → (Rep.ihom A).obj (Rep.trivial k G N)) (c : (Fin n → G) →₀ A) :
    ConcreteCategory.hom (X := (groupHomology.inhomogeneousChains A).X n)
        (Y := ModuleCat.of k N) ((A.inhomogeneousCochainsDualIso N).hom.f n κ) c =
      c.sum (fun g a ↦ DFunLike.coe (F := A →ₗ[k] N) (κ g) a) :=
  A.inhomogeneousCochainsIhomIso_hom_f_apply N n κ c

/-- The pairing of group cohomology with group homology is the Kronecker map of the complex of
inhomogeneous chains. -/
theorem groupCohomologyKronecker_eq_kronecker (n : ℕ)
    (x : groupCohomology ((Rep.ihom A).obj (Rep.trivial k G N)) n) :
    A.groupCohomologyKronecker N n x =
      TauCeti.ChainComplex.kronecker k (groupHomology.inhomogeneousChains A) (ModuleCat.of k N) n
        (homologyMap (A.inhomogeneousCochainsDualIso N).hom n x) := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  refine (A.groupCohomologyKronecker_eq_resolution N n (barResolution k G) x y).trans ?_
  rw [groupHomologyIso_barResolution_hom, ← inhomogeneousCochainsIhomIso_homologyMap_hom]
  have hx := ConcreteCategory.congr_hom (homologyMap_comp (A.inhomogeneousCochainsIhomIso N).hom
    ((TauCeti.ChainComplex.linearYonedaFunctor k (ModuleCat.of k N)).map
      (groupHomology.inhomogeneousChainsIso A).hom.op) n) x
  have h := (congrArg (TauCeti.ChainComplex.kronecker k (groupHomology.inhomogeneousChains A)
    (ModuleCat.of k N) n) hx).trans (TauCeti.ChainComplex.kronecker_naturality
      (groupHomology.inhomogeneousChainsIso A).hom n _)
  exact (ConcreteCategory.congr_hom h y).symm

variable (k G) in
/-- A module with trivial action is the internal hom from the trivial representation `k`. -/
def trivialIhomUnitIso :
    Rep.trivial k G N ≅ (Rep.ihom (Rep.trivial k G k)).obj (Rep.trivial k G N) :=
  (MonoidalClosed.unitNatIso (C := Rep.{u} k G)).app (Rep.trivial k G N)

/-- An element `x` corresponds to the linear map `r ↦ r • x`. -/
theorem trivialIhomUnitIso_hom_apply (x : N) (r : k) :
    DFunLike.coe (F := k →ₗ[k] N) ((trivialIhomUnitIso k G N).hom.hom x) r = r • x :=
  (rfl)

end Rep

namespace groupCohomology

variable (k G) (N : Type u) [AddCommGroup N] [Module k N]

/-- The inhomogeneous cochains with values in a module `N` with trivial action are the linear dual
`Hom(C(G; k), N)` of the inhomogeneous chains. -/
def trivialCochainsDualIso :
    inhomogeneousCochains (Rep.trivial k G N) ≅
      (groupHomology.inhomogeneousChains (Rep.trivial k G k)).linearYonedaObj k
        (ModuleCat.of k N) :=
  (cochainsFunctor k G).mapIso (Rep.trivialIhomUnitIso k G N) ≪≫
    (Rep.trivial k G k).inhomogeneousCochainsDualIso N

/-- The duality for trivial coefficients is the duality for `Homₖ(k, N)` after the identification
`N ≅ Homₖ(k, N)` on coefficients. -/
theorem trivialCochainsDualIso_hom :
    (trivialCochainsDualIso k G N).hom =
      cochainsMap (A := Rep.trivial k G N) (MonoidHom.id G) (Rep.trivialIhomUnitIso k G N).hom ≫
        ((Rep.trivial k G k).inhomogeneousCochainsDualIso N).hom :=
  (rfl)

variable {k G N} in
/-- The linear form of a cochain `κ` sends a chain `∑ r_g [g]` to `∑ r_g • κ g`. -/
theorem trivialCochainsDualIso_hom_f_apply (n : ℕ) (κ : (Fin n → G) → N)
    (c : (Fin n → G) →₀ k) :
    ConcreteCategory.hom (X := (groupHomology.inhomogeneousChains (Rep.trivial k G k)).X n)
        (Y := ModuleCat.of k N) ((trivialCochainsDualIso k G N).hom.f n κ) c =
      c.sum (fun g r ↦ r • κ g) :=
  ((Rep.trivial k G k).inhomogeneousCochainsDualIso_hom_f_apply N n _ c).trans <|
    Finsupp.sum_congr fun g _ ↦ Rep.trivialIhomUnitIso_hom_apply N (κ g) (c g)

variable {k G N} in
/-- The linear form of a cochain `κ` sends `r [g]` to `r • κ g`. -/
theorem trivialCochainsDualIso_hom_f_single (n : ℕ) (κ : (Fin n → G) → N) (g : Fin n → G)
    (r : k) :
    ConcreteCategory.hom (X := (groupHomology.inhomogeneousChains (Rep.trivial k G k)).X n)
        (Y := ModuleCat.of k N) ((trivialCochainsDualIso k G N).hom.f n κ)
          (Finsupp.single g r) = r • κ g :=
  (trivialCochainsDualIso_hom_f_apply n κ _).trans (Finsupp.sum_single_index (zero_smul k _))

/-- The group cohomology of `N` as the cohomology of the dual of the inhomogeneous chains. -/
private def dualEquiv (n : ℕ) :
    groupCohomology (Rep.trivial k G N) n ≃ₗ[k]
      ((groupHomology.inhomogeneousChains (Rep.trivial k G k)).linearYonedaObj k
        (ModuleCat.of k N)).homology n :=
  (homologyMapIso (trivialCochainsDualIso k G N) n).toLinearEquiv

/-- **The evaluation of group cohomology on group homology** for trivial coefficients: the pairing
`Rep.groupCohomologyKronecker` for `A = k`, read through `N ≅ Homₖ(k, N)`. -/
def cohomologyEvaluation (n : ℕ) :
    groupCohomology (Rep.trivial k G N) n →ₗ[k]
      (groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) :=
  ((Rep.trivial k G k).groupCohomologyKronecker N n).comp
    (map (A := Rep.trivial k G N) (MonoidHom.id G) (Rep.trivialIhomUnitIso k G N).hom n).hom

variable {k G N}

/-- The evaluation is the Kronecker map of the complex of inhomogeneous chains. -/
theorem cohomologyEvaluation_eq_kronecker (n : ℕ) (x : groupCohomology (Rep.trivial k G N) n) :
    cohomologyEvaluation k G N n x =
      TauCeti.ChainComplex.kronecker k (groupHomology.inhomogeneousChains (Rep.trivial k G k))
        (ModuleCat.of k N) n (homologyMap (trivialCochainsDualIso k G N).hom n x) := by
  have hx : homologyMap (trivialCochainsDualIso k G N).hom n x =
      homologyMap ((Rep.trivial k G k).inhomogeneousCochainsDualIso N).hom n
        (map (A := Rep.trivial k G N) (MonoidHom.id G) (Rep.trivialIhomUnitIso k G N).hom n x) := by
    rw [trivialCochainsDualIso_hom, homologyMap_comp]
    exact ConcreteCategory.comp_apply _ _ _
  have he : cohomologyEvaluation k G N n x =
      (Rep.trivial k G k).groupCohomologyKronecker N n
        (map (A := Rep.trivial k G N) (MonoidHom.id G) (Rep.trivialIhomUnitIso k G N).hom n x) := by
    rw [cohomologyEvaluation]
    exact LinearMap.comp_apply _ _ _
  rw [he, hx]
  exact (Rep.trivial k G k).groupCohomologyKronecker_eq_kronecker N n _

/-- On representatives, the evaluation of a cocycle `κ` on a cycle `∑ r_g [g]` is
`∑ r_g • κ g`. -/
@[simp]
theorem cohomologyEvaluation_π_π (n : ℕ) (κ : cocycles (Rep.trivial k G N) n)
    (c : groupHomology.cycles (Rep.trivial k G k) n) :
    cohomologyEvaluation k G N n (π _ n κ) (groupHomology.π _ n c) =
      Finsupp.sum (M := k) (groupHomology.iCycles (Rep.trivial k G k) n c)
        (fun g r ↦ r • (iCocycles (Rep.trivial k G N) n κ g : N)) := by
  let Y := (groupHomology.inhomogeneousChains (Rep.trivial k G k)).linearYonedaObj k
    (ModuleCat.of k N)
  let D : inhomogeneousCochains (Rep.trivial k G N) ⟶ Y := (trivialCochainsDualIso k G N).hom
  have hπ : homologyMap D n (π _ n κ) = Y.homologyπ n (cyclesMap D n κ) :=
    ConcreteCategory.congr_hom (homologyπ_naturality D n) κ
  have hi : Y.iCycles n (cyclesMap D n κ) = D.f n (iCocycles _ n κ) :=
    ConcreteCategory.congr_hom (cyclesMap_i D n) κ
  rw [cohomologyEvaluation_eq_kronecker, hπ]
  refine (TauCeti.ChainComplex.kronecker_homologyπ_homologyπ n (cyclesMap D n κ) c).trans ?_
  rw [hi]
  exact trivialCochainsDualIso_hom_f_apply n _ _

/-- **Degree zero**: over every commutative ring, `H⁰(G, N) ⟶ Hom(H₀(G, k), N)` is bijective. -/
theorem cohomologyEvaluation_bijective_zero :
    Function.Bijective (cohomologyEvaluation k G N 0) := by
  rw [funext (cohomologyEvaluation_eq_kronecker (k := k) (G := G) (N := N) 0)]
  exact (TauCeti.ChainComplex.kronecker_bijective_of_isIso 0).comp (dualEquiv k G N 0).bijective

/-- **Injective coefficients**: over every commutative ring, if `N` is an injective module, then
the evaluation `Hⁿ(G, N) ⟶ Hom(Hₙ(G, k), N)` is bijective in every degree. -/
theorem cohomologyEvaluation_bijective_of_injective [Injective (ModuleCat.of k N)] (n : ℕ) :
    Function.Bijective (cohomologyEvaluation k G N n) := by
  rw [funext (cohomologyEvaluation_eq_kronecker (k := k) (G := G) (N := N) n)]
  exact (TauCeti.ChainComplex.kronecker_bijective n).comp (dualEquiv k G N n).bijective

section Hereditary

variable [∀ V : ModuleCat.{u} k, HasProjectiveDimensionLE V 1]

variable (k G N) in
/-- **The `Ext` term of the universal coefficient sequence**: the class of a morphism `β` from the
boundaries of `C(G; k)` in degree `n` goes to the class of the cocycle given by the boundary map
followed by `β`; see `groupCohomology.extToCohomology_extClass_comp_mk₀`. -/
def extToCohomology (n : ℕ) :
    Ext.{u} (groupHomology (Rep.trivial k G k) n) (ModuleCat.of k N) 1 →ₗ[k]
      groupCohomology (Rep.trivial k G N) (n + 1) :=
  (dualEquiv k G N (n + 1)).symm.toLinearMap.comp
    (TauCeti.ChainComplex.extToHomology k (groupHomology.inhomogeneousChains (Rep.trivial k G k))
      (ModuleCat.of k N) (n + 1) n)

/-- **The characterization of `groupCohomology.extToCohomology`**: if the cocycle `κ` has the value
`β (∂[g])` at each tuple `g`, then the class of `β` in `Ext¹(Hₙ(G, k), N)` goes to the class
of `κ`. -/
theorem extToCohomology_extClass_comp_mk₀ (n : ℕ)
    (β : kernel (groupHomology.π (Rep.trivial k G k) n) ⟶ ModuleCat.of k N)
    (κ : cocycles (Rep.trivial k G N) (n + 1))
    (hκ : ∀ g : Fin (n + 1) → G, iCocycles (Rep.trivial k G N) (n + 1) κ g =
      β ((groupHomology.inhomogeneousChains (Rep.trivial k G k)).toBoundaries (n + 1) n
        (Finsupp.single g (1 : k)))) :
    extToCohomology k G N n
        ((TauCeti.kernelSequence_shortExact (groupHomology.π (Rep.trivial k G k) n)).extClass.comp
          (Ext.mk₀ β) (add_zero 1)) = π (Rep.trivial k G N) (n + 1) κ := by
  let X := groupHomology.inhomogeneousChains (Rep.trivial k G k)
  let D := (trivialCochainsDualIso k G N).hom
  have hφ : (X.linearYonedaObj k (ModuleCat.of k N)).iCycles (n + 1) (cyclesMap D (n + 1) κ) =
      X.toBoundaries (n + 1) n ≫ β := by
    refine (ConcreteCategory.congr_hom (cyclesMap_i D (n + 1)) κ).trans
      (ModuleCat.hom_ext (Finsupp.lhom_ext fun g (r : k) ↦ ?_))
    refine (trivialCochainsDualIso_hom_f_single (n + 1) _ g r).trans
      ((congrArg (r • ·) (hκ g)).trans ?_)
    have hr : Finsupp.single g r = r • Finsupp.single g (1 : k) := by simp
    rw [hr]
    exact ((X.toBoundaries (n + 1) n ≫ β).hom.map_smul r _).symm
  exact (LinearEquiv.symm_apply_eq _).2
    ((TauCeti.ChainComplex.extToHomology_extClass_comp_mk₀ (n + 1) n β _ hφ).trans
      (ConcreteCategory.congr_hom (homologyπ_naturality D (n + 1)) κ).symm)

/-- The map `Ext¹(Hₙ(G, k), N) ⟶ Hⁿ⁺¹(G, N)` is injective. -/
theorem extToCohomology_injective (n : ℕ) : Function.Injective (extToCohomology k G N n) :=
  (dualEquiv k G N (n + 1)).symm.injective.comp (TauCeti.ChainComplex.extToHomology_injective rfl)

/-- A class in `Hⁿ⁺¹(G, N)` evaluates to zero on `Hₙ₊₁(G, k)` exactly when it comes from
`Ext¹(Hₙ(G, k), N)`. -/
theorem exact_extToCohomology_cohomologyEvaluation (n : ℕ) :
    Function.Exact (extToCohomology k G N n) (cohomologyEvaluation k G N (n + 1)) := by
  intro x
  rw [cohomologyEvaluation_eq_kronecker]
  refine (TauCeti.ChainComplex.exact_extToHomology_kronecker.{u} rfl _).trans ?_
  exact exists_congr fun e ↦ (LinearEquiv.symm_apply_eq (dualEquiv k G N (n + 1))).symm

variable (k G N) in
/-- A `k`-linear right inverse of the evaluation. It depends on a chosen retraction of the chains
onto the cycles. -/
def cohomologyEvaluationSection (n : ℕ) :
    (groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) →ₗ[k]
      groupCohomology (Rep.trivial k G N) n :=
  (dualEquiv k G N n).symm.toLinearMap.comp
    (TauCeti.ChainComplex.kroneckerSection k
      (groupHomology.inhomogeneousChains (Rep.trivial k G k)) (ModuleCat.of k N) n)

/-- `groupCohomology.cohomologyEvaluationSection` is a right inverse of the evaluation. -/
@[simp]
theorem cohomologyEvaluation_cohomologyEvaluationSection (n : ℕ)
    (g : groupHomology (Rep.trivial k G k) n ⟶ ModuleCat.of k N) :
    cohomologyEvaluation k G N n (cohomologyEvaluationSection k G N n g) = g :=
  (cohomologyEvaluation_eq_kronecker n _).trans <|
    (congrArg _ ((dualEquiv k G N n).apply_symm_apply _)).trans
      (TauCeti.ChainComplex.kronecker_kroneckerSection n g)

/-- **The universal coefficient theorem for group cohomology**: if every `k`-module has projective
dimension at most one and `G` acts trivially on `N`, then
`0 ⟶ Ext¹(Hₙ(G, k), N) ⟶ Hⁿ⁺¹(G, N) ⟶ Hom(Hₙ₊₁(G, k), N) ⟶ 0` is exact, and the evaluation has a
`k`-linear right inverse. -/
theorem universalCoefficient_cohomology (n : ℕ) :
    Function.Injective (extToCohomology k G N n) ∧
      Function.Exact (extToCohomology k G N n) (cohomologyEvaluation k G N (n + 1)) ∧
      ∃ s : (groupHomology (Rep.trivial k G k) (n + 1) ⟶ ModuleCat.of k N) →ₗ[k]
          groupCohomology (Rep.trivial k G N) (n + 1),
        cohomologyEvaluation k G N (n + 1) ∘ₗ s = LinearMap.id :=
  ⟨extToCohomology_injective n, exact_extToCohomology_cohomologyEvaluation n,
    cohomologyEvaluationSection k G N (n + 1),
    LinearMap.ext (cohomologyEvaluation_cohomologyEvaluationSection (n + 1))⟩

/-- The hypothesis on projective dimension holds for `k = ℤ`, by instance search. -/
example (G A : Type) [Group G] [AddCommGroup A] (n : ℕ) :
    Function.Exact (extToCohomology ℤ G A n) (cohomologyEvaluation ℤ G A (n + 1)) :=
  exact_extToCohomology_cohomologyEvaluation n

end Hereditary

/-- **Divisible coefficients**: for a divisible abelian group `N` with trivial action, for example
`ℚ/ℤ`, the evaluation `Hⁿ(G, N) ⟶ Hom(Hₙ(G, ℤ), N)` is bijective in every degree. -/
theorem cohomologyEvaluation_bijective_of_isDivisibleBy {G N : Type} [Group G] [AddCommGroup N]
    [IsDivisibleBy N ℕ] (n : ℕ) : Function.Bijective (cohomologyEvaluation ℤ G N n) :=
  have := (AddCommGrpCat.injective_as_module_iff N).2 inferInstance
  cohomologyEvaluation_bijective_of_injective n

end groupCohomology
