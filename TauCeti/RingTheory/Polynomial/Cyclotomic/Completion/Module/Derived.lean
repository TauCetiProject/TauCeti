/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Module.Laurent
public import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Polynomial.Module.Regular
import TauCeti.CategoryTheory.ObjectProperty.Reflective
import TauCeti.NumberTheory.Divisors
import TauCeti.RingTheory.QuotSMulTop

/-!
# The derived Habiro completion of a polynomial module is the ordinary one

Let `M` be a module over a commutative ring `R`. The polynomial module `M[q] = PolynomialModule R M`
and the Laurent module `M[q,q⁻¹] = R[q,q⁻¹] ⊗[R] M` have two completions along all cyclotomic
polynomials. The ordinary one is the inverse limit `M[q]^{ℕ_{>0}} = lim_f M[q]/f M[q]` over the
products `f` of cyclotomic polynomials, `TauCeti.CycloCompletionModule R {n | 0 < n} M`. The derived
one is the Habiro completion, the reflection `TauCeti.derivedCompletionAt (xPowSubOneSubmonoid R)`
of the derived category `D(R[q])` onto the Habiro-complete objects. This file proves that they
agree: the derived Habiro completions of `M[q]` and of `M[q,q⁻¹]`, placed in degree zero, are both
the module `M[q]^{ℕ_{>0}}`, placed in degree zero (`TauCeti.CycloCompletionModule.polynomialIso`,
`TauCeti.CycloCompletionModule.laurentIso`). There is no flatness or torsion-freeness assumption on
`M` or `R`.

The comparison is the one induced by the maps `M[q] → M[q]^{ℕ_{>0}}` and
`M[q,q⁻¹] → M[q]^{ℕ_{>0}}`, is natural in `M`, and is compatible with the projections to the
quotients `M[q]/f M[q]`.

The comparison for `M[q]` is a case of one for `R[q]`-modules. If every `q ^ m - 1` with `m ≥ 1`
acts injectively on an `R[q]`-module `N`, the derived Habiro completion of `N`, placed in degree
zero, is the limit `lim_f N/f N` over the products `f` of cyclotomic polynomials, placed in degree
zero (`TauCeti.PolyFamilyLimitModule.habiroIso`). The proof has two parts.

* The limit is Habiro-complete (`TauCeti.isHabiroComplete_polyFamilyLimitModule`): each quotient
  `N/f N` is killed by a power of some `q ^ m - 1`, and the telescope that detects
  Habiro-completeness may be checked on the quotients.
* Every `q ^ m - 1` acts injectively on `N` and is one of the indices `f`. So it acts bijectively on
  the kernel and the cokernel of `N → lim_f N/f N`, and a map with this property induces an
  isomorphism of derived Habiro completions.

For `N = M[q]` the hypothesis holds because `q ^ m - 1` is monic. The Laurent module `M[q,q⁻¹]` has
the same derived Habiro completion as `M[q]`, as `q` is coprime to every `q ^ m - 1`.

The injectivity hypothesis on `N` cannot be dropped. Take `R = ℚ` and
`N = ℚ[q, (q - 1)⁻¹] / ℚ[q]`. Every product `f` of cyclotomic polynomials acts surjectively on `N`,
so the quotients `N/f N` and the ordinary completion `lim_f N/f N` are zero. The derived Habiro
completion of `N` is not zero: it is the module of power series `ℚ⟦q - 1⟧`, placed in cohomological
degree `-1`.

## Main definitions

* `TauCeti.PolyFamilyLimitModule.habiroIso`: if every `q ^ m - 1` with `m ≥ 1` acts
  injectively on `N`, the derived Habiro completion of `N` is `lim_f N/f N`.
* `TauCeti.PolyFamilyLimitModule.homologyZeroHabiroIso`: the induced isomorphism on
  cohomology in degree zero.
* `TauCeti.CycloCompletionModule.polynomialIso R M`: the derived Habiro completion of `M[q]` is
  `M[q]^{ℕ_{>0}}`.
* `TauCeti.CycloCompletionModule.laurentIso R M`: the derived Habiro completion of `M[q,q⁻¹]` is
  `M[q]^{ℕ_{>0}}`.
* `TauCeti.CycloCompletionModule.homologyZeroPolynomialIso R M`,
  `TauCeti.CycloCompletionModule.homologyZeroLaurentIso R M`: the induced isomorphisms on cohomology
  in degree zero.

## Main results

For an `R[q]`-module `N` on which every `q ^ m - 1` with `m ≥ 1` acts injectively:

* `TauCeti.PolyFamilyLimitModule.derivedCompletionAtUnit_app_comp_habiroIso_hom`: the
  comparison sends the unit of the derived completion to the map `N → lim_f N/f N`.
* `TauCeti.PolyFamilyLimitModule.map_comp_habiroIso_hom`: naturality in `N`.
* `TauCeti.PolyFamilyLimitModule.derivedCompletionAtUnit_app_comp_habiroIso_hom_comp_cycloProjHom`,
  `TauCeti.PolyFamilyLimitModule.eq_habiroIso_hom_comp_cycloProjHom`: the comparison
  followed by the projection to `N/f N` extends the quotient map from `N`, and is the only map that
  does.
* `TauCeti.PolyFamilyLimitModule.isZero_homology_derivedCompletionAt_of_isSMulRegular`: the derived
  Habiro completion of `N` has no cohomology outside degree zero.

For the polynomial and Laurent modules of an `R`-module `M`:

* `TauCeti.CycloCompletionModule.isHabiroComplete`: `M[q]^S` is Habiro-complete.
* `TauCeti.CycloCompletionModule.derivedCompletionAtUnit_app_comp_polynomialIso_hom`,
  `TauCeti.CycloCompletionModule.derivedCompletionAtUnit_app_comp_laurentIso_hom`: the comparisons
  send the unit of the derived completion to the maps from `M[q]` and `M[q,q⁻¹]`.
* `TauCeti.CycloCompletionModule.map_toLaurent_comp_laurentIso_hom`: the two comparisons agree.
* `TauCeti.CycloCompletionModule.map_mapLinear_comp_polynomialIso_hom`,
  `TauCeti.CycloCompletionModule.map_lTensor_comp_laurentIso_hom`: naturality in `M`.
* `TauCeti.CycloCompletionModule.derivedCompletionAtUnit_app_comp_polynomialIso_hom_comp_projHom`:
  compatibility with the projections to `M[q]/f M[q]`.
* `TauCeti.CycloCompletionModule.eq_polynomialIso_hom_comp_projHom`,
  `TauCeti.CycloCompletionModule.eq_laurentIso_hom_comp_projHom`: the comparisons followed by these
  projections are determined by their composites with the unit.
* `TauCeti.CycloCompletionModule.isZero_homology_derivedCompletionAt_polynomial`,
  `TauCeti.CycloCompletionModule.isZero_homology_derivedCompletionAt_laurent`: the derived Habiro
  completions of `M[q]` and `M[q,q⁻¹]` have no cohomology outside degree zero.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, Lemma
  B.2(c).
* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. RIMS Kyoto Univ. 40 (2004), §7.1,
  Proposition 7.1, and §7.3.
-/

public section

noncomputable section

open CategoryTheory DerivedCategory LaurentPolynomial Polynomial TensorProduct

universe w u

namespace TauCeti

/-! ### The comparison for `R[q]`-modules -/

namespace PolyFamilyLimitModule

variable {R : Type u} [CommRing R]

/-- The map `N ⟶ lim_f N/f N` into the limit over the products `f` of cyclotomic polynomials, in the
category of `R[q]`-modules. -/
abbrev cycloOfHom (R : Type u) [CommRing R] (N : Type u) [AddCommGroup N] [Module R[X] N] :
    ModuleCat.of R[X] N ⟶ ModuleCat.of R[X]
      (PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N) :=
  ModuleCat.ofHom (X := N)
    (Y := PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N) (of _ N)

/-- The projection `lim_f N/f N ⟶ N/f N` from the limit over the products `f` of cyclotomic
polynomials, in the category of `R[q]`-modules. -/
abbrev cycloProjHom (N : Type u) [AddCommGroup N] [Module R[X] N] (f : cycloIndex R {n | 0 < n}) :
    ModuleCat.of R[X] (PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N) ⟶
      ModuleCat.of R[X] (N ⧸ (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] N)) :=
  ModuleCat.ofHom
    (X := PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N) (proj f)

/-- The map `lim_f N/f N ⟶ lim_f N'/f N'` induced by an `R[q]`-linear map `ψ : N → N'`, in the
category of `R[q]`-modules. -/
abbrev cycloMapHom {N N' : Type u} [AddCommGroup N] [Module R[X] N] [AddCommGroup N']
    [Module R[X] N'] (ψ : N →ₗ[R[X]] N') :
    ModuleCat.of R[X] (PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N) ⟶
      ModuleCat.of R[X]
        (PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N') :=
  ModuleCat.ofHom (X := PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N)
    (Y := PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N')
    ((map _ ψ).restrictScalars R[X])

variable [HasDerivedCategory.{w} (ModuleCat.{u} R[X])]
  {N : Type u} [AddCommGroup N] [Module R[X] N]

/-- If every `q ^ m - 1` with `m ≥ 1` acts injectively on `N`, every map from `N`, placed in degree
zero, to a Habiro-complete object factors uniquely through the map from `N` to the limit of the
quotients `N/f N` over the products `f` of cyclotomic polynomials. -/
theorem isLocal_singleFunctor_map_cycloOfHom
    (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) :
    (derivedCompleteAt (xPowSubOneSubmonoid R)).isLocal
      ((singleFunctor (ModuleCat.{u} R[X]) 0).map (cycloOfHom R N)) := by
  -- Every product of polynomials `q ^ m - 1` is a product of cyclotomic polynomials and acts
  -- injectively on `N`, so it acts bijectively on the kernel and the cokernel of the map.
  have hle : xPowSubOneSubmonoid R ≤ cycloIndex R {n | 0 < n} :=
    (xPowSubOneSubmonoid_le_iff R).2 fun n ↦ X_pow_sub_one_mem_cycloIndex n.succ_pos
      (Nat.coe_divisors_subset_setOf_pos _)
  have hreg {s : R[X]} (hs : s ∈ xPowSubOneSubmonoid R) : IsSMulRegular N s := by
    rw [xPowSubOneSubmonoid_def] at hs
    induction hs using Submonoid.closure_induction with
    | mem _ h => obtain ⟨n, rfl⟩ := h; exact hN _ n.succ_pos
    | one => exact .one N
    | mul _ _ _ _ h h' => exact h.mul h'
  have hmul (f g : cycloIndex R {n | 0 < n}) :
      ∃ k : cycloIndex R {n | 0 < n}, (k : R[X]) = f * g := ⟨f * g, Submonoid.coe_mul _ f g⟩
  have hdvd (f g : cycloIndex R {n | 0 < n}) :
      ∃ k : cycloIndex R {n | 0 < n}, (f * g : R[X]) ∣ k := (hmul f g).imp fun _ h ↦ h.symm.dvd
  refine isLocal_derivedCompleteAt_singleFunctor_map _ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  all_goals
    have hs' := hreg hs
    lift s to cycloIndex R {n | 0 < n} using hle hs
  · refine ⟨IsSMulRegular.submodule _ _ hs', fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := exists_smul_eq_of_of_eq_zero (hdvd s) hs' hx
    exact ⟨⟨y, hy⟩, rfl⟩
  · refine ⟨isSMulRegular_quotient_range_of_injective_quotSMulTop_map
      (isSMulRegular_of_isSMulRegular (hdvd s) hs') (injective_quotSMulTop_map_of s),
      Submodule.surjective_smul_quotient_iff_sup_smul_top_eq_top.2 (eq_top_iff.2 fun x _ ↦ ?_)⟩
    obtain ⟨n, y, rfl⟩ := exists_of_add_smul_eq (hmul s) hs' x
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ n)
      (Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)

/-- **Ordinary and derived completion of an `R[q]`-module.** If every `q ^ m - 1` with `m ≥ 1` acts
injectively on `N`, the derived Habiro completion of `N`, placed in degree zero, is the limit of the
quotients `N/f N` over the products `f` of cyclotomic polynomials, placed in degree zero. -/
def habiroIso (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] N)) ≅
      (singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X]
        (PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N)) :=
  Adjunction.isoOfIsLocal (reflectorAdjunction _) _ (isLocal_singleFunctor_map_cycloOfHom hN)
    ((isHabiroComplete_polyFamilyLimitModule
      (fun f ↦ f.property) N).derivedCompleteAt_singleFunctor_obj 0)

/-- The comparison sends the unit of the derived Habiro completion to the map `N → lim_f N/f N`. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_habiroIso_hom
    (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (habiroIso hN).hom =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (cycloOfHom R N) :=
  Adjunction.unit_app_comp_isoOfIsLocal_hom _ _ _ _

/-- The comparison is natural in the `R[q]`-module `N`. -/
@[reassoc]
theorem map_comp_habiroIso_hom {N' : Type u} [AddCommGroup N'] [Module R[X] N']
    (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X]))
    (hN' : ∀ m, 0 < m → IsSMulRegular N' (X ^ m - 1 : R[X])) (ψ : N →ₗ[R[X]] N') :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).map ((singleFunctor (ModuleCat.{u} R[X]) 0).map
      (ModuleCat.ofHom ψ)) ≫ (habiroIso hN').hom =
        (habiroIso hN).hom ≫
          (singleFunctor (ModuleCat.{u} R[X]) 0).map (cycloMapHom ψ) := by
  refine Adjunction.map_comp_isoOfIsLocal_hom _ _ _ _ _ ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun n ↦ map_of ψ n))

/-- **Compatibility with the finite projections.** The comparison followed by the projection
`lim_f N/f N → N/f N` extends the quotient map `N → N/f N`. -/
theorem derivedCompletionAtUnit_app_comp_habiroIso_hom_comp_cycloProjHom
    (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) (f : cycloIndex R {n | 0 < n}) :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (habiroIso hN).hom ≫
        (singleFunctor (ModuleCat.{u} R[X]) 0).map (cycloProjHom N f) =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (ModuleCat.ofHom (Submodule.mkQ _)) := by
  rw [derivedCompletionAtUnit_app_comp_habiroIso_hom_assoc, ← Functor.map_comp]
  exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun n ↦ proj_of f n))

/-- **Uniqueness of the finite projections.** Any map on the derived Habiro completion of `N` that
extends the quotient map `N → N/f N` equals the comparison followed by the projection
`lim_f N/f N → N/f N`. -/
theorem eq_habiroIso_hom_comp_cycloProjHom
    (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) (f : cycloIndex R {n | 0 < n})
    {g : (derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] N)) ⟶
      (singleFunctor (ModuleCat.{u} R[X]) 0).obj
        (.of R[X] (N ⧸ (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] N)))}
    (hg : (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ g =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (ModuleCat.ofHom (Submodule.mkQ _))) :
    g = (habiroIso hN).hom ≫
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (cycloProjHom N f) :=
  (derivedCompleteAt.bijective_derivedCompletionAtUnit_app_comp _
    ((isHabiroComplete_quotient_of_mem_cycloIndex
      f.property N).derivedCompleteAt_singleFunctor_obj 0)).1
        (hg.trans (derivedCompletionAtUnit_app_comp_habiroIso_hom_comp_cycloProjHom
          hN f).symm)

/-- If every `q ^ m - 1` with `m ≥ 1` acts injectively on `N`, the derived Habiro completion of `N`
has no cohomology outside degree zero. -/
theorem isZero_homology_derivedCompletionAt_of_isSMulRegular
    (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} R[X]) n).obj
      ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] N)))) :=
  (isZero_homologyFunctor_obj_singleFunctor_obj _ hn).of_iso
    ((homologyFunctor _ n).mapIso (habiroIso hN))

/-- If every `q ^ m - 1` with `m ≥ 1` acts injectively on `N`, the cohomology of the derived Habiro
completion of `N` in degree zero is the limit of the quotients `N/f N` over the products `f` of
cyclotomic polynomials. -/
def homologyZeroHabiroIso (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).obj
        ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
          ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] N))) ≅
      .of R[X] (PolyFamilyLimitModule (fun f : cycloIndex R {n | 0 < n} ↦ (f : R[X])) N) :=
  (homologyFunctor _ 0).mapIso (habiroIso hN) ≪≫
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).app _

/-- The identification of the degree-zero cohomology of the derived Habiro completion of `N` is the
map on cohomology induced by the comparison `habiroIso`. -/
theorem homologyZeroHabiroIso_hom (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) :
    (homologyZeroHabiroIso hN).hom =
      (homologyFunctor (ModuleCat.{u} R[X]) 0).map (habiroIso hN).hom ≫
        (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ := by
  rw [homologyZeroHabiroIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]

/-- In degree zero, the comparison sends the map on cohomology induced by the unit of the derived
Habiro completion to the map `N → lim_f N/f N`. -/
@[reassoc]
theorem homologyFunctor_map_unit_comp_homologyZeroHabiroIso_hom
    (hN : ∀ m, 0 < m → IsSMulRegular N (X ^ m - 1 : R[X])) :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).map
        ((derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _) ≫ (homologyZeroHabiroIso hN).hom =
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ ≫
        cycloOfHom R N := by
  rw [homologyZeroHabiroIso_hom, ← Category.assoc, ← Functor.map_comp,
    derivedCompletionAtUnit_app_comp_habiroIso_hom]
  exact (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.naturality
    (cycloOfHom R N)

end PolyFamilyLimitModule

/-! ### Polynomial coefficient modules -/

namespace CycloCompletionModule

open PolyFamilyLimitModule

/-- The cyclotomic completion `M[q]^S` is a Habiro-complete module, for every set of orders `S`. -/
theorem isHabiroComplete (R : Type*) [CommRing R] (S : Set ℕ) (M : Type*) [AddCommGroup M]
    [Module R M] : IsHabiroComplete R (CycloCompletionModule R S M) :=
  isHabiroComplete_polyFamilyLimitModule (fun f : cycloIndex R S ↦ f.property) _

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-! ### Morphisms of `R[q]`-modules -/

/-- The map `M[q] ⟶ M[q]^{ℕ_{>0}}` in the category of `R[q]`-modules. -/
abbrev ofHom : ModuleCat.of R[X] (PolynomialModule R M) ⟶
    ModuleCat.of R[X] (CycloCompletionModule R {n | 0 < n} M) :=
  cycloOfHom R (PolynomialModule R M)

/-- The Laurent map `M[q,q⁻¹] ⟶ M[q]^{ℕ_{>0}}` in the category of `R[q]`-modules. -/
abbrev fromLaurentHom : ModuleCat.of R[X] (R[T;T⁻¹] ⊗[R] M) ⟶
    ModuleCat.of R[X] (CycloCompletionModule R {n | 0 < n} M) :=
  ModuleCat.ofHom (X := R[T;T⁻¹] ⊗[R] M) (Y := CycloCompletionModule R {n | 0 < n} M)
    (fromLaurent R {n | 0 < n} M)

/-- The projection `M[q]^{ℕ_{>0}} ⟶ M[q]/f M[q]` in the category of `R[q]`-modules. -/
abbrev projHom (f : cycloIndex R {n | 0 < n}) :
    ModuleCat.of R[X] (CycloCompletionModule R {n | 0 < n} M) ⟶ ModuleCat.of R[X]
      (PolynomialModule R M ⧸
        (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] (PolynomialModule R M))) :=
  cycloProjHom (PolynomialModule R M) f

variable {R M} in
/-- The map `M[q]^{ℕ_{>0}} ⟶ M'[q]^{ℕ_{>0}}` induced by an `R`-linear map `φ : M → M'`, in the
category of `R[q]`-modules. -/
abbrev mapHom {M' : Type u} [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M') :
    ModuleCat.of R[X] (CycloCompletionModule R {n | 0 < n} M) ⟶
      ModuleCat.of R[X] (CycloCompletionModule R {n | 0 < n} M') :=
  ModuleCat.ofHom (X := CycloCompletionModule R {n | 0 < n} M)
    (Y := CycloCompletionModule R {n | 0 < n} M') ((map φ).restrictScalars R[X])

/-- The Laurent map extends the map from `M[q]`. -/
@[reassoc (attr := simp)]
theorem toLaurent_comp_fromLaurentHom :
    ModuleCat.ofHom (PolynomialModule.toLaurent R M) ≫ fromLaurentHom R M = ofHom R M :=
  ModuleCat.hom_ext (LinearMap.ext fun v ↦ fromLaurent_toLaurent v)

/-! ### The comparison -/

variable [HasDerivedCategory.{w} (ModuleCat.{u} R[X])]

/-- Every map from `M[q]`, placed in degree zero, to a Habiro-complete object factors uniquely
through `M[q] → M[q]^{ℕ_{>0}}`. -/
theorem isLocal_singleFunctor_map_ofHom : (derivedCompleteAt (xPowSubOneSubmonoid R)).isLocal
    ((singleFunctor (ModuleCat.{u} R[X]) 0).map (ofHom R M)) :=
  isLocal_singleFunctor_map_cycloOfHom fun _ ↦ PolynomialModule.isSMulRegular_X_pow_sub_one

/-- Every map from `M[q,q⁻¹]`, placed in degree zero, to a Habiro-complete object factors uniquely
through the Laurent map `M[q,q⁻¹] → M[q]^{ℕ_{>0}}`. -/
theorem isLocal_singleFunctor_map_fromLaurentHom :
    (derivedCompleteAt (xPowSubOneSubmonoid R)).isLocal
      ((singleFunctor (ModuleCat.{u} R[X]) 0).map (fromLaurentHom R M)) := by
  have : IsLocalizedModule (.powers (X : R[X]))
      (ModuleCat.ofHom (PolynomialModule.toLaurent R M)).hom :=
    inferInstanceAs (IsLocalizedModule _ (PolynomialModule.toLaurent R M))
  refine (derivedCompleteAt (xPowSubOneSubmonoid R)).isLocal.of_precomp _ _
    (isLocal_singleFunctor_map_of_isLocalizedModule_powers_X
      (ModuleCat.ofHom (PolynomialModule.toLaurent R M))) ?_
  rw [← Functor.map_comp, toLaurent_comp_fromLaurentHom]
  exact isLocal_singleFunctor_map_ofHom R M

/-- **Ordinary and derived completion of `M[q]`.** The derived Habiro completion of the polynomial
module `M[q]`, placed in degree zero, is the ordinary completion `M[q]^{ℕ_{>0}}`, placed in degree
zero. -/
def polynomialIso :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M))) ≅
      (singleFunctor (ModuleCat.{u} R[X]) 0).obj
        (.of R[X] (CycloCompletionModule R {n | 0 < n} M)) :=
  habiroIso fun _ ↦ PolynomialModule.isSMulRegular_X_pow_sub_one

/-- The comparison sends the unit of the derived Habiro completion to the map
`M[q] → M[q]^{ℕ_{>0}}`. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_polynomialIso_hom :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (polynomialIso R M).hom =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (ofHom R M) :=
  derivedCompletionAtUnit_app_comp_habiroIso_hom _

/-- **Ordinary and derived completion of `M[q,q⁻¹]`.** The derived Habiro completion of the Laurent
module `M[q,q⁻¹]`, placed in degree zero, is the ordinary completion `M[q]^{ℕ_{>0}}` of the
polynomial module, placed in degree zero. -/
def laurentIso :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (R[T;T⁻¹] ⊗[R] M))) ≅
      (singleFunctor (ModuleCat.{u} R[X]) 0).obj
        (.of R[X] (CycloCompletionModule R {n | 0 < n} M)) :=
  Adjunction.isoOfIsLocal (reflectorAdjunction _) _
    (isLocal_singleFunctor_map_fromLaurentHom R M)
    ((isHabiroComplete R _ M).derivedCompleteAt_singleFunctor_obj 0)

/-- The comparison sends the unit of the derived Habiro completion to the Laurent map
`M[q,q⁻¹] → M[q]^{ℕ_{>0}}`. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_laurentIso_hom :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (laurentIso R M).hom =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (fromLaurentHom R M) :=
  Adjunction.unit_app_comp_isoOfIsLocal_hom _ _ _ _

/-- The two comparisons agree: the map of derived Habiro completions induced by `M[q] → M[q,q⁻¹]`
corresponds to the identity of `M[q]^{ℕ_{>0}}`. In particular it is an isomorphism. -/
@[reassoc]
theorem map_toLaurent_comp_laurentIso_hom :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).map ((singleFunctor (ModuleCat.{u} R[X]) 0).map
      (ModuleCat.ofHom (PolynomialModule.toLaurent R M))) ≫ (laurentIso R M).hom =
        (polynomialIso R M).hom :=
  (Adjunction.map_comp_isoOfIsLocal_hom _ (isLocal_singleFunctor_map_ofHom R M) _ _ _
    (by rw [Category.comp_id, ← Functor.map_comp, toLaurent_comp_fromLaurentHom])).trans
      (Category.comp_id _)

section Naturality

variable {R M} {M' : Type u} [AddCommGroup M'] [Module R M'] (φ : M →ₗ[R] M')

/-- The comparison for `M[q]` is natural in the module `M`. -/
@[reassoc]
theorem map_mapLinear_comp_polynomialIso_hom :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).map ((singleFunctor (ModuleCat.{u} R[X]) 0).map
      (ModuleCat.ofHom (PolynomialModule.mapLinear φ))) ≫ (polynomialIso R M').hom =
        (polynomialIso R M).hom ≫ (singleFunctor (ModuleCat.{u} R[X]) 0).map (mapHom φ) := by
  rw [mapHom, map_def]
  exact map_comp_habiroIso_hom _ _ _

/-- The comparison for `M[q,q⁻¹]` is natural in the module `M`. -/
@[reassoc]
theorem map_lTensor_comp_laurentIso_hom :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).map ((singleFunctor (ModuleCat.{u} R[X]) 0).map
      (ModuleCat.ofHom (AlgebraTensorModule.lTensor R[X] R[T;T⁻¹] φ))) ≫ (laurentIso R M').hom =
        (laurentIso R M).hom ≫ (singleFunctor (ModuleCat.{u} R[X]) 0).map (mapHom φ) := by
  refine Adjunction.map_comp_isoOfIsLocal_hom _ _ _ _ _ ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  simp

end Naturality

/-! ### Finite projections -/

section Projection

variable (f : cycloIndex R {n | 0 < n})

/-- **Compatibility with the finite projections.** The comparison for `M[q]` followed by the
projection `M[q]^{ℕ_{>0}} → M[q]/f M[q]` extends the quotient map `M[q] → M[q]/f M[q]`. -/
theorem derivedCompletionAtUnit_app_comp_polynomialIso_hom_comp_projHom :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (polynomialIso R M).hom ≫
        (singleFunctor (ModuleCat.{u} R[X]) 0).map (projHom R M f) =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (ModuleCat.ofHom (Submodule.mkQ _)) :=
  derivedCompletionAtUnit_app_comp_habiroIso_hom_comp_cycloProjHom _ f

/-- **Uniqueness of the finite projections.** Any map on the derived Habiro completion of `M[q]`
that extends the quotient map `M[q] → M[q]/f M[q]` equals the comparison followed by the projection
`M[q]^{ℕ_{>0}} → M[q]/f M[q]`. -/
theorem eq_polynomialIso_hom_comp_projHom
    {g : (derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M))) ⟶
      (singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M ⧸
        (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] (PolynomialModule R M))))}
    (hg : (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ g =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (ModuleCat.ofHom (Submodule.mkQ _))) :
    g = (polynomialIso R M).hom ≫ (singleFunctor (ModuleCat.{u} R[X]) 0).map (projHom R M f) :=
  eq_habiroIso_hom_comp_cycloProjHom _ f hg

/-- **Uniqueness of the finite projections.** Any map on the derived Habiro completion of
`M[q,q⁻¹]` that extends the map `M[q,q⁻¹] → M[q]/f M[q]` obtained from the Laurent map equals the
comparison followed by the projection `M[q]^{ℕ_{>0}} → M[q]/f M[q]`. -/
theorem eq_laurentIso_hom_comp_projHom
    {g : (derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (R[T;T⁻¹] ⊗[R] M))) ⟶
      (singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M ⧸
        (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] (PolynomialModule R M))))}
    (hg : (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ g =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (fromLaurentHom R M ≫ projHom R M f)) :
    g = (laurentIso R M).hom ≫ (singleFunctor (ModuleCat.{u} R[X]) 0).map (projHom R M f) :=
  (derivedCompleteAt.bijective_derivedCompletionAtUnit_app_comp _
    ((isHabiroComplete_quotient_of_mem_cycloIndex
      f.property _).derivedCompleteAt_singleFunctor_obj 0)).1 (hg.trans (by simp))

end Projection

/-! ### Cohomology -/

/-- The derived Habiro completion of `M[q]` has no cohomology outside degree zero. -/
theorem isZero_homology_derivedCompletionAt_polynomial {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} R[X]) n).obj
      ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M))))) :=
  isZero_homology_derivedCompletionAt_of_isSMulRegular
    (fun _ ↦ PolynomialModule.isSMulRegular_X_pow_sub_one) hn

/-- The cohomology of the derived Habiro completion of `M[q]` in degree zero is the ordinary
completion `M[q]^{ℕ_{>0}}`. -/
def homologyZeroPolynomialIso :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).obj
        ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
          ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M)))) ≅
      .of R[X] (CycloCompletionModule R {n | 0 < n} M) :=
  homologyZeroHabiroIso fun _ ↦ PolynomialModule.isSMulRegular_X_pow_sub_one

/-- The identification of the degree-zero cohomology of the derived Habiro completion of `M[q]`
is the map on cohomology induced by the comparison `polynomialIso`. -/
theorem homologyZeroPolynomialIso_hom :
    (homologyZeroPolynomialIso R M).hom =
      (homologyFunctor (ModuleCat.{u} R[X]) 0).map (polynomialIso R M).hom ≫
        (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ :=
  homologyZeroHabiroIso_hom _

/-- In degree zero, the comparison sends the map on cohomology induced by the unit of the derived
Habiro completion to the map `M[q] → M[q]^{ℕ_{>0}}`. -/
@[reassoc]
theorem homologyFunctor_map_unit_comp_homologyZeroPolynomialIso_hom :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).map
        ((derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _) ≫
          (homologyZeroPolynomialIso R M).hom =
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ ≫
        ofHom R M :=
  homologyFunctor_map_unit_comp_homologyZeroHabiroIso_hom _

/-- The derived Habiro completion of `M[q,q⁻¹]` has no cohomology outside degree zero. -/
theorem isZero_homology_derivedCompletionAt_laurent {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} R[X]) n).obj
      ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (R[T;T⁻¹] ⊗[R] M))))) :=
  (isZero_homologyFunctor_obj_singleFunctor_obj _ hn).of_iso
    ((homologyFunctor _ n).mapIso (laurentIso R M))

/-- The cohomology of the derived Habiro completion of `M[q,q⁻¹]` in degree zero is the ordinary
completion `M[q]^{ℕ_{>0}}`. -/
def homologyZeroLaurentIso :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).obj
        ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
          ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (R[T;T⁻¹] ⊗[R] M)))) ≅
      .of R[X] (CycloCompletionModule R {n | 0 < n} M) :=
  (homologyFunctor _ 0).mapIso (laurentIso R M) ≪≫
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).app _

/-- The identification of the degree-zero cohomology of the derived Habiro completion of `M[q,q⁻¹]`
is the map on cohomology induced by the comparison `laurentIso`. -/
theorem homologyZeroLaurentIso_hom :
    (homologyZeroLaurentIso R M).hom =
      (homologyFunctor (ModuleCat.{u} R[X]) 0).map (laurentIso R M).hom ≫
        (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ := by
  rw [homologyZeroLaurentIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]

/-- In degree zero, the comparison sends the map on cohomology induced by the unit of the derived
Habiro completion to the Laurent map `M[q,q⁻¹] → M[q]^{ℕ_{>0}}`. -/
@[reassoc]
theorem homologyFunctor_map_unit_comp_homologyZeroLaurentIso_hom :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).map
        ((derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _) ≫
          (homologyZeroLaurentIso R M).hom =
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ ≫
        fromLaurentHom R M := by
  rw [homologyZeroLaurentIso_hom, ← Category.assoc, ← Functor.map_comp,
    derivedCompletionAtUnit_app_comp_laurentIso_hom]
  exact (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.naturality
    (fromLaurentHom R M)

end CycloCompletionModule

end TauCeti
