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
import TauCeti.Algebra.Polynomial.Module.Regular
import TauCeti.CategoryTheory.ObjectProperty.Reflective
import TauCeti.RingTheory.Ideal.Operations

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
quotients `M[q]/f M[q]`. The proof has two parts.

* `M[q]^S` is Habiro-complete for every set of orders `S`
  (`TauCeti.CycloCompletionModule.isHabiroComplete`): each quotient `M[q]/f M[q]` is killed by a
  power of some `q ^ m - 1`, and the telescope that detects Habiro-completeness may be checked on
  the quotients.
* Every `q ^ m - 1` is monic, hence acts injectively on `M[q]`, and is one of the indices `f`. So it
  acts bijectively on the kernel and the cokernel of `M[q] → M[q]^{ℕ_{>0}}`, and a map with this
  property induces an isomorphism of derived Habiro completions. The same holds for
  `M[q] → M[q,q⁻¹]`, as `q` is coprime to `q ^ m - 1`.

The comparison is special to polynomial coefficients. On the module `𝔽₂` with `q` acting as `1`,
`q - 1` acts as zero, and the derived quotient by `q - 1` has cohomology in two degrees.

## Main definitions

* `TauCeti.CycloCompletionModule.polynomialIso R M`: the derived Habiro completion of `M[q]` is
  `M[q]^{ℕ_{>0}}`.
* `TauCeti.CycloCompletionModule.laurentIso R M`: the derived Habiro completion of `M[q,q⁻¹]` is
  `M[q]^{ℕ_{>0}}`.
* `TauCeti.CycloCompletionModule.homologyZeroPolynomialIso R M`,
  `TauCeti.CycloCompletionModule.homologyZeroLaurentIso R M`: the induced isomorphisms on cohomology
  in degree zero.

## Main results

* `TauCeti.CycloCompletionModule.isHabiroComplete`: `M[q]^S` is Habiro-complete.
* `TauCeti.CycloCompletionModule.derivedCompletionAtUnit_app_comp_polynomialIso_hom`,
  `TauCeti.CycloCompletionModule.derivedCompletionAtUnit_app_comp_laurentIso_hom`: the comparisons
  send the unit of the derived completion to the maps from `M[q]` and `M[q,q⁻¹]`.
* `TauCeti.CycloCompletionModule.map_toLaurent_comp_laurentIso_hom`: the two comparisons agree.
* `TauCeti.CycloCompletionModule.map_mapLinear_comp_polynomialIso_hom`,
  `TauCeti.CycloCompletionModule.map_lTensor_comp_laurentIso_hom`: naturality in `M`.
* `TauCeti.CycloCompletionModule.derivedCompletionAtUnit_app_comp_polynomialIso_hom_comp_projHom`,
  `TauCeti.CycloCompletionModule.derivedCompletionAtUnit_app_comp_laurentIso_hom_comp_projHom`:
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

namespace TauCeti.CycloCompletionModule

open PolyFamilyLimitModule

/-- The quotient `M[q]/f M[q]` by an index `f`, a product of cyclotomic polynomials, is a
Habiro-complete module. -/
theorem isHabiroComplete_quotient {R : Type*} [CommRing R] {S : Set ℕ} {M : Type*} [AddCommGroup M]
    [Module R M] (f : cycloIndex R S) : IsHabiroComplete R
      (PolynomialModule R M ⧸
        (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] (PolynomialModule R M))) :=
  .of_mem_cycloIndex_of_smul_eq_zero f.property fun y ↦ by
    induction y using Submodule.Quotient.induction_on with
    | H p =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_smul_top_iff.2 ⟨p, rfl⟩

/-- The cyclotomic completion `M[q]^S` is a Habiro-complete module, for every set of orders `S`. -/
theorem isHabiroComplete (R : Type*) [CommRing R] (S : Set ℕ) (M : Type*) [AddCommGroup M]
    [Module R M] : IsHabiroComplete R (CycloCompletionModule R S M) :=
  isHabiroComplete_iff.2 <| bijective_seqTelescope fun f ↦
    isHabiroComplete_iff.1 (isHabiroComplete_quotient f)

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]

/-! ### Morphisms of `R[q]`-modules -/

/-- The map `M[q] ⟶ M[q]^{ℕ_{>0}}` in the category of `R[q]`-modules. -/
abbrev ofHom : ModuleCat.of R[X] (PolynomialModule R M) ⟶
    ModuleCat.of R[X] (CycloCompletionModule R {n | 0 < n} M) :=
  ModuleCat.ofHom (X := PolynomialModule R M) (Y := CycloCompletionModule R {n | 0 < n} M) (of _ _)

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
  ModuleCat.ofHom (X := CycloCompletionModule R {n | 0 < n} M) (proj f)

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

/-- The completion `M[q]^{ℕ_{>0}}`, placed in degree zero, is Habiro-complete. -/
theorem derivedCompleteAt_singleFunctor_obj :
    derivedCompleteAt (xPowSubOneSubmonoid R) ((singleFunctor (ModuleCat.{u} R[X]) 0).obj
      (.of R[X] (CycloCompletionModule R {n | 0 < n} M))) := by
  rw [← habiroComplete_eq_derivedCompleteAt, habiroComplete_singleFunctor_iff]
  exact isHabiroComplete R _ M

/-- Every map from `M[q]`, placed in degree zero, to a Habiro-complete object factors uniquely
through `M[q] → M[q]^{ℕ_{>0}}`: every `q ^ m - 1`, being a product of cyclotomic polynomials, acts
bijectively on the kernel and the cokernel of this map. -/
theorem isLocal_singleFunctor_map_ofHom : (derivedCompleteAt (xPowSubOneSubmonoid R)).isLocal
    ((singleFunctor (ModuleCat.{u} R[X]) 0).map (ofHom R M)) := by
  have hle : xPowSubOneSubmonoid R ≤ cycloIndex R {n | 0 < n} :=
    (xPowSubOneSubmonoid_le_iff R).2 fun n ↦ X_pow_sub_one_mem_cycloIndex n.succ_pos
      fun _ hd ↦ Nat.pos_of_mem_divisors hd
  have hmul (f g : cycloIndex R {n | 0 < n}) :
      ∃ k : cycloIndex R {n | 0 < n}, (k : R[X]) = f * g := ⟨f * g, Submonoid.coe_mul _ f g⟩
  have hreg (f : cycloIndex R {n | 0 < n}) : IsSMulRegular (PolynomialModule R M) (f : R[X]) :=
    PolynomialModule.isSMulRegular_of_monic (monic_of_mem_cycloIndex f.property)
  refine isLocal_derivedCompleteAt_singleFunctor_map _ (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  all_goals lift s to cycloIndex R {n | 0 < n} using hle hs
  · refine ⟨fun x y h ↦ Subtype.ext (hreg s (congrArg Subtype.val h)), fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨y, hy, rfl⟩ := exists_smul_eq_of_of_eq_zero (hmul s) (hreg s) hx
    exact ⟨⟨y, hy⟩, rfl⟩
  · refine ⟨(isSMulRegular_quotient_iff_mem_of_smul_mem _ _).2 fun x hx ↦
      (smul_mem_range_of_iff (hmul s) (hreg s)).1 hx, fun x ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨n, y, rfl⟩ := exists_of_add_smul_eq s x
    refine ⟨Submodule.Quotient.mk y, (Submodule.Quotient.eq _).2 ⟨-n, ?_⟩⟩
    rw [map_neg]
    exact (sub_add_cancel_right _ _).symm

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
  ObjectProperty.isoOfIsLocal (reflectorAdjunction _) _ (isLocal_singleFunctor_map_ofHom R M)
    (derivedCompleteAt_singleFunctor_obj R M)

/-- The comparison sends the unit of the derived Habiro completion to the map
`M[q] → M[q]^{ℕ_{>0}}`. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_polynomialIso_hom :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (polynomialIso R M).hom =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (ofHom R M) :=
  ObjectProperty.unit_app_comp_isoOfIsLocal_hom _ _ _ _

/-- **Ordinary and derived completion of `M[q,q⁻¹]`.** The derived Habiro completion of the Laurent
module `M[q,q⁻¹]`, placed in degree zero, is the ordinary completion `M[q]^{ℕ_{>0}}` of the
polynomial module, placed in degree zero. -/
def laurentIso :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (R[T;T⁻¹] ⊗[R] M))) ≅
      (singleFunctor (ModuleCat.{u} R[X]) 0).obj
        (.of R[X] (CycloCompletionModule R {n | 0 < n} M)) :=
  ObjectProperty.isoOfIsLocal (reflectorAdjunction _) _
    (isLocal_singleFunctor_map_fromLaurentHom R M) (derivedCompleteAt_singleFunctor_obj R M)

/-- The comparison sends the unit of the derived Habiro completion to the Laurent map
`M[q,q⁻¹] → M[q]^{ℕ_{>0}}`. -/
@[reassoc (attr := simp)]
theorem derivedCompletionAtUnit_app_comp_laurentIso_hom :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (laurentIso R M).hom =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (fromLaurentHom R M) :=
  ObjectProperty.unit_app_comp_isoOfIsLocal_hom _ _ _ _

/-- The two comparisons agree: the map of derived Habiro completions induced by `M[q] → M[q,q⁻¹]`
corresponds to the identity of `M[q]^{ℕ_{>0}}`. In particular it is an isomorphism. -/
@[reassoc]
theorem map_toLaurent_comp_laurentIso_hom :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).map ((singleFunctor (ModuleCat.{u} R[X]) 0).map
      (ModuleCat.ofHom (PolynomialModule.toLaurent R M))) ≫ (laurentIso R M).hom =
        (polynomialIso R M).hom :=
  (ObjectProperty.map_comp_isoOfIsLocal_hom _ (isLocal_singleFunctor_map_ofHom R M) _ _ _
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
  refine ObjectProperty.map_comp_isoOfIsLocal_hom _ _ _ _ _ ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  refine congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦ ?_))
  exact (map_of φ v).trans (congrArg _ (PolynomialModule.mapLinear_apply φ v).symm)

/-- The comparison for `M[q,q⁻¹]` is natural in the module `M`. -/
@[reassoc]
theorem map_lTensor_comp_laurentIso_hom :
    (derivedCompletionAt (xPowSubOneSubmonoid R)).map ((singleFunctor (ModuleCat.{u} R[X]) 0).map
      (ModuleCat.ofHom (AlgebraTensorModule.lTensor R[X] R[T;T⁻¹] φ))) ≫ (laurentIso R M').hom =
        (laurentIso R M).hom ≫ (singleFunctor (ModuleCat.{u} R[X]) 0).map (mapHom φ) := by
  refine ObjectProperty.map_comp_isoOfIsLocal_hom _ _ _ _ _ ?_
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ map_fromLaurent φ x))

end Naturality

/-! ### Finite projections -/

section Projection

variable (f : cycloIndex R {n | 0 < n})

/-- The quotient `M[q]/f M[q]`, placed in degree zero, is Habiro-complete. -/
theorem derivedCompleteAt_singleFunctor_obj_quotient :
    derivedCompleteAt (xPowSubOneSubmonoid R) ((singleFunctor (ModuleCat.{u} R[X]) 0).obj
      (.of R[X] (PolynomialModule R M ⧸
        (Ideal.span {(f : R[X])} • ⊤ : Submodule R[X] (PolynomialModule R M))))) := by
  rw [← habiroComplete_eq_derivedCompleteAt, habiroComplete_singleFunctor_iff]
  exact isHabiroComplete_quotient f

/-- **Compatibility with the finite projections.** The comparison for `M[q]` followed by the
projection `M[q]^{ℕ_{>0}} → M[q]/f M[q]` extends the quotient map `M[q] → M[q]/f M[q]`. -/
theorem derivedCompletionAtUnit_app_comp_polynomialIso_hom_comp_projHom :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (polynomialIso R M).hom ≫
        (singleFunctor (ModuleCat.{u} R[X]) 0).map (projHom R M f) =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (ModuleCat.ofHom (Submodule.mkQ _)) := by
  rw [derivedCompletionAtUnit_app_comp_polynomialIso_hom_assoc, ← Functor.map_comp]
  exact congrArg _ (ModuleCat.hom_ext (LinearMap.ext fun v ↦ proj_of f v))

/-- **Compatibility with the finite projections.** The comparison for `M[q,q⁻¹]` followed by the
projection `M[q]^{ℕ_{>0}} → M[q]/f M[q]` extends the map `M[q,q⁻¹] → M[q]/f M[q]` obtained from the
Laurent map. -/
theorem derivedCompletionAtUnit_app_comp_laurentIso_hom_comp_projHom :
    (derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _ ≫ (laurentIso R M).hom ≫
        (singleFunctor (ModuleCat.{u} R[X]) 0).map (projHom R M f) =
      (singleFunctor (ModuleCat.{u} R[X]) 0).map (fromLaurentHom R M ≫ projHom R M f) := by
  rw [derivedCompletionAtUnit_app_comp_laurentIso_hom_assoc, ← Functor.map_comp]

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
  (derivedCompleteAt.bijective_derivedCompletionAtUnit_app_comp _
    (derivedCompleteAt_singleFunctor_obj_quotient R M f)).1
      (hg.trans (derivedCompletionAtUnit_app_comp_polynomialIso_hom_comp_projHom R M f).symm)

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
    (derivedCompleteAt_singleFunctor_obj_quotient R M f)).1
      (hg.trans (derivedCompletionAtUnit_app_comp_laurentIso_hom_comp_projHom R M f).symm)

end Projection

/-! ### Cohomology -/

/-- A module placed in degree zero has no cohomology outside degree zero. -/
private theorem isZero_homology_singleFunctor_obj (N : ModuleCat.{u} R[X]) {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} R[X]) n).obj
      ((singleFunctor (ModuleCat.{u} R[X]) 0).obj N)) := by
  obtain hn | hn := lt_or_gt_of_ne hn
  · exact isZero_of_isGE _ 0 n hn
  · exact isZero_of_isLE _ 0 n hn

/-- The derived Habiro completion of `M[q]` has no cohomology outside degree zero. -/
theorem isZero_homology_derivedCompletionAt_polynomial {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} R[X]) n).obj
      ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M))))) :=
  (isZero_homology_singleFunctor_obj R _ hn).of_iso
    ((homologyFunctor _ n).mapIso (polynomialIso R M))

/-- The cohomology of the derived Habiro completion of `M[q]` in degree zero is the ordinary
completion `M[q]^{ℕ_{>0}}`. -/
def homologyZeroPolynomialIso :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).obj
        ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
          ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (PolynomialModule R M)))) ≅
      .of R[X] (CycloCompletionModule R {n | 0 < n} M) :=
  (homologyFunctor _ 0).mapIso (polynomialIso R M) ≪≫
    (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).app _

/-- In degree zero, the comparison sends the map on cohomology induced by the unit of the derived
Habiro completion to the map `M[q] → M[q]^{ℕ_{>0}}`. -/
@[reassoc]
theorem homologyFunctor_map_unit_comp_homologyZeroPolynomialIso_hom :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).map
        ((derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _) ≫
          (homologyZeroPolynomialIso R M).hom =
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ ≫
        ofHom R M := by
  rw [homologyZeroPolynomialIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, derivedCompletionAtUnit_app_comp_polynomialIso_hom]
  exact (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.naturality
    (ofHom R M)

/-- The derived Habiro completion of `M[q,q⁻¹]` has no cohomology outside degree zero. -/
theorem isZero_homology_derivedCompletionAt_laurent {n : ℤ} (hn : n ≠ 0) :
    Limits.IsZero ((homologyFunctor (ModuleCat.{u} R[X]) n).obj
      ((derivedCompletionAt (xPowSubOneSubmonoid R)).obj
        ((singleFunctor (ModuleCat.{u} R[X]) 0).obj (.of R[X] (R[T;T⁻¹] ⊗[R] M))))) :=
  (isZero_homology_singleFunctor_obj R _ hn).of_iso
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

/-- In degree zero, the comparison sends the map on cohomology induced by the unit of the derived
Habiro completion to the Laurent map `M[q,q⁻¹] → M[q]^{ℕ_{>0}}`. -/
@[reassoc]
theorem homologyFunctor_map_unit_comp_homologyZeroLaurentIso_hom :
    (homologyFunctor (ModuleCat.{u} R[X]) 0).map
        ((derivedCompletionAtUnit (xPowSubOneSubmonoid R)).app _) ≫
          (homologyZeroLaurentIso R M).hom =
      (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.app _ ≫
        fromLaurentHom R M := by
  rw [homologyZeroLaurentIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    ← Functor.map_comp, derivedCompletionAtUnit_app_comp_laurentIso_hom]
  exact (singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R[X]) 0).hom.naturality
    (fromLaurentHom R M)

end TauCeti.CycloCompletionModule
