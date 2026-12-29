/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RingTheory.KoszulComplex.CochainComplex
import Mathlib.CategoryTheory.Linear.Basic
import TauCeti.Algebra.MonoidAlgebra.RelationModule.Basic
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.RepresentationTheory.Homological.Augmentation.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.Homological.Resolution
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Rep.OfModuleMonoidAlgebra
import TauCeti.RingTheory.KoszulComplex.Basis
import TauCeti.RingTheory.KoszulComplex.FreeAbelian
import TauCeti.RingTheory.KoszulComplex.Resolution

/-!
# Group cohomology of a free abelian group of finite rank

Let `G` be a commutative group, written multiplicatively, with a finite `ℤ`-basis `γ`, and let `A`
be a `k`-linear representation of `G`. The operators `ρ(γ i) - 1` on `A` commute, and the group
cohomology of `G` with coefficients in `A` is the cohomology of their Koszul complex
`K_A(γ₁ - 1, …, γ_d - 1)` (`TauCeti.koszulCochainComplex`):

`Hⁿ(G, A) ≅ Hⁿ(K_A(γ₁ - 1, …, γ_d - 1))`.

The Koszul complex of the family `γ i - 1` in the group algebra `k[G]` is a projective resolution
of the trivial module `k`. A `G`-equivariant map from `⋀ⁿ k[G]^d` to `A` is determined by its values
on the exterior monomials `e_J` with `#J = n`, which are the coefficients of a Koszul cochain. The
isomorphism is therefore induced by a quasi-isomorphism from the Koszul complex, in nonnegative
degrees, to the inhomogeneous cochains. In rank one this is the computation of
`TauCeti.RepresentationTheory.Homological.GroupCohomology.InfiniteCyclic`.

## Main definitions

* `Rep.koszulToInhomogeneousCochains`: the cochain map from `K_A(γ₁ - 1, …, γ_d - 1)`, in
  nonnegative degrees, to the inhomogeneous cochains of `G` with values in `A`.
* `Rep.groupCohomologyIsoKoszul`: for a finite `ℤ`-basis `γ` of `G`, the isomorphism
  `Hⁿ(G, A) ≅ Hⁿ(K_A(γ₁ - 1, …, γ_d - 1))`.

## Main results

* `Rep.quasiIso_koszulToInhomogeneousCochains`: this cochain map is a quasi-isomorphism.
* `Rep.koszulToInhomogeneousCochains_naturality`: it is natural in `A`.
* `Rep.koszulToInhomogeneousCochains_f_zero_apply`: in degree zero the map sends a cochain with
  invariant coefficient to that constant cochain.
* `Rep.homologyMap_koszulToInhomogeneousCochains`: on cohomology it is the inverse of
  `Rep.groupCohomologyIsoKoszul`, up to the reindexing from `ℕ` to `ℤ`.
* `Rep.groupCohomologyIsoKoszul_hom_naturality`: the isomorphism on cohomology is natural in `A`.
* `Rep.isZero_groupCohomology_of_card_lt`: if `G` has a `ℤ`-basis with `d` elements, then
  `Hⁿ(G, A) = 0` for `n > d`.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128
  (2018), arXiv:1602.03148, Lemma 7.3.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Section 6, for the cohomology of free abelian groups.
-/

public section

noncomputable section

universe u v

open CategoryTheory Limits TauCeti ComplexShape

open scoped MonoidAlgebra

namespace Rep

section Comparison

variable {ι : Type v} {k G : Type (max u v)} [CommRing k] [CommGroup G]

variable [Fintype ι] (b : Module.Basis ι ℤ (Additive G))

variable (k) in
/-- The functional `eᵢ ↦ b i - 1` on `k[G]^ι`. -/
private def koszulFunctional : Module.Dual k[G] (ι → k[G]) :=
  Fintype.linearCombination k[G] fun i ↦ MonoidAlgebra.single (b i).toMul (1 : k) - 1

/-- The Koszul functional sends the `i`-th coordinate vector to `b i - 1`. -/
private theorem koszulFunctional_apply (i : ι) :
    koszulFunctional.{u, v} k b (Pi.basisFun k[G] ι i) =
      MonoidAlgebra.single (b i).toMul (1 : k) - 1 := by
  classical
  rw [koszulFunctional, Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]

/-- The image of the Koszul functional is the augmentation ideal. -/
private theorem exact_koszulFunctional_augmentationToTrivial :
    Function.Exact (koszulFunctional.{u, v} k b) (Representation.augmentationToTrivial k G) := by
  rw [LinearMap.exact_iff, Representation.ker_augmentationToTrivial,
    ← MonoidAlgebra.range_linearCombination_eq_ker_augmentation
      b.subgroupClosure_range_toMul_eq_top, koszulFunctional]

/-- The Koszul resolution of the trivial module for a functional on a projective module
with basis `β`. Its values on the basis are `b i - 1` and its image is the augmentation ideal. -/
private def koszulModuleResolutionOfBasis {M : Type (max u v)} [AddCommGroup M]
    [Module k[G] M] [Module.Projective k[G] M] (β : Module.Basis ι k[G] M)
    (φ : Module.Dual k[G] M)
    (hφ : ∀ i, φ (β i) = MonoidAlgebra.single (b i).toMul (1 : k) - 1)
    (hex : Function.Exact φ (Representation.augmentationToTrivial k G)) :
    ProjectiveResolution (toModuleMonoidAlgebra.obj (trivial k G k)) :=
  koszulComplex.projectiveResolution (φ := φ) (Representation.augmentationToTrivial k G)
    (Representation.augmentationToTrivial_surjective k G) hex
    fun n ↦ (koszulComplex.exactAt_succ_iff φ n).mpr
      (b.exact_koszulDifferential_single_sub_one k β φ hφ n)

variable (k) in
/-- The Koszul resolution of the trivial module over the group algebra. -/
private def koszulModuleResolution :
    ProjectiveResolution (toModuleMonoidAlgebra.obj (trivial k G k)) :=
  koszulModuleResolutionOfBasis.{u, v} b (Pi.basisFun k[G] ι) (koszulFunctional.{u, v} k b)
    (koszulFunctional_apply.{u, v} b) (exact_koszulFunctional_augmentationToTrivial.{u, v} b)

variable [LinearOrder ι] (A : Rep.{max u v} k G)

omit [Fintype ι] in
/-- The Koszul differential of `k[G]^ι` on an exterior monomial, evaluated by a `k[G]`-linear map to
the module of `A`. -/
private theorem asModuleEquiv_koszulDifferential_basis [Finite ι] {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module k[G] M]
    (β : Module.Basis ι k[G] M) (φ : Module.Dual k[G] M)
    (hφ : ∀ i, φ (β i) = MonoidAlgebra.single (b i).toMul (1 : k) - 1)
    (g : ⋀[k[G]]^n M →ₗ[k[G]] A.ρ.asModule) (s : Set.powersetCard ι (n + 1)) :
    A.ρ.asModuleEquiv (g (koszulDifferential φ n
        (β.exteriorPower (n + 1) s))) =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm fun t ↦
          A.ρ.asModuleEquiv (g (β.exteriorPower n t))).val s.val := by
  let := Fintype.ofFinite ι
  rw [β.koszulDifferential_eq_sum, map_sum, map_sum,
    koszulCochainDifferential_apply, ← Finset.sum_subset (Finset.subset_univ s.val)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [β.koszulDifferential_coord_exteriorPower_basis_of_mem hj,
      ← Set.powersetCard.val_eraseOfMem s hj, koszulCochainsEquiv_symm_apply_coe, hφ j]
    rw [map_smul, Representation.asModuleEquiv_map_smul, map_sub, map_one,
      Representation.asAlgebraHom_single_one]
    simp only [Units.smul_def, map_zsmul]
  · intro j _ hj
    have hz := β.koszulDifferential_coord_exteriorPower_basis_of_notMem
      (s := s) hj
    have hzero : φ (β j) • koszulDifferential (β.coord j) n
        (β.exteriorPower (n + 1) s) = (0 : ⋀[k[G]]^n M) :=
      (congrArg (fun x : ⋀[k[G]]^n M ↦ φ (β j) • x) hz).trans (smul_zero _)
    rw [hzero]
    exact (congrArg A.ρ.asModuleEquiv (map_zero g)).trans (map_zero _)

variable (k) in
/-- The exterior monomials in a term of the module resolution. -/
private def exteriorBasis (n : ℕ) :
    Module.Basis (Set.powersetCard ι n) k[G]
      ((koszulModuleResolution.{u, v} k b).complex.X n) :=
  by
    -- Unfold the resolution term to the exterior power by definitional equality.
    change Module.Basis (Set.powersetCard ι n) k[G] (⋀[k[G]]^n (ι → k[G]))
    exact (Pi.basisFun k[G] ι).exteriorPower n

/-- The differential of the module resolution acts on exterior monomials by the Koszul formula. -/
private theorem exteriorBasis_d (n : ℕ)
    (g : (koszulModuleResolution.{u, v} k b).complex.X n →ₗ[k[G]] A.ρ.asModule)
    (s : Set.powersetCard ι (n + 1)) :
    A.ρ.asModuleEquiv (g ((koszulModuleResolution.{u, v} k b).complex.d (n + 1) n
        (exteriorBasis.{u, v} k b (n + 1) s))) =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm fun t ↦
          A.ρ.asModuleEquiv (g (exteriorBasis.{u, v} k b n t))).val s.val := by
  -- Both the source of g and the differential are definitionally those of the Koszul complex.
  change ⋀[k[G]]^n (ι → k[G]) →ₗ[k[G]] A.ρ.asModule at g
  -- The basis also unfolds to the exterior monomials by definition.
  change A.ρ.asModuleEquiv (g ((koszulComplex (koszulFunctional.{u, v} k b)).d (n + 1) n
    ((Pi.basisFun k[G] ι).exteriorPower (n + 1) s))) =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm fun t ↦
          A.ρ.asModuleEquiv (g ((Pi.basisFun k[G] ι).exteriorPower n t))).val s.val
  rw [koszulComplex_d]
  exact asModuleEquiv_koszulDifferential_basis.{u, v} b A (Pi.basisFun k[G] ι)
    (koszulFunctional.{u, v} k b) (koszulFunctional_apply.{u, v} b) g s

section ResolutionComparison

variable {X : ModuleCat.{max u v} k[G]} {Y : Rep.{max u v} k G}
  (P : ProjectiveResolution X) (Q : ProjectiveResolution Y)
  (e : ∀ n, Q.complex.X n ≅ ofModuleMonoidAlgebra.obj (P.complex.X n))
  (β : ∀ n, Module.Basis (Set.powersetCard ι n) k[G] (P.complex.X n))

/-- Transport along the term isomorphism and evaluate on the basis of the module term. -/
private def resolutionHomEquiv (n : ℕ) :
    (Q.complex.X n ⟶ A) ≃ₗ[k] (Set.powersetCard ι n → A) :=
  CategoryTheory.Linear.homCongr k (e n) (Iso.refl A) ≪≫ₗ
    ofModuleMonoidAlgebraHomEquivOfBasis A (β n)

omit [Fintype ι] [LinearOrder ι] in
/-- Transport precomposes with the inverse of the term isomorphism. -/
private theorem resolutionHomEquiv_apply {n : ℕ} (f : Q.complex.X n ⟶ A)
    (s : Set.powersetCard ι n) :
    resolutionHomEquiv A P Q e β n f s = ((e n).inv ≫ f).hom (β n s) := by
  rw [resolutionHomEquiv, LinearEquiv.trans_apply, ofModuleMonoidAlgebraHomEquivOfBasis_apply,
    CategoryTheory.Linear.homCongr_apply, Iso.refl_hom, Category.comp_id]

omit [Fintype ι] [LinearOrder ι] in
/-- Postcomposition acts on the coefficients of the family. -/
private theorem resolutionHomEquiv_comp {A B : Rep.{max u v} k G} {n : ℕ}
    (f : Q.complex.X n ⟶ A) (φ : A ⟶ B) (s : Set.powersetCard ι n) :
    resolutionHomEquiv B P Q e β n (f ≫ φ) s = φ.hom (resolutionHomEquiv A P Q e β n f s) := by
  rw [resolutionHomEquiv_apply, resolutionHomEquiv_apply, ← Category.assoc]
  exact comp_apply _ φ _

variable (he : ∀ n, (e (n + 1)).hom ≫ ofModuleMonoidAlgebra.map (P.complex.d (n + 1) n) =
    Q.complex.d (n + 1) n ≫ (e n).hom)
  (hβ : ∀ (n : ℕ) (g : P.complex.X n →ₗ[k[G]] A.ρ.asModule) (s : Set.powersetCard ι (n + 1)),
    A.ρ.asModuleEquiv (g (P.complex.d (n + 1) n (β (n + 1) s))) =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm fun t ↦ A.ρ.asModuleEquiv (g (β n t))).val s.val)

omit [Fintype ι] in
include he hβ in
/-- Precomposition with the differential induces the cochain differential on the coefficients. -/
private theorem resolutionHomEquiv_d_comp {n : ℕ} (f : Q.complex.X n ⟶ A)
    (s : Set.powersetCard ι (n + 1)) :
    resolutionHomEquiv A P Q e β (n + 1) (Q.complex.d (n + 1) n ≫ f) s =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm (resolutionHomEquiv A P Q e β n f)).val s.val := by
  have hd : (e (n + 1)).inv ≫ Q.complex.d (n + 1) n =
      ofModuleMonoidAlgebra.map (P.complex.d (n + 1) n) ≫ (e n).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, he]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let g := ofModuleMonoidAlgebraHomLinearEquiv (P.complex.X n) A ((e n).inv ≫ f)
  have hf : resolutionHomEquiv A P Q e β n f = fun t ↦ A.ρ.asModuleEquiv (g (β n t)) :=
    funext fun t ↦ (resolutionHomEquiv_apply A P Q e β f t).trans
      (asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply _ _).symm
  rw [resolutionHomEquiv_apply, ← Category.assoc, hd, Category.assoc, hf]
  refine (comp_apply _ _ _).trans ?_
  refine (asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply _ _).symm.trans ?_
  exact hβ n g s

/-- The maps from a term of the Koszul resolution to `A` are the Koszul cochains. -/
private def resolutionCochainEquiv (n : ℕ) :
    (Q.complex.X n ⟶ A) ≃ₗ[k] koszulCochainsInt k ι A n :=
  resolutionHomEquiv A P Q e β n ≪≫ₗ (koszulCochainsEquiv k ι A n).symm ≪≫ₗ
    .ofEq _ _ (koszulCochainsInt_natCast n).symm

omit [Fintype ι] [LinearOrder ι] in
/-- The underlying cochain is the one determined by the family of values. -/
private theorem resolutionCochainEquiv_val {n : ℕ}
    (f : Q.complex.X n ⟶ A) :
    (resolutionCochainEquiv A P Q e β n f).val =
      ((koszulCochainsEquiv k ι A n).symm (resolutionHomEquiv A P Q e β n f)).val := by
  rw [resolutionCochainEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply]

omit [Fintype ι] [LinearOrder ι] in
/-- The cochain at a subset of cardinality `n` is the corresponding coefficient. -/
private theorem resolutionCochainEquiv_val_apply {n : ℕ}
    (f : Q.complex.X n ⟶ A) (s : Set.powersetCard ι n) :
    (resolutionCochainEquiv A P Q e β n f).val s.val = resolutionHomEquiv A P Q e β n f s := by
  rw [resolutionCochainEquiv_val, koszulCochainsEquiv_symm_apply_coe]

/-- The maps from the resolution to `A` form the Koszul complex of the operators
`ρ(b i) - 1` on `A`, in nonnegative degrees. -/
private def linearYonedaObjResolutionIso :
    Q.complex.linearYonedaObj k A ≅
      (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
        fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).restriction embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (resolutionCochainEquiv A P Q e β n).toModuleIso) (by
    rintro n _ rfl
    ext f
    refine koszulCochainsInt_ext fun J hJ ↦ ?_
    let s : Set.powersetCard ι (n + 1) := ⟨J, Set.powersetCard.mem_iff.mpr (Int.natCast_inj.mp hJ)⟩
    rw [HomologicalComplex.restriction_d, ChainComplex.linearYonedaObj_d]
    -- The two sides are values of composites in `ModuleCat k`. The first step reads the left one as
    -- the differential of a cochain, and the last step the right one as the cochain of `d ≫ f`.
    refine (congrFun (koszulCochainComplex_d_apply _ (fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _))
      (by simp) (resolutionCochainEquiv A P Q e β n f)) s.val).trans ?_
    rw [resolutionCochainEquiv_val, ← resolutionHomEquiv_d_comp b A P Q e β he hβ]
    exact (resolutionCochainEquiv_val_apply A P Q e β _ s).symm)

omit [Fintype ι] in
/-- The comparison in degree `n` is the cochain equivalence. -/
private theorem linearYonedaObjResolutionIso_hom_f_apply {n : ℕ}
    (f : Q.complex.X n ⟶ A) :
    (linearYonedaObjResolutionIso.{u, v} b A P Q e β he hβ).hom.f n f =
      resolutionCochainEquiv A P Q e β n f :=
  rfl

omit [Fintype ι] in
/-- The comparison with the Koszul cochains commutes with maps of representations. -/
private theorem linearYonedaObjMap_comp_linearYonedaObjResolutionIso_hom
    {B : Rep.{max u v} k G} (φ : A ⟶ B)
    (hβB : ∀ (n : ℕ) (g : P.complex.X n →ₗ[k[G]] B.ρ.asModule) (s : Set.powersetCard ι (n + 1)),
      B.ρ.asModuleEquiv (g (P.complex.d (n + 1) n (β (n + 1) s))) =
        koszulCochainDifferential (fun i ↦ B.ρ (b i).toMul - 1)
          ((koszulCochainsEquiv k ι B n).symm fun t ↦ B.ρ.asModuleEquiv (g (β n t))).val s.val) :
    Q.complex.linearYonedaObjMap k φ ≫
        (linearYonedaObjResolutionIso.{u, v} b B P Q e β he hβB).hom =
      (linearYonedaObjResolutionIso.{u, v} b A P Q e β he hβ).hom ≫
        HomologicalComplex.restrictionMap (koszulCochainComplexMap φ.hom.toLinearMap
          fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) embeddingUpNat := by
  ext n f
  refine koszulCochainsInt_ext fun J hJ ↦ ?_
  let s : Set.powersetCard ι n := ⟨J, Set.powersetCard.mem_iff.mpr (Int.natCast_inj.mp hJ)⟩
  -- The next three steps evaluate the left side, a composite in `ModuleCat k`, factor by factor.
  refine (congrArg (fun g ↦ Subtype.val
    ((linearYonedaObjResolutionIso.{u, v} b B P Q e β he hβB).hom.f n g) J)
    (ChainComplex.linearYonedaObjMap_f_hom_apply k Q.complex φ n f)).trans ?_
  refine (congrArg (fun ω : koszulCochainsInt k ι B n ↦ ω.val J)
    (linearYonedaObjResolutionIso_hom_f_apply b B P Q e β he hβB (f ≫ φ))).trans ?_
  refine (resolutionCochainEquiv_val_apply B P Q e β (f ≫ φ) s).trans ?_
  rw [resolutionHomEquiv_comp, ← resolutionCochainEquiv_val_apply]
  -- The components of `restrictionMap` are those of `koszulCochainComplexMap`, by definition.
  exact (congrFun (koszulCochainComplexMap_f_apply_val φ.hom.toLinearMap
    (fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) n (resolutionCochainEquiv A P Q e β n f)) J).symm

end ResolutionComparison

section MappedComparison

variable (Y : Rep.{max u v} k G)
  (P : ProjectiveResolution (toModuleMonoidAlgebra.obj Y))
  (β : ∀ n, Module.Basis (Set.powersetCard ι n) k[G] (P.complex.X n))
  (hβ : ∀ (n : ℕ) (g : P.complex.X n →ₗ[k[G]] A.ρ.asModule) (s : Set.powersetCard ι (n + 1)),
    A.ρ.asModuleEquiv (g (P.complex.d (n + 1) n (β (n + 1) s))) =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm fun t ↦ A.ρ.asModuleEquiv (g (β n t))).val s.val)

/-- Compare the cochains of the mapped resolution before specializing its module terms. -/
private def mappedComparison :
    (projectiveResolutionOfModuleMonoidAlgebra Y P).complex.linearYonedaObj k A ≅
      (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
        fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).restriction embeddingUpNat :=
  linearYonedaObjResolutionIso.{u, v} b A P
    (projectiveResolutionOfModuleMonoidAlgebra Y P)
    (projectiveResolutionOfModuleMonoidAlgebraTermIso Y P) β
    (projectiveResolutionOfModuleMonoidAlgebraTermIso_comm Y P) hβ

omit [Fintype ι] in
/-- The comparison for a mapped resolution commutes with coefficient maps. -/
private theorem mappedComparison_naturality {B : Rep.{max u v} k G} (φ : A ⟶ B)
    (hβB : ∀ (n : ℕ) (g : P.complex.X n →ₗ[k[G]] B.ρ.asModule) (s : Set.powersetCard ι (n + 1)),
      B.ρ.asModuleEquiv (g (P.complex.d (n + 1) n (β (n + 1) s))) =
        koszulCochainDifferential (fun i ↦ B.ρ (b i).toMul - 1)
          ((koszulCochainsEquiv k ι B n).symm fun t ↦ B.ρ.asModuleEquiv (g (β n t))).val s.val) :
    (projectiveResolutionOfModuleMonoidAlgebra Y P).complex.linearYonedaObjMap k φ ≫
        (mappedComparison.{u, v} b B Y P β hβB).hom =
      (mappedComparison.{u, v} b A Y P β hβ).hom ≫
        HomologicalComplex.restrictionMap (koszulCochainComplexMap φ.hom.toLinearMap
          fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) embeddingUpNat :=
  linearYonedaObjMap_comp_linearYonedaObjResolutionIso_hom.{u, v} b A P
    (projectiveResolutionOfModuleMonoidAlgebra Y P)
    (projectiveResolutionOfModuleMonoidAlgebraTermIso Y P) β
    (projectiveResolutionOfModuleMonoidAlgebraTermIso_comm Y P) hβ φ hβB

end MappedComparison

/-- **The comparison of the Koszul complex with the inhomogeneous cochains.** Let `b` be a finite
`ℤ`-basis of the commutative group `G` and let `A` be a representation of `G`. This is a cochain map
from the Koszul complex of the commuting operators `ρ(b i) - 1` on `A`, in nonnegative degrees, to
the inhomogeneous cochains of `G` with values in `A`. It is a quasi-isomorphism
(`Rep.quasiIso_koszulToInhomogeneousCochains`), natural in `A`
(`Rep.koszulToInhomogeneousCochains_naturality`). -/
def koszulToInhomogeneousCochains :
    (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
      fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).restriction embeddingUpNat ⟶
      groupCohomology.inhomogeneousCochains A :=
  (mappedComparison.{u, v} b A (trivial k G k)
    (koszulModuleResolution.{u, v} k b)
    (exteriorBasis.{u, v} k b)
    (exteriorBasis_d.{u, v} b A)).inv ≫
    linearYonedaObjToInhomogeneousCochains A
      (projectiveResolutionOfModuleMonoidAlgebra (trivial k G k)
        (koszulModuleResolution.{u, v} k b))

/-- The empty exterior monomial has augmentation one. -/
private theorem koszulModuleResolution_π_f_zero_basis (s : Set.powersetCard ι 0) :
    (trivial k G k).ρ.asModuleEquiv
      (((koszulModuleResolution.{u, v} k b).π.f 0).hom (exteriorBasis.{u, v} k b 0 s)) = 1 := by
  -- In degree zero the term is the zeroth exterior power and the augmentation is the
  -- composite of its canonical equivalence with the group algebra augmentation.
  change (trivial k G k).ρ.asModuleEquiv (Representation.augmentationToTrivial k G
    (exteriorPower.zeroEquiv k[G] (ι → k[G]) ((Pi.basisFun k[G] ι).exteriorPower 0 s))) = 1
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.zeroEquiv_ιMulti,
    Representation.asModuleEquiv_augmentationToTrivial, map_one]

/-- The comparison sends a map through the Koszul augmentation to its value at one. -/
private theorem mappedComparison_hom_f_zero (f : trivial k G k ⟶ A)
    (ω : koszulCochainsInt k ι A 0) (hf : f.hom 1 = ω.val ∅) :
    (mappedComparison.{u, v} b A (trivial k G k)
      (koszulModuleResolution.{u, v} k b) (exteriorBasis.{u, v} k b)
      (exteriorBasis_d.{u, v} b A)).hom.f 0
      ((projectiveResolutionOfModuleMonoidAlgebra (trivial k G k)
        (koszulModuleResolution.{u, v} k b)).π.f 0 ≫ f) = ω := by
  let P := koszulModuleResolution.{u, v} k b
  let Q := projectiveResolutionOfModuleMonoidAlgebra (trivial k G k) P
  let e := projectiveResolutionOfModuleMonoidAlgebraTermIso (trivial k G k) P
  refine koszulCochainsInt_ext fun J hJ ↦ ?_
  have hcard : J.card = 0 := Int.ofNat_inj.mp hJ
  let s : Set.powersetCard ι 0 := ⟨J, Set.powersetCard.mem_iff.mpr hcard⟩
  have hJ' : J = ∅ := Finset.card_eq_zero.mp hcard
  have he : (e 0).inv ≫ (Q.π.f 0 ≫ f) =
      ofModuleMonoidAlgebra.map (P.π.f 0) ≫
        (equivalenceModuleMonoidAlgebra.unitIso.app (trivial k G k)).inv ≫ f := by
    dsimp only [Q, e]
    rw [projectiveResolutionOfModuleMonoidAlgebra_π_f_zero, Category.assoc,
      Iso.inv_hom_id_assoc]
    -- The degree-zero term of the single complex is the original module.
    exact Category.assoc (ofModuleMonoidAlgebra.map (P.π.f 0))
      (equivalenceModuleMonoidAlgebra.unitIso.app (trivial k G k)).inv f
  rw [mappedComparison, linearYonedaObjResolutionIso_hom_f_apply]
  let β := exteriorBasis.{u, v} k b
  let g := Q.π.f 0 ≫ f
  refine ((resolutionCochainEquiv_val_apply A P Q e β g s).trans
    (resolutionHomEquiv_apply A P Q e β g s)).trans ?_
  refine (congrArg (fun a : ofModuleMonoidAlgebra.obj (P.complex.X 0) ⟶ A ↦
    a.hom (β 0 s)) he).trans ?_
  -- The inverse unit acts by the underlying module equivalence.
  refine (Rep.comp_apply (ofModuleMonoidAlgebra.map (P.π.f 0))
    ((equivalenceModuleMonoidAlgebra.unitIso.app (trivial k G k)).inv ≫ f) (β 0 s)).trans ?_
  refine (Rep.comp_apply (equivalenceModuleMonoidAlgebra.unitIso.app (trivial k G k)).inv
    f _).trans ?_
  rw [hJ']
  exact (congrArg f.hom (koszulModuleResolution_π_f_zero_basis.{u, v} b s)).trans hf

/-- For any projective resolution of the trivial representation, the degree-zero comparison
sends an augmented morphism to the constant cochain with value at one. -/
private theorem linearYonedaObjToInhomogeneousCochains_f_zero_apply
    {R H : Type u} [CommRing R] [Group H] (B : Rep.{u} R H)
    (Q : ProjectiveResolution (trivial R H R)) (f : trivial R H R ⟶ B) (x : Fin 0 → H) :
    (linearYonedaObjToInhomogeneousCochains B Q).f 0 (Q.π.f 0 ≫ f) x = f.hom 1 := by
  have hcomp : (ProjectiveResolution.lift (𝟙 _) (barResolution R H) Q).f 0 ≫
      (Q.π.f 0 ≫ f) = (barResolution R H).π.f 0 ≫ f := by
    rw [← Category.assoc, ProjectiveResolution.lift_commutes_zero]
    exact congrArg (fun a ↦ a ≫ f) (Category.comp_id ((barResolution R H).π.f 0))
  -- The Yoneda terms and the underlying modules agree definitionally. Term-mode
  -- congruences keep these identifications fixed when rewriting under evaluation.
  let d := linearYonedaObjToInhomogeneousCochains B Q
  let l := (ProjectiveResolution.lift (𝟙 _) (barResolution R H) Q).op
  let i := (groupCohomology.inhomogeneousCochainsIso B).inv
  have hd : d.f 0 = ((ChainComplex.linearYonedaFunctor R B).map l).f 0 ≫ i.f 0 := by
    exact (congrArg (fun m ↦ m.f 0) (linearYonedaObjToInhomogeneousCochains_def B Q)).trans
      (HomologicalComplex.comp_f ((ChainComplex.linearYonedaFunctor R B).map l) i 0)
  refine (congrArg (fun a ↦ a (Q.π.f 0 ≫ f) x) hd).trans ?_
  refine (congrArg (fun a ↦ a x) (ModuleCat.comp_apply
    (((ChainComplex.linearYonedaFunctor R B).map l).f 0) (i.f 0) (Q.π.f 0 ≫ f))).trans ?_
  have hmap := (ChainComplex.linearYonedaFunctor_map_f_hom_apply (k := R) B
    (ProjectiveResolution.lift (𝟙 _) (barResolution R H) Q).op 0 (Q.π.f 0 ≫ f)).trans hcomp
  refine (congrArg (fun a ↦ (groupCohomology.inhomogeneousCochainsIso B).inv.f 0 a x)
    hmap).trans ?_
  -- The inverse of the inhomogeneous cochains isomorphism evaluates on the free generator.
  change ((barResolution R H).π.f 0 ≫ f).hom
    (Finsupp.single x (MonoidAlgebra.single 1 1)) = f.hom 1
  refine (Rep.comp_apply ((barResolution R H).π.f 0) f _).trans ?_
  rw [TauCeti.Rep.barResolution_π_f_zero_single]

/-- In degree zero, a Koszul cochain whose coefficient at the empty set is fixed by the basis
generators maps to the constant cochain with this value. -/
theorem koszulToInhomogeneousCochains_f_zero_apply (ω : koszulCochainsInt k ι A 0)
    (h : ∀ i, A.ρ (b i).toMul (ω.val ∅) = ω.val ∅) (x : Fin 0 → G) :
    (koszulToInhomogeneousCochains.{u, v} b A).f 0 ω x = ω.val ∅ := by
  let m := ω.val ∅
  have hm : m ∈ A.ρ.invariants := by
    refine (A.ρ.mem_invariants_iff_of_closure_eq_top b.subgroupClosure_range_toMul_eq_top m).2 ?_
    rintro _ ⟨i, rfl⟩
    exact h i
  let x₀ : A.ρ.invariants := ⟨m, hm⟩
  let f := (trivialHomEquivInvariants A).symm x₀
  have hf : f.hom 1 = m :=
    (trivialHomEquivInvariants_symm_apply_hom A x₀ 1).trans (one_smul k m)
  let P := koszulModuleResolution.{u, v} k b
  let Q := projectiveResolutionOfModuleMonoidAlgebra (trivial k G k) P
  let c := mappedComparison.{u, v} b A (trivial k G k) P
    (exteriorBasis.{u, v} k b) (exteriorBasis_d.{u, v} b A)
  have hc : c.hom.f 0 (Q.π.f 0 ≫ f) = ω :=
    mappedComparison_hom_f_zero.{u, v} b A f ω hf
  have hinv : c.inv.f 0 ω = Q.π.f 0 ≫ f := by
    rw [← hc, ← ModuleCat.comp_apply, HomologicalComplex.hom_inv_id_f, ModuleCat.id_apply]
  rw [koszulToInhomogeneousCochains, HomologicalComplex.comp_f]
  let d := linearYonedaObjToInhomogeneousCochains A Q
  refine (congrArg (fun a ↦ a x) (ModuleCat.comp_apply (c.inv.f 0) (d.f 0) ω)).trans ?_
  refine (congrArg (fun a ↦ d.f 0 a x) hinv).trans ?_
  exact (linearYonedaObjToInhomogeneousCochains_f_zero_apply A Q f x).trans hf

/-- The comparison of the Koszul complex with the inhomogeneous cochains is a quasi-isomorphism. -/
instance quasiIso_koszulToInhomogeneousCochains :
    QuasiIso (koszulToInhomogeneousCochains b A) :=
  quasiIso_comp (hφ := inferInstance)
    (hφ' := quasiIso_linearYonedaObjToInhomogeneousCochains A
      (projectiveResolutionOfModuleMonoidAlgebra (trivial k G k)
        (koszulModuleResolution.{u, v} k b)))

/-- The comparison of the Koszul complex with the inhomogeneous cochains is natural in the
coefficients: applying `φ : A ⟶ B` to the coefficients of a Koszul cochain corresponds to Mathlib's
`groupCohomology.cochainsMap (MonoidHom.id G) φ`. -/
@[reassoc]
theorem koszulToInhomogeneousCochains_naturality {A B : Rep.{max u v} k G} (φ : A ⟶ B) :
    HomologicalComplex.restrictionMap (koszulCochainComplexMap φ.hom.toLinearMap
        fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) embeddingUpNat ≫
        koszulToInhomogeneousCochains b B =
      koszulToInhomogeneousCochains b A ≫ groupCohomology.cochainsMap (MonoidHom.id G) φ := by
  have h := mappedComparison_naturality.{u, v} b A (trivial k G k)
    (koszulModuleResolution.{u, v} k b)
    (exteriorBasis.{u, v} k b)
    (exteriorBasis_d.{u, v} b A)
    φ (exteriorBasis_d.{u, v} b B)
  rw [koszulToInhomogeneousCochains, koszulToInhomogeneousCochains, Category.assoc,
    ← linearYonedaObjToInhomogeneousCochains_naturality, Iso.eq_inv_comp,
    ← reassoc_of% h,
    Iso.hom_inv_id_assoc]

/-- **The Koszul complex computes the cohomology of a free abelian group.** Let `b` be a finite
`ℤ`-basis of the commutative group `G` and let `A` be a representation of `G`. Then `Hⁿ(G, A)` is
the cohomology in degree `n` of the Koszul complex of the commuting operators `ρ(b i) - 1` on
`A`. The inverse is induced by `Rep.koszulToInhomogeneousCochains`
(`Rep.homologyMap_koszulToInhomogeneousCochains`), and the isomorphism is natural in `A`
(`Rep.groupCohomologyIsoKoszul_hom_naturality`). -/
def groupCohomologyIsoKoszul (n : ℕ) :
    groupCohomology A n ≅
      (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
        fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).homology (n : ℤ) :=
  letI K := koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
    fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)
  haveI : K.IsStrictlySupported embeddingUpNat := isStrictlySupported_koszulCochainComplex _ _
  (isoOfQuasiIsoAt (koszulToInhomogeneousCochains b A) n).symm ≪≫
    ((K.restriction embeddingUpNat).extendHomologyIso embeddingUpNat rfl).symm ≪≫
    HomologicalComplex.homologyMapIso (asIso (K.ιStupidTrunc embeddingUpNat)) (n : ℤ)

/-- The map induced on cohomology by `Rep.koszulToInhomogeneousCochains` is the inverse of
`Rep.groupCohomologyIsoKoszul`, after the identification of the cohomology of the Koszul complex
in nonnegative degrees with the cohomology of the `ℤ`-indexed Koszul complex. -/
@[reassoc]
theorem homologyMap_koszulToInhomogeneousCochains (n : ℕ) :
    HomologicalComplex.homologyMap (koszulToInhomogeneousCochains b A) n =
      (((koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
          fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).restriction embeddingUpNat).extendHomologyIso
          embeddingUpNat (j' := (n : ℤ)) rfl).inv ≫
        HomologicalComplex.homologyMap ((koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
          fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).ιStupidTrunc embeddingUpNat) (n : ℤ) ≫
        (groupCohomologyIsoKoszul b A n).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv, ← isoOfQuasiIsoAt_hom]
  simp only [groupCohomologyIsoKoszul, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
    HomologicalComplex.homologyMapIso_hom, asIso_hom]

/-- **The Koszul description of the cohomology of a free abelian group is natural in the
coefficients**: for a morphism `φ : A ⟶ B` of representations, `Rep.groupCohomologyIsoKoszul`
carries the map `Hⁿ(G, A) ⟶ Hⁿ(G, B)` to the map on the cohomology of the Koszul complexes that
applies `φ` to the coefficients. -/
@[reassoc]
theorem groupCohomologyIsoKoszul_hom_naturality {A B : Rep.{max u v} k G} (φ : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) φ n ≫ (groupCohomologyIsoKoszul b B n).hom =
      (groupCohomologyIsoKoszul b A n).hom ≫
        HomologicalComplex.homologyMap (koszulCochainComplexMap φ.hom.toLinearMap
          fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) (n : ℤ) := by
  have hq : groupCohomology.map (MonoidHom.id G) φ n ≫
        (isoOfQuasiIsoAt (koszulToInhomogeneousCochains b B) n).inv =
      (isoOfQuasiIsoAt (koszulToInhomogeneousCochains b A) n).inv ≫
        HomologicalComplex.homologyMap (HomologicalComplex.restrictionMap
          (koszulCochainComplexMap φ.hom.toLinearMap
            fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) embeddingUpNat) n := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, isoOfQuasiIsoAt_hom,
      isoOfQuasiIsoAt_hom, ← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_comp, koszulToInhomogeneousCochains_naturality]
  have h := HomologicalComplex.extendHomologyIso_hom_naturality
    (HomologicalComplex.restrictionMap (koszulCochainComplexMap
      (hD := fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _))
      (hD' := fun _ _ _ ↦ B.ρ.commute_sub_one (.all _ _)) φ.hom.toLinearMap
      fun i ↦ φ.hom.toLinearMap_comp_sub_one (b i).toMul) embeddingUpNat)
    embeddingUpNat (j := n) (j' := (n : ℤ)) rfl
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  simp only [groupCohomologyIsoKoszul, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_hom, asIso_hom, Category.assoc]
  rw [reassoc_of% hq, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.ιStupidTrunc_naturality, HomologicalComplex.homologyMap_comp,
    HomologicalComplex.stupidTruncMap, ← reassoc_of% h]

end Comparison

variable {k G : Type u} [CommRing k] [CommGroup G]

/-- **The cohomology of a free abelian group vanishes above its rank**: if `G` has a finite
`ℤ`-basis indexed by `σ`, then `Hⁿ(G, A) = 0` for `n > #σ`. -/
theorem isZero_groupCohomology_of_card_lt {σ : Type*} [Fintype σ]
    (b : Module.Basis σ ℤ (Additive G)) (A : Rep.{u} k G) {n : ℕ} (hn : Fintype.card σ < n) :
    IsZero (groupCohomology A n) := by
  refine IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _ ?_)
    (groupCohomologyIsoKoszul (b.reindex (Fintype.equivFin σ)) A n)
  have : Subsingleton (koszulCochainsInt k (Fin (Fintype.card σ)) A (n : ℤ)) := by
    rw [koszulCochainsInt_natCast, koszulCochains_eq_bot (by simpa using hn)]
    infer_instance
  exact ModuleCat.isZero_of_subsingleton
    (ModuleCat.of k (koszulCochainsInt k (Fin (Fintype.card σ)) A (n : ℤ)))

end Rep
