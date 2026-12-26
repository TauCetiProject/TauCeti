/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Basic
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RingTheory.KoszulComplex.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.Group.Subgroup.Closure
import TauCeti.Algebra.MonoidAlgebra.RelationModule.Basic
import TauCeti.CategoryTheory.Abelian.Projective.Resolution
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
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
on the exterior monomials `e_J` with `#J = n`, which are the coefficients of a Koszul cochain. In
rank one this is the computation of
`TauCeti.RepresentationTheory.Homological.GroupCohomology.InfiniteCyclic`.

## Main definitions

* `Rep.groupCohomologyIsoKoszul`: for a finite `ℤ`-basis `γ` of `G`, the isomorphism
  `Hⁿ(G, A) ≅ Hⁿ(K_A(γ₁ - 1, …, γ_d - 1))`.

## Main results

* `Rep.groupCohomologyIsoKoszul_hom_naturality`: this isomorphism is natural in `A`.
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

universe u v w

open CategoryTheory Limits TauCeti ComplexShape

open scoped MonoidAlgebra

namespace Rep

/-- A `ℤ`-basis of a commutative group generates it. -/
private theorem closure_range_toMul_basis {G ι : Type*} [CommGroup G]
    (b : Module.Basis ι ℤ (Additive G)) :
    Subgroup.closure (Set.range fun i ↦ (b i).toMul) = ⊤ := by
  refine ((MulEquiv.multiplicativeAdditive G).closure_range_comp_eq_top_iff
    (Multiplicative.ofAdd ∘ b)).mpr ((Subgroup.closure_range_ofAdd_comp_eq_top_iff _).mpr ?_)
  rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq, Submodule.top_toAddSubgroup]

variable {k G : Type u} [CommRing k] [CommGroup G] {ι : Type}

variable [Fintype ι] (b : Module.Basis ι ℤ (Additive G))

variable (k) in
/-- The functional `eᵢ ↦ b i - 1` on `k[G]^ι`. -/
private def koszulFunctional : Module.Dual k[G] (ι → k[G]) :=
  Fintype.linearCombination k[G] fun i ↦ MonoidAlgebra.single (b i).toMul (1 : k) - 1

variable (k G) in
/-- The augmentation `k[G] → k`, with values in the module of the trivial representation. -/
private def augmentationMap : k[G] →ₗ[k[G]] toModuleMonoidAlgebra.obj (trivial k G k) :=
  LinearMap.toSpanSingleton k[G] _ ((trivial k G k).ρ.asModuleEquiv.symm (1 : k))

private theorem asModuleEquiv_augmentationMap (r : k[G]) :
    (trivial k G k).ρ.asModuleEquiv (augmentationMap k G r) =
      MonoidAlgebra.augmentation k G r := by
  refine ((trivial k G k).ρ.asModuleEquiv_map_smul r _).trans ?_
  rw [LinearEquiv.apply_symm_apply]
  simp

private theorem exact_koszulFunctional_augmentationMap :
    Function.Exact (koszulFunctional k b) (augmentationMap k G) := by
  intro r
  have hz : augmentationMap k G r = 0 ↔ r ∈ RingHom.ker (MonoidAlgebra.augmentation k G) := by
    rw [RingHom.mem_ker, ← asModuleEquiv_augmentationMap]
    exact (LinearEquiv.map_eq_zero_iff _).symm
  rw [hz, ← MonoidAlgebra.range_linearCombination_eq_ker_augmentation
    (closure_range_toMul_basis b), koszulFunctional, LinearMap.mem_range, Set.mem_range]

variable (k) in
/-- The Koszul complex of the family `b i - 1` in `k[G]`, as a projective resolution of the trivial
representation. -/
private def koszulResolution : ProjectiveResolution (trivial k G k) :=
  (ofModuleMonoidAlgebra.mapProjectiveResolution
    (koszulComplex.projectiveResolution (φ := koszulFunctional k b) (augmentationMap k G)
      (fun x ↦ ⟨algebraMap k k[G] ((trivial k G k).ρ.asModuleEquiv x),
        (trivial k G k).ρ.asModuleEquiv.injective <| by
          rw [asModuleEquiv_augmentationMap]
          simp⟩)
      (exact_koszulFunctional_augmentationMap b)
      fun n ↦ (koszulComplex.exactAt_succ_iff _ n).mpr
        (b.exact_koszulDifferential_single_sub_one k n))).ofIso
    (equivalenceModuleMonoidAlgebra.unitIso.app (trivial k G k)).symm

variable [LinearOrder ι] (A : Rep.{u} k G)

/-- The Koszul differential of `k[G]^ι` on an exterior monomial, evaluated by a `k[G]`-linear map to
the module of `A`. -/
private theorem asModuleEquiv_koszulDifferential_basis {n : ℕ}
    (g : ⋀[k[G]]^n (ι → k[G]) →ₗ[k[G]] A.ρ.asModule) (s : Set.powersetCard ι (n + 1)) :
    A.ρ.asModuleEquiv (g (koszulDifferential (koszulFunctional k b) n
        ((Pi.basisFun k[G] ι).exteriorPower (n + 1) s))) =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm fun t ↦
          A.ρ.asModuleEquiv (g ((Pi.basisFun k[G] ι).exteriorPower n t))).val s.val := by
  rw [(Pi.basisFun k[G] ι).koszulDifferential_eq_sum, map_sum, map_sum,
    koszulCochainDifferential_apply, ← Finset.sum_subset (Finset.subset_univ s.val)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hφ : koszulFunctional k b (Pi.basisFun k[G] ι j) =
        MonoidAlgebra.single (b j).toMul (1 : k) - 1 := by
      simp [koszulFunctional, Fintype.linearCombination_apply_single]
    rw [(Pi.basisFun k[G] ι).koszulDifferential_coord_exteriorPower_basis_of_mem hj,
      ← Set.powersetCard.val_eraseOfMem s hj, koszulCochainsEquiv_symm_apply_coe, hφ, map_smul,
      Representation.asModuleEquiv_map_smul, map_sub, map_one,
      Representation.asAlgebraHom_single_one]
    simp only [Units.smul_def, map_zsmul]
  · intro j _ hj
    rw [(Pi.basisFun k[G] ι).koszulDifferential_coord_exteriorPower_basis_of_notMem hj, smul_zero,
      map_zero, map_zero]

/-- The morphisms from a term of the Koszul resolution to `A` are the families of elements of `A`
indexed by the exterior monomials. -/
private def koszulResolutionHomEquiv (n : ℕ) :
    ((koszulResolution k b).complex.X n ⟶ A) ≃ₗ[k] (Set.powersetCard ι n → A) :=
  -- By definition of `koszulResolution`, `ProjectiveResolution.ofIso` and
  -- `Functor.mapProjectiveResolution`, the source is the value of `ofModuleMonoidAlgebra` on the
  -- term of `koszulComplex`, which is the exterior power.
  ofModuleMonoidAlgebraHomEquivOfBasis (N := ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G]))) A
    ((Pi.basisFun k[G] ι).exteriorPower n)

private theorem koszulResolutionHomEquiv_apply {n : ℕ}
    (f : (koszulResolution k b).complex.X n ⟶ A) (s : Set.powersetCard ι n) :
    koszulResolutionHomEquiv b A n f s = A.ρ.asModuleEquiv
      (ofModuleMonoidAlgebraHomLinearEquiv (ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G]))) A f
        ((Pi.basisFun k[G] ι).exteriorPower n s)) :=
  (ofModuleMonoidAlgebraHomEquivOfBasis_apply (N := ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G])))
    ((Pi.basisFun k[G] ι).exteriorPower n) f s).trans
    (asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply
      (N := ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G]))) f _).symm

private theorem koszulResolutionHomEquiv_d_comp {n : ℕ}
    (f : (koszulResolution k b).complex.X n ⟶ A) (s : Set.powersetCard ι (n + 1)) :
    koszulResolutionHomEquiv b A (n + 1) ((koszulResolution k b).complex.d (n + 1) n ≫ f) s =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm (koszulResolutionHomEquiv b A n f)).val s.val := by
  have hf := funext (koszulResolutionHomEquiv_apply b A f)
  rw [hf, ← asModuleEquiv_koszulDifferential_basis, ← koszulComplex_d_apply]
  -- Both sides are now `f` at the value of the differential of `koszulComplex`: the differential of
  -- `koszulResolution` is its image under `ofModuleMonoidAlgebra`, by definition of
  -- `koszulResolution`, and this functor keeps the underlying map.
  exact (ofModuleMonoidAlgebraHomEquivOfBasis_apply
    (N := ModuleCat.of k[G] (⋀[k[G]]^(n + 1) (ι → k[G]))) _ _ s).trans
    (asModuleEquiv_ofModuleMonoidAlgebraHomLinearEquiv_apply
      (N := ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G]))) f _).symm

private theorem koszulResolutionHomEquiv_comp {A B : Rep.{u} k G} {n : ℕ}
    (f : (koszulResolution k b).complex.X n ⟶ A) (φ : A ⟶ B) (s : Set.powersetCard ι n) :
    koszulResolutionHomEquiv b B n (f ≫ φ) s = φ.hom (koszulResolutionHomEquiv b A n f s) :=
  congrFun (ofModuleMonoidAlgebraHomEquivOfBasis_comp
    (N := ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G]))) _ f φ) s

/-- The maps from a term of the Koszul resolution to `A` are the Koszul cochains. -/
private def koszulResolutionCochainEquiv (n : ℕ) :
    ((koszulResolution k b).complex.X n ⟶ A) ≃ₗ[k] koszulCochainsInt k ι A n :=
  koszulResolutionHomEquiv b A n ≪≫ₗ (koszulCochainsEquiv k ι A n).symm ≪≫ₗ
    .ofEq _ _ (koszulCochainsInt_natCast n).symm

private theorem koszulResolutionCochainEquiv_val {n : ℕ}
    (f : (koszulResolution k b).complex.X n ⟶ A) :
    (koszulResolutionCochainEquiv b A n f).val =
      ((koszulCochainsEquiv k ι A n).symm (koszulResolutionHomEquiv b A n f)).val := by
  rw [koszulResolutionCochainEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply]

private theorem koszulResolutionCochainEquiv_val_apply {n : ℕ}
    (f : (koszulResolution k b).complex.X n ⟶ A) (s : Set.powersetCard ι n) :
    (koszulResolutionCochainEquiv b A n f).val s.val = koszulResolutionHomEquiv b A n f s := by
  rw [koszulResolutionCochainEquiv_val, koszulCochainsEquiv_symm_apply_coe]

/-- The maps from the Koszul resolution to `A` form the Koszul complex of the operators
`ρ(b i) - 1` on `A`, in nonnegative degrees. -/
private def linearYonedaObjKoszulResolutionIso :
    (koszulResolution k b).complex.linearYonedaObj k A ≅
      (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
        fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).restriction embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (koszulResolutionCochainEquiv b A n).toModuleIso) (by
    rintro n _ rfl
    ext f
    refine koszulCochainsInt_ext fun J hJ ↦ ?_
    let s : Set.powersetCard ι (n + 1) := ⟨J, Set.powersetCard.mem_iff.mpr (Int.natCast_inj.mp hJ)⟩
    rw [HomologicalComplex.restriction_d, ChainComplex.linearYonedaObj_d]
    -- The two sides are values of composites in `ModuleCat k`. The first step reads the left one as
    -- the differential of a cochain, and the last step the right one as the cochain of `d ≫ f`.
    refine (congrFun (koszulCochainComplex_d_apply _ (fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _))
      (by simp) (koszulResolutionCochainEquiv b A n f)) s.val).trans ?_
    rw [koszulResolutionCochainEquiv_val, ← koszulResolutionHomEquiv_d_comp]
    exact (koszulResolutionCochainEquiv_val_apply b A _ s).symm)

private theorem linearYonedaObjKoszulResolutionIso_hom_f_apply {n : ℕ}
    (f : (koszulResolution k b).complex.X n ⟶ A) :
    (linearYonedaObjKoszulResolutionIso b A).hom.f n f = koszulResolutionCochainEquiv b A n f :=
  rfl

private theorem linearYonedaObjMap_comp_linearYonedaObjKoszulResolutionIso_hom {A B : Rep.{u} k G}
    (φ : A ⟶ B) :
    (koszulResolution k b).complex.linearYonedaObjMap k φ ≫
        (linearYonedaObjKoszulResolutionIso b B).hom =
      (linearYonedaObjKoszulResolutionIso b A).hom ≫
        HomologicalComplex.restrictionMap (koszulCochainComplexMap φ.hom.toLinearMap
          fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) embeddingUpNat := by
  ext n f
  refine koszulCochainsInt_ext fun J hJ ↦ ?_
  let s : Set.powersetCard ι n := ⟨J, Set.powersetCard.mem_iff.mpr (Int.natCast_inj.mp hJ)⟩
  -- The next three steps evaluate the left side, a composite in `ModuleCat k`, factor by factor.
  refine (congrArg (fun g ↦ Subtype.val ((linearYonedaObjKoszulResolutionIso b B).hom.f n g) J)
    (ChainComplex.linearYonedaObjMap_f_hom_apply k (koszulResolution k b).complex φ n f)).trans ?_
  refine (congrArg (fun ω : koszulCochainsInt k ι B n ↦ ω.val J)
    (linearYonedaObjKoszulResolutionIso_hom_f_apply b B (f ≫ φ))).trans ?_
  refine (koszulResolutionCochainEquiv_val_apply b B (f ≫ φ) s).trans ?_
  rw [koszulResolutionHomEquiv_comp, ← koszulResolutionCochainEquiv_val_apply]
  -- The components of `restrictionMap` are those of `koszulCochainComplexMap`, by definition.
  exact (congrFun (koszulCochainComplexMap_f_apply_val φ.hom.toLinearMap
    (fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) n (koszulResolutionCochainEquiv b A n f)) J).symm

/-- **The Koszul complex computes the cohomology of a free abelian group.** Let `b` be a finite
`ℤ`-basis of the commutative group `G` and let `A` be a representation of `G`. Then `Hⁿ(G, A)` is
the cohomology in degree `n` of the Koszul complex of the commuting operators `ρ(b i) - 1` on
`A`. The isomorphism is natural in `A` (`Rep.groupCohomologyIsoKoszul_hom_naturality`). -/
def groupCohomologyIsoKoszul (n : ℕ) :
    groupCohomology A n ≅
      (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
        fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)).homology (n : ℤ) :=
  letI K := koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
    fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _)
  haveI : K.IsStrictlySupported embeddingUpNat := isStrictlySupported_koszulCochainComplex _ _
  groupCohomologyIso A n (koszulResolution k b) ≪≫
    HomologicalComplex.homologyMapIso (linearYonedaObjKoszulResolutionIso b A) n ≪≫
    ((K.restriction embeddingUpNat).extendHomologyIso embeddingUpNat rfl).symm ≪≫
    HomologicalComplex.homologyMapIso (asIso (K.ιStupidTrunc embeddingUpNat)) (n : ℤ)

/-- **The Koszul description of the cohomology of a free abelian group is natural in the
coefficients**: for a morphism `φ : A ⟶ B` of representations, `Rep.groupCohomologyIsoKoszul`
carries the map `Hⁿ(G, A) ⟶ Hⁿ(G, B)` to the map on the cohomology of the Koszul complexes that
applies `φ` to the coefficients. -/
@[reassoc]
theorem groupCohomologyIsoKoszul_hom_naturality {A B : Rep.{u} k G} (φ : A ⟶ B) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) φ n ≫ (groupCohomologyIsoKoszul b B n).hom =
      (groupCohomologyIsoKoszul b A n).hom ≫
        HomologicalComplex.homologyMap (koszulCochainComplexMap φ.hom.toLinearMap
          fun _ ↦ φ.hom.toLinearMap_comp_sub_one _) (n : ℤ) := by
  have h := HomologicalComplex.extendHomologyIso_hom_naturality
    (HomologicalComplex.restrictionMap (koszulCochainComplexMap
      (hD := fun _ _ _ ↦ A.ρ.commute_sub_one (.all _ _))
      (hD' := fun _ _ _ ↦ B.ρ.commute_sub_one (.all _ _)) φ.hom.toLinearMap
      fun i ↦ φ.hom.toLinearMap_comp_sub_one (b i).toMul) embeddingUpNat)
    embeddingUpNat (j := n) (j' := (n : ℤ)) rfl
  rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at h
  simp only [groupCohomologyIsoKoszul, Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.homologyMapIso_hom, asIso_hom, Category.assoc]
  rw [TauCeti.Rep.groupCohomologyIso_hom_naturality_assoc,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.ιStupidTrunc_naturality,
    HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp_assoc,
    linearYonedaObjMap_comp_linearYonedaObjKoszulResolutionIso_hom,
    HomologicalComplex.homologyMap_comp_assoc, HomologicalComplex.stupidTruncMap,
    ← reassoc_of% h]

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
