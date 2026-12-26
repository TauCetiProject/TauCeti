/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import TauCeti.RingTheory.KoszulComplex.CochainComplex
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import TauCeti.Algebra.MonoidAlgebra.Exactness
import TauCeti.CategoryTheory.Abelian.Projective.Resolution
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

* `Rep.commute_ρ_sub_one`: the operators `ρ(g) - 1` and `ρ(h) - 1` commute.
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

namespace TauCeti

variable (R ι M : Type*) [Semiring R] [AddCommGroup M] [Module R M]

open Finset in
/-- The Koszul cochains of degree `q` are the families of coefficients indexed by the index sets
with `q` elements. -/
private def koszulCochainsEquiv (q : ℕ) :
    koszulCochains R ι M q ≃ₗ[R] (Set.powersetCard ι q → M) where
  toFun ω s := ω.val s.val
  invFun v := by
    classical
    exact ⟨fun J ↦ if h : #J = q then v ⟨J, h⟩ else 0,
      mem_koszulCochains.mpr fun J hJ ↦ dite_eq_right hJ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ω := Subtype.ext <| funext fun J ↦ by
    by_cases h : #J = q
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans (mem_koszulCochains.mp ω.property J h).symm
  right_inv v := funext fun s ↦ dite_eq_left s.property

variable {R ι M}

private theorem koszulCochainsEquiv_symm_apply_coe {q : ℕ} (v : Set.powersetCard ι q → M)
    (s : Set.powersetCard ι q) :
    ((koszulCochainsEquiv R ι M q).symm v).val s.val = v s :=
  congrFun ((koszulCochainsEquiv R ι M q).apply_symm_apply v) s

end TauCeti

namespace Rep

section Free

variable {k : Type u} {G : Type v} [CommRing k] [Monoid G] {N : ModuleCat.{w} k[G]}
  {A : Rep.{w} k G}

/-- A morphism of representations out of a `k[G]`-module, as a `k[G]`-linear map. -/
private def toLinearMapOfHom (f : ofModuleMonoidAlgebra.obj N ⟶ A) : N →ₗ[k[G]] A.ρ.asModule :=
  (toModuleMonoidAlgebra.map f).hom ∘ₗ (equivalenceModuleMonoidAlgebra.counitIso.app N).inv.hom

/-- The linear map of a morphism has the values of the morphism. -/
private theorem asModuleEquiv_toLinearMapOfHom (f : ofModuleMonoidAlgebra.obj N ⟶ A) (x : N) :
    A.ρ.asModuleEquiv (toLinearMapOfHom f x) = f.hom x :=
  -- Both functors of the equivalence and its counit keep the underlying elements.
  rfl

/-- A morphism of representations out of a `k[G]`-module is `k[G]`-linear. -/
private theorem ofModuleMonoidAlgebra_hom_smul (f : ofModuleMonoidAlgebra.obj N ⟶ A) (r : k[G])
    (x : N) : (f.hom (r • x : N) : A) = A.ρ.asAlgebraHom r (f.hom x) := by
  rw [← asModuleEquiv_toLinearMapOfHom, map_smul, Representation.asModuleEquiv_map_smul,
    asModuleEquiv_toLinearMapOfHom]

/-- A `k[G]`-linear map into the module of a representation, as a morphism of representations. -/
private def homOfLinearMap (f : N →ₗ[k[G]] A.ρ.asModule) : ofModuleMonoidAlgebra.obj N ⟶ A :=
  ofModuleMonoidAlgebra.map (Y := toModuleMonoidAlgebra.obj A) (ModuleCat.ofHom f) ≫
    (equivalenceModuleMonoidAlgebra.unitIso.app A).inv

/-- The morphism of a linear map has the values of the linear map. -/
private theorem hom_homOfLinearMap (f : N →ₗ[k[G]] A.ρ.asModule) (x : N) :
    (homOfLinearMap f).hom x = A.ρ.asModuleEquiv (f x) :=
  -- Both functors of the equivalence and its unit keep the underlying elements.
  rfl

/-- The morphisms from the representation of a free `k[G]`-module to a representation `A` are the
families of elements of `A` indexed by a basis: a morphism corresponds to its values on the
basis. -/
private def ofModuleMonoidAlgebraHomEquiv {σ : Type*} (β : Module.Basis σ k[G] N)
    (A : Rep.{w} k G) :
    (ofModuleMonoidAlgebra.obj N ⟶ A) ≃ₗ[k] (σ → A) where
  toFun f s := f.hom (β s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := homOfLinearMap (β.constr ℕ fun s ↦ A.ρ.asModuleEquiv.symm (v s))
  left_inv f := by
    have h : β.constr ℕ (fun s ↦ A.ρ.asModuleEquiv.symm (f.hom (β s))) = toLinearMapOfHom f :=
      β.ext fun s ↦ (β.constr_basis ℕ _ s).trans <|
        A.ρ.asModuleEquiv.symm_apply_eq.mpr (asModuleEquiv_toLinearMapOfHom f (β s)).symm
    ext x
    exact (hom_homOfLinearMap _ x).trans <|
      (congrArg (fun F ↦ A.ρ.asModuleEquiv (F x)) h).trans (asModuleEquiv_toLinearMapOfHom f x)
  right_inv v := funext fun s ↦ (hom_homOfLinearMap _ (β s)).trans <|
    (congrArg A.ρ.asModuleEquiv
      (β.constr_basis ℕ (fun s ↦ A.ρ.asModuleEquiv.symm (v s)) s)).trans
        (A.ρ.asModuleEquiv.apply_symm_apply _)

end Free

variable {k G : Type u} [CommRing k] [CommGroup G] {ι : Type}

/-- For elements `g` and `h` of a commutative group, the operators `ρ(g) - 1` and `ρ(h) - 1` on a
representation commute. -/
theorem commute_ρ_sub_one (A : Rep.{w} k G) (g h : G) : Commute (A.ρ g - 1) (A.ρ h - 1) := by
  have hc : Commute (A.ρ g) (A.ρ h) := (Commute.all g h).map A.ρ
  exact (hc.sub_left (.one_left _)).sub_right (.one_right _)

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
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add]
  | single g t => simp [Representation.asAlgebraHom_single]

private theorem exact_koszulFunctional_augmentationMap :
    Function.Exact (koszulFunctional k b) (augmentationMap k G) := by
  have hcl : Subgroup.closure (Set.range fun i ↦ (b i).toMul) = ⊤ := by
    refine eq_top_iff.mpr fun g _ ↦ ?_
    suffices h : ∀ x ∈ Submodule.span ℤ (Set.range b),
        Additive.toMul x ∈ Subgroup.closure (Set.range fun i ↦ (b i).toMul) from
      h _ (b.mem_span (Additive.ofMul g))
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Subgroup.subset_closure ⟨i, rfl⟩
    | zero => exact one_mem _
    | add x y _ _ hx hy => exact mul_mem hx hy
    | smul n x _ hx => exact zpow_mem hx n
  have hker : RingHom.ker (MonoidAlgebra.augmentation k G) =
      LinearMap.range (koszulFunctional k b) := by
    rw [MonoidAlgebra.ker_augmentation_eq_span_of_closure_eq_top k hcl, ← Set.range_comp]
    exact (Fintype.range_linearCombination _ _).symm
  intro r
  have hz : augmentationMap k G r = 0 ↔ MonoidAlgebra.augmentation k G r = 0 := by
    rw [← asModuleEquiv_augmentationMap]
    exact (LinearEquiv.map_eq_zero_iff _).symm
  exact hz.trans (SetLike.ext_iff.mp hker r)

private instance : (ofModuleMonoidAlgebra.{u} (k := k) (G := G)).Additive := ⟨rfl⟩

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

/-- The Koszul differential of `k[G]^ι` on an exterior monomial, evaluated by a morphism to `A`. -/
private theorem hom_koszulDifferential_basis {n : ℕ}
    (f : ofModuleMonoidAlgebra.obj (ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G]))) ⟶ A)
    (s : Set.powersetCard ι (n + 1)) :
    (f.hom (koszulDifferential (koszulFunctional k b) n
        ((Pi.basisFun k[G] ι).exteriorPower (n + 1) s)) : A) =
      koszulCochainDifferential (fun i ↦ A.ρ (b i).toMul - 1)
        ((koszulCochainsEquiv k ι A n).symm
          (ofModuleMonoidAlgebraHomEquiv ((Pi.basisFun k[G] ι).exteriorPower n) A f)).val
        s.val := by
  have hf (x y : ⋀[k[G]]^n (ι → k[G])) : (f.hom (x + y) : A) = f.hom x + f.hom y :=
    map_add f.hom.toLinearMap x y
  -- `F` is `f` as an additive map on the exterior power, which is the carrier of its source.
  let F : ⋀[k[G]]^n (ι → k[G]) →+ A := AddMonoidHom.mk' (fun x ↦ f.hom x) hf
  change F _ = _
  rw [(Pi.basisFun k[G] ι).koszulDifferential_eq_sum, map_sum, koszulCochainDifferential_apply,
    ← Finset.sum_subset (Finset.subset_univ s.val)]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(Pi.basisFun k[G] ι).koszulDifferential_coord_exteriorPower_basis_of_mem hj]
    have hv : ((koszulCochainsEquiv k ι A n).symm
        (ofModuleMonoidAlgebraHomEquiv ((Pi.basisFun k[G] ι).exteriorPower n) A f)).val
          (s.val.erase j) = F ((Pi.basisFun k[G] ι).exteriorPower n
            (Set.powersetCard.eraseOfMem s hj)) :=
      (congrArg _ (Set.powersetCard.val_eraseOfMem s hj).symm).trans
        (koszulCochainsEquiv_symm_apply_coe _ (Set.powersetCard.eraseOfMem s hj))
    rw [hv]
    refine (ofModuleMonoidAlgebra_hom_smul f _ _).trans ?_
    have hφ : koszulFunctional k b (Pi.basisFun k[G] ι j) =
        MonoidAlgebra.single (b j).toMul (1 : k) - 1 := by
      simp [koszulFunctional, Fintype.linearCombination_apply_single]
    rw [hφ, map_sub, map_one, Representation.asAlgebraHom_single_one]
    -- The remaining left side is the value of `ρ(b j) - 1`, written as a difference of maps.
    change (A.ρ (b j).toMul - 1) (F _) = _
    rw [Units.smul_def, map_zsmul, map_zsmul, ← Units.smul_def]
  · intro j _ hj
    rw [(Pi.basisFun k[G] ι).koszulDifferential_coord_exteriorPower_basis_of_notMem hj, smul_zero,
      map_zero]

/-- The maps from the Koszul resolution to `A` form the Koszul complex of the operators
`ρ(b i) - 1` on `A`, in nonnegative degrees. -/
private def linearYonedaObjKoszulResolutionIso :
    (koszulResolution k b).complex.linearYonedaObj k A ≅
      (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
        fun _ _ _ ↦ A.commute_ρ_sub_one _ _).restriction embeddingUpNat :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (ofModuleMonoidAlgebraHomEquiv
      (N := ModuleCat.of k[G] (⋀[k[G]]^n (ι → k[G]))) ((Pi.basisFun k[G] ι).exteriorPower n) A ≪≫ₗ
      (koszulCochainsEquiv k ι A n).symm ≪≫ₗ
      .ofEq _ _ (koszulCochainsInt_natCast n).symm).toModuleIso) (by
    rintro n _ rfl
    ext f
    apply (LinearEquiv.ofEq _ _ (koszulCochainsInt_natCast (n + 1)) ≪≫ₗ
      koszulCochainsEquiv k ι A (n + 1)).injective
    funext s
    refine (congrFun (koszulCochainComplex_d_apply _
      (fun _ _ _ ↦ A.commute_ρ_sub_one _ _) (by simp) _) s.val).trans ?_
    refine (hom_koszulDifferential_basis b A f s).symm.trans ?_
    refine Eq.trans ?_ (koszulCochainsEquiv_symm_apply_coe (R := k) (M := A) _ s).symm
    refine congrArg f.hom ?_
    exact (koszulComplex_d_apply (koszulFunctional k b) n _).symm)

/-- **The Koszul complex computes the cohomology of a free abelian group.** Let `b` be a finite
`ℤ`-basis of the commutative group `G` and let `A` be a representation of `G`. Then `Hⁿ(G, A)` is
the cohomology in degree `n` of the Koszul complex of the commuting operators `ρ(b i) - 1` on
`A`. -/
def groupCohomologyIsoKoszul (n : ℕ) :
    groupCohomology A n ≅
      (koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
        fun _ _ _ ↦ A.commute_ρ_sub_one _ _).homology (n : ℤ) :=
  letI K := koszulCochainComplex (fun i ↦ A.ρ (b i).toMul - 1)
    fun _ _ _ ↦ A.commute_ρ_sub_one _ _
  haveI : K.IsStrictlySupported embeddingUpNat := ⟨fun i hi ↦ by
    have hneg : i < 0 := by
      by_contra h
      exact hi i.toNat (by simpa using not_lt.mp h)
    have : Subsingleton (koszulCochainsInt k ι A i) := by
      rw [koszulCochainsInt_eq_bot hneg]
      infer_instance
    exact ModuleCat.isZero_of_subsingleton (ModuleCat.of k (koszulCochainsInt k ι A i))⟩
  groupCohomologyIso A n (koszulResolution k b) ≪≫
    HomologicalComplex.homologyMapIso (linearYonedaObjKoszulResolutionIso b A) n ≪≫
    ((K.restriction embeddingUpNat).extendHomologyIso embeddingUpNat rfl).symm ≪≫
    HomologicalComplex.homologyMapIso (asIso (K.ιStupidTrunc embeddingUpNat)) (n : ℤ)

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
