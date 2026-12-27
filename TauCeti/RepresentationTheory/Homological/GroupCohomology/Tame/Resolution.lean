/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.CategoryTheory.Abelian.LeftDerived
public import TauCeti.CategoryTheory.Abelian.Projective.Resolution
public import TauCeti.RepresentationTheory.Homological.Augmentation.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Group
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero
import TauCeti.Algebra.MonoidAlgebra.Eigenvector
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Augmentation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Resolution
import TauCeti.RepresentationTheory.OfMulAction
import TauCeti.RepresentationTheory.Rep.Free

/-!
# The free resolution of length two for the tame group

Let `q` be a natural number and let `Γ` be the tame group, with a Frobenius element `F`, an inertia
element `τ` and the one relation `F * τ * F⁻¹ = τ ^ q`. Let `k` be a commutative ring. The trivial
representation has the free resolution

`0 → k[Γ] → k[Γ]² → k[Γ] → k → 0`

whose maps are the Fox derivatives of the relation, the map to the elements `τ - 1` and `F - 1`, and
the augmentation. So the complex `M → M × M → M` of
`TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Group` computes the cohomology of
each representation `M`: the cokernel of its second differential is `H²(Γ, M)`, and `Hⁿ(Γ, M) = 0`
for `n ≥ 3`. Over a field, the Euler characteristic of the cohomology of a finite-dimensional
representation is zero.

The resolution consists of two short exact sequences: the augmentation sequence, and
`0 → k[Γ] → k[Γ]² → I → 0` for the augmentation ideal `I`. The second one says that `I` has the two
generators `τ - 1` and `F - 1` and one free relation. All results hold for each natural number `q`.
For `q = 0` the relation is `τ = 1` and the group is infinite cyclic.

## Conventions

The group is given by an isomorphism `e` from the presented group of the Baumslag–Solitar relator,
as in the file above: `e (.of true)` is `F` and `e (.of false)` is `τ`. The representation `k[Γ]²`
is `Rep.free k Γ Bool`, with the same index.
The vector of the Fox derivatives and the two maps are defined for elements `F` and `τ`. The
composite of the maps is zero if `F * τ = τ ^ q * F`, and exactness uses `e`.

## Main declarations

* `TauCeti.TameCohomology.relationElement`: the vector of the Fox derivatives in `k[Γ]²`.
* `TauCeti.TameCohomology.shortExact_shortComplex`: the sequence `0 → k[Γ] → k[Γ]² → I → 0` is
  exact.
* `TauCeti.TameCohomology.projectiveResolution`: the resolution of the trivial representation.
* `TauCeti.TameCohomology.groupCohomologyIso₂`: `H²` is the cokernel of the second differential,
  naturally in the representation (`TauCeti.TameCohomology.groupCohomologyIso₂_hom_naturality`).
* `TauCeti.TameCohomology.isZero_groupCohomology_add_three`: the cohomology is zero in degrees at
  least three.
* `TauCeti.TameCohomology.finrank_H0_add_finrank_H2`: the Euler characteristic is zero.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Proposition VIII.2.2.
* R. C. Lyndon, *Cohomology theory of groups with a single defining relation*, Ann. of Math. 52
  (1950), 650–665.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter II, Section 4.
-/

public section

noncomputable section

universe u

namespace TauCeti.TameCohomology

open PowerRelation

open CategoryTheory Limits groupCohomology GraphOfGroups AugmentationIdeal
open _root_.Module _root_.Rep

section Relation

variable (k : Type u) {Γ : Type u} [CommRing k] [Monoid Γ] (q : ℕ) (F τ : Γ)

/-- The vector of the Fox derivatives of the relation `F * τ = τ ^ q * F`: the second differential
of the tame complex of `k[Γ]²`, at the pair of the two basis vectors. -/
def relationElement : (free k Γ Bool : Rep.{u} k Γ) :=
  d₁ q ((free k Γ Bool).ρ F) ((free k Γ Bool).ρ τ)
    (.single false (.single 1 1), .single true (.single 1 1))

/-- A morphism `f` from `k[Γ]²` sends the vector of the Fox derivatives to the second differential
of the pair of the values of `f` at the two basis vectors. -/
theorem hom_relationElement {A : Rep.{u} k Γ} (f : free k Γ Bool ⟶ A) :
    f.hom (relationElement k q F τ) = d₁ q (A.ρ F) (A.ρ τ)
      (f.hom (.single false (.single 1 1)), f.hom (.single true (.single 1 1))) :=
  map_d₁ q f.hom.toLinearMap (f.hom.isIntertwining' _) (f.hom.isIntertwining' _) _

/-- The Fox derivative with respect to `F` is `1 - τ ^ q`. -/
@[simp]
theorem relationElement_apply_true :
    (relationElement k q F τ : Bool →₀ MonoidAlgebra k Γ) true = 1 - .single (τ ^ q) 1 := by
  simp [relationElement, ← map_pow, MonoidAlgebra.one_def]

/-- The Fox derivative with respect to `τ` is `F - (1 + τ + ⋯ + τ ^ (q - 1))`. -/
@[simp]
theorem relationElement_apply_false :
    (relationElement k q F τ : Bool →₀ MonoidAlgebra k Γ) false =
      .single F 1 - ∑ i ∈ Finset.range q, .single (τ ^ i) 1 := by
  simp [relationElement, ← map_pow]

end Relation

section Maps

variable (k : Type u) {Γ : Type u} [CommRing k] [Monoid Γ] (q : ℕ) (F τ : Γ)

/-- The morphism `k[Γ] ⟶ k[Γ]²` that sends `1` to the vector of the Fox derivatives. -/
abbrev relationHom : leftRegular k Γ ⟶ free k Γ Bool :=
  leftRegularHom (free k Γ Bool) (relationElement k q F τ)

/-- The morphism from `k[Γ]²` to the augmentation ideal that sends the two basis vectors to `τ - 1`
and `F - 1`. -/
abbrev generatorHom : free k Γ Bool ⟶ augmentationIdeal k Γ :=
  freeLift k Γ (augmentationIdeal k Γ) fun b ↦ singleSub k Γ 1 (bif b then F else τ)

end Maps

section Resolution

variable (k : Type u) {Γ : Type u} [CommRing k] [Group Γ] {q : ℕ} {F τ : Γ}
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ)

/-- The composite of the two maps `k[Γ] ⟶ k[Γ]² ⟶ I` is zero if `F * τ = τ ^ q * F`. -/
@[reassoc (attr := simp)]
theorem relationHom_comp_generatorHom (h : F * τ = τ ^ q * F) :
    relationHom k q F τ ≫ generatorHom k F τ = 0 := by
  -- The elements `g - 1` are the values of a cocycle, the one of the identity morphism.
  have hc := mk_apply_mem_ker_d₁ (augmentationIdeal k Γ) h
    ((cocycles₁LinearEquivAugmentationIdealHom _).symm (𝟙 _))
  rw [cocycles₁LinearEquivAugmentationIdealHom_symm_apply,
    cocycles₁LinearEquivAugmentationIdealHom_symm_apply, LinearMap.mem_ker] at hc
  have h' : (generatorHom k F τ).hom (relationElement k q F τ) = 0 := by
    rw [hom_relationElement]
    simpa using hc
  refine (leftRegularHomEquiv _).injective ?_
  rw [leftRegularHom_comp, h', leftRegularHomEquiv_leftRegularHom, map_zero]

/-- The sequence `k[Γ] ⟶ k[Γ]² ⟶ I` for the augmentation ideal `I`, for elements `F` and `τ` with
`F * τ = τ ^ q * F`. -/
abbrev shortComplex (h : F * τ = τ ^ q * F) : ShortComplex (Rep.{u} k Γ) :=
  .mk (relationHom k q F τ) (generatorHom k F τ) (relationHom_comp_generatorHom k h)

private theorem epi_generatorHom : Epi (generatorHom k (e (.of true)) (e (.of false))) where
  left_cancellation {B} f g h := by
    -- Morphisms on the augmentation ideal are cocycles, and `τ` and `F` generate the group.
    refine (cocycles₁LinearEquivAugmentationIdealHom B).symm.injective
      (cocycles₁_ext_of_closure_eq_top (closure_pair_eq_top e) ?_)
    have hb (b : Bool) : f.hom (singleSub k Γ 1 (bif b then e (.of true) else e (.of false))) =
        g.hom (singleSub k Γ 1 (bif b then e (.of true) else e (.of false))) := by
      simpa using congrArg (fun φ ↦ φ.hom (.single b (.single 1 1))) h
    rintro _ (rfl | rfl)
    · simpa using hb false
    · simpa using hb true

private theorem mono_relationHom : Mono (relationHom k q (e (.of true)) (e (.of false))) := by
  refine (Rep.mono_iff_injective _).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦ ?_)
  have hb (b : Bool) : (x : MonoidAlgebra k Γ) *
      (relationElement k q (e (.of true)) (e (.of false)) : Bool →₀ MonoidAlgebra k Γ) b = 0 := by
    rw [← leftRegularHom_free_hom_apply, hx]
    exact zero_apply ..
  obtain rfl | hq := eq_or_ne q 0
  · -- For `q = 0` the Fox derivative with respect to `τ` is the unit `F`.
    have h := hb false
    rw [relationElement_apply_false, Finset.range_zero, Finset.sum_empty, sub_zero] at h
    exact ((Group.isUnit (e (.of true))).map (MonoidAlgebra.of k Γ)).mul_left_eq_zero.mp h
  · -- For `q ≠ 0` the element `τ ^ q` has infinite order, so `1 - τ ^ q` is not a zero divisor.
    have h := hb true
    rw [relationElement_apply_true, mul_sub, mul_one, sub_eq_zero] at h
    refine eq_zero_of_mul_single_eq_self_of_not_isOfFinOrder ?_ h.symm
    rw [isOfFinOrder_pow, not_or]
    refine ⟨fun hf ↦ not_isOfFinOrder_baumslagSolitar_of_false q 1 (Nat.cast_ne_zero.2 hq)
      one_ne_zero ?_, hq⟩
    simpa using e.symm.toMonoidHom.isOfFinOrder hf

/-- **The augmentation ideal of the tame group has two generators and one free relation**: the
sequence `0 → k[Γ] → k[Γ]² → I → 0` is exact. -/
theorem shortExact_shortComplex :
    (shortComplex k (of_true_mul_of_false e)).ShortExact where
  exact := by
    rw [ShortComplex.exact_iff_mono_cokernel_desc]
    let π := cokernel.π (relationHom k q (e (.of true)) (e (.of false)))
    have h0 : leftRegularHom _
        (π.hom (relationElement k q (e (.of true)) (e (.of false)))) = 0 := by
      rw [← leftRegularHom_comp, cokernel.condition]
    replace h0 : π.hom (relationElement k q (e (.of true)) (e (.of false))) = 0 := by
      rw [← leftRegularHomEquiv_leftRegularHom
        (π.hom (relationElement k q (e (.of true)) (e (.of false)))), h0, map_zero]
    -- The classes of the two basis vectors in the cokernel are the values of a cocycle `c`. Its
    -- morphism on the augmentation ideal is a retraction.
    rw [hom_relationElement, ← LinearMap.mem_ker] at h0
    obtain ⟨c, hf, ht⟩ := exists_cocycles₁_of_mem_ker_d₁ e _ h0
    have h : cokernel.desc _ _ (shortComplex k (of_true_mul_of_false e)).zero ≫
        cocycles₁LinearEquivAugmentationIdealHom _ c = 𝟙 _ := by
      rw [← cancel_epi π, cokernel.π_desc_assoc, Category.comp_id]
      refine free_ext k Γ _ _ _ fun b ↦ ?_
      cases b <;> simp [hf, ht, π]
    exact (SplitMono.mk _ h).mono
  mono_f := mono_relationHom k e
  epi_g := epi_generatorHom k e

instance (h : F * τ = τ ^ q * F) : Projective (shortComplex k h).X₁ :=
  inferInstanceAs (Projective (leftRegular k Γ))

instance (h : F * τ = τ ^ q * F) : Projective (shortComplex k h).X₂ :=
  inferInstanceAs (Projective (free k Γ Bool))

/-- **The free resolution of the trivial representation of the tame group**,
`0 → k[Γ] → k[Γ]² → k[Γ] → k → 0`. -/
-- The body is exposed so that the terms of the complex are `k[Γ]` and `k[Γ]²` by definition, as the
-- statements of the lemmas below require.
@[expose]
def projectiveResolution : ProjectiveResolution (trivial k Γ k) :=
  ProjectiveResolution.ofShortExact (augmentationSES_shortExact k Γ)
    (shortExact_shortComplex k e).projectiveResolution

/-- The augmentation of the resolution is the augmentation `k[Γ] ⟶ k`. -/
@[simp]
theorem projectiveResolution_π_f_zero :
    (projectiveResolution k e).π.f 0 = augmentation k Γ :=
  (ProjectiveResolution.ofShortExact_π_f_zero _ _).trans (augmentationSES_g k Γ)

/-- The first differential of the resolution sends the two basis vectors to `τ - 1` and `F - 1`. -/
@[simp]
theorem projectiveResolution_complex_d_one_zero :
    (projectiveResolution k e).complex.d 1 0 =
      generatorHom k (e (.of true)) (e (.of false)) ≫ augmentationι k Γ :=
  (ProjectiveResolution.ofShortExact_complex_d_one_zero _ _).trans
    (congrArg₂ (· ≫ ·) (shortComplex k (of_true_mul_of_false e)).resolutionπ_f_zero
      (augmentationSES_f k Γ))

/-- The second differential of the resolution sends `1` to the vector of the Fox derivatives. -/
@[simp]
theorem projectiveResolution_complex_d_two_one :
    (projectiveResolution k e).complex.d 2 1 =
      relationHom k q (e (.of true)) (e (.of false)) :=
  (ProjectiveResolution.ofShortExact_complex_d_succ_succ _ _ 1 0).trans
    (shortComplex k (of_true_mul_of_false e)).resolutionComplex_d_one_zero

/-- The resolution is zero in degrees at least three. -/
theorem isZero_projectiveResolution_complex_X_add_three (n : ℕ) :
    IsZero ((projectiveResolution k e).complex.X (n + 3)) :=
  -- By definition, this is the term of `(shortComplex k _).resolutionComplex` in degree `n + 2`.
  (shortComplex k (of_true_mul_of_false e)).isZero_resolutionComplex_X_add_two n

end Resolution

section Cohomology

variable {k Γ : Type u} [CommRing k] [Group Γ] {q : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ) (A : Rep.{u} k Γ)

include e in
/-- **The cohomology of the tame group is zero in degrees at least three.** -/
theorem isZero_groupCohomology_add_three (n : ℕ) : IsZero (groupCohomology A (n + 3)) :=
  IsZero.of_iso (ShortComplex.isZero_homology_of_isZero_X₂ _
      (((linearYoneda k (Rep k Γ)).obj A).map_isZero
        (isZero_projectiveResolution_complex_X_add_three k e n).op))
    (groupCohomologyIso A (n + 3) (projectiveResolution k e))

/-- The differential in degree one of the complex `Hom(P, A)`, for the resolution `P`, is the second
differential of the tame complex. A morphism from `k[Γ]²` is given by its values at the two basis
vectors, and a morphism from `k[Γ]` by its value at `1`. -/
theorem leftRegularHomEquiv_d (g : free k Γ Bool ⟶ A) :
    leftRegularHomEquiv A (((projectiveResolution k e).complex.linearYonedaObj k A).d 1 2 g) =
      d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false)))
        (g.hom (.single false (.single 1 1)), g.hom (.single true (.single 1 1))) := by
  have h : ((projectiveResolution k e).complex.linearYonedaObj k A).d 1 2 g =
      relationHom k q (e (.of true)) (e (.of false)) ≫ g :=
    (TauCeti.ChainComplex.linearYonedaObj_d_apply ..).trans
      (congrArg (· ≫ g) (projectiveResolution_complex_d_two_one k e))
  rw [h, leftRegularHom_comp, leftRegularHomEquiv_leftRegularHom, hom_relationElement]

/-- The cochain complex `Hom(P, A)` of the resolution `P`. -/
private abbrev cochains : CochainComplex (ModuleCat k) ℕ :=
  (projectiveResolution k e).complex.linearYonedaObj k A

private theorem cochains_d_two_three : (cochains e A).d 2 3 = 0 :=
  (((linearYoneda k (Rep k Γ)).obj A).map_isZero
    (isZero_projectiveResolution_complex_X_add_three k e 0).op).eq_of_tgt _ _

/-- The value at `1` of a morphism from `k[Γ]`, on the term of degree two of `Hom(P, A)`. -/
private def evalIso : (cochains e A).X 2 ≅ ModuleCat.of k A :=
  (leftRegularHomEquiv A).toModuleIso

private theorem map_range_cochains_d :
    (LinearMap.range ((cochains e A).d 1 2).hom).map
        ((evalIso e A).toLinearEquiv : (cochains e A).X 2 →ₗ[k] A) =
      LinearMap.range (d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false)))) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨_, (leftRegularHomEquiv_d e A g).symm⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    refine ⟨_, ⟨freeLift k Γ A fun i ↦ cond i b a, rfl⟩, (leftRegularHomEquiv_d e A _).trans ?_⟩
    simp

/-- The second cohomology of `Hom(P, A)`, as a quotient of `A`. -/
private def homologyIso₂ : (cochains e A).homology 2 ≅
    ModuleCat.of k (A ⧸ LinearMap.range (d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false))))) :=
  ((cochains e A).homologyEquivQuotOfOutgoingDEqZero (i := 1) (k := 3) (by simp) (by simp)
    (evalIso e A).toLinearEquiv (cochains_d_two_three e A) (map_range_cochains_d e A)).toModuleIso

@[reassoc]
private theorem homologyπ_comp_homologyIso₂_hom :
    (cochains e A).homologyπ 2 ≫ (homologyIso₂ e A).hom = (cochains e A).iCycles 2 ≫
      ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ (leftRegularHomEquiv A).toLinearMap) :=
  ModuleCat.hom_ext (LinearMap.ext fun z ↦
    (cochains e A).homologyEquivQuotOfOutgoingDEqZero_homologyπ (i := 1) (k := 3) (by simp)
      (by simp) (evalIso e A).toLinearEquiv (cochains_d_two_three e A) (map_range_cochains_d e A) z)

/-- **The second cohomology of the tame group** is the cokernel of the second differential
`(a, b) ↦ F a - (1 + τ + ⋯ + τ ^ (q - 1)) a + b - τ ^ q b` of the tame complex. -/
def groupCohomologyIso₂ : groupCohomology A 2 ≅
    ModuleCat.of k (A ⧸ LinearMap.range (d₁ q (A.ρ (e (.of true))) (A.ρ (e (.of false))))) :=
  groupCohomologyIso A 2 (projectiveResolution k e) ≪≫ homologyIso₂ e A

/-- The isomorphism `groupCohomologyIso₂` sends the class of a cocycle `f : k[Γ] ⟶ A` of the
resolution to the class of `f 1`. -/
@[reassoc]
theorem homologyπ_comp_groupCohomologyIso_inv_comp_groupCohomologyIso₂_hom :
    ((projectiveResolution k e).complex.linearYonedaObj k A).homologyπ 2 ≫
        (groupCohomologyIso A 2 (projectiveResolution k e)).inv ≫ (groupCohomologyIso₂ e A).hom =
      ((projectiveResolution k e).complex.linearYonedaObj k A).iCycles 2 ≫
        ModuleCat.ofHom (Submodule.mkQ _ ∘ₗ (leftRegularHomEquiv A).toLinearMap) := by
  rw [groupCohomologyIso₂, Iso.trans_hom, Iso.inv_hom_id_assoc, homologyπ_comp_homologyIso₂_hom]

variable {A} in
/-- The isomorphism `groupCohomologyIso₂` is natural in the representation. -/
@[reassoc]
theorem groupCohomologyIso₂_hom_naturality {B : Rep.{u} k Γ} (φ : A ⟶ B) :
    groupCohomology.map (MonoidHom.id Γ) φ 2 ≫ (groupCohomologyIso₂ e B).hom =
      (groupCohomologyIso₂ e A).hom ≫
        ModuleCat.ofHom (Submodule.mapQ _ _ φ.hom.toLinearMap (range_d₁_le_comap φ _ _)) := by
  simp only [groupCohomologyIso₂, Iso.trans_hom, Category.assoc]
  rw [TauCeti.Rep.groupCohomologyIso_hom_naturality_assoc]
  congr 1
  rw [← cancel_epi ((cochains e A).homologyπ 2), HomologicalComplex.homologyπ_naturality_assoc,
    homologyπ_comp_homologyIso₂_hom, homologyπ_comp_homologyIso₂_hom_assoc,
    HomologicalComplex.cyclesMap_i_assoc]
  congr 1
  -- The left side sends `f : k[Γ] ⟶ A` to the class of `(f ≫ φ) 1`, which is `φ (f 1)` by
  -- definition.
  refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_)
  exact congrArg (fun x ↦ Submodule.Quotient.mk (leftRegularHomEquiv B x))
    ((projectiveResolution k e).complex.linearYonedaObjMap_f_hom_apply k φ 2 f)

end Cohomology

/-- **The Euler characteristic of the cohomology of the tame group is zero**, for a
finite-dimensional representation over a field. -/
theorem finrank_H0_add_finrank_H2 {k Γ : Type u} [Field k] [Group Γ] {q : ℕ}
    (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ) (A : Rep.{u} k Γ)
    [FiniteDimensional k A] :
    finrank k (H0 A) + finrank k (H2 A) = finrank k (H1 A) := by
  rw [finrank_H1 e A, (H0Iso A).toLinearEquiv.finrank_eq,
    (groupCohomologyIso₂ e A).toLinearEquiv.finrank_eq]

end TauCeti.TameCohomology
