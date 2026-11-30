/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import TauCeti.RepresentationTheory.Induction.Exact
public import TauCeti.RepresentationTheory.OfMulAction.Coset.Lift
public import TauCeti.RepresentationTheory.Rep.AB
public import TauCeti.RepresentationTheory.Smooth.Colimits

/-!
# Smooth representations form a Grothendieck abelian category

Let `G` be a topological group with separately continuous multiplication and `A` a ring. Because
the inclusion `SmoothRep.ι : SmoothRep A G ⥤ Rep A G` preserves all colimits and finite limits,
exactness of filtered colimits passes from `Rep A G` to `SmoothRep A G`, giving `AB5` and `AB4`.

For every open subgroup `U` of `G`, the permutation representation `A[G ⧸ U]` is smooth, and any
vector `v` fixed by `U` defines a morphism `SmoothRep.cosetLift U v hU : A[G ⧸ U] ⟶ V` sending
the coset `U` to `v`. Over a commutative ring, this identifies `Hom(A[G ⧸ U], V)` with the
`U`-invariants `V^U` (`SmoothRep.cosetHomEquiv`). Since every smooth vector is fixed by some
open subgroup in any neighborhood basis `𝒰` of `1`, the family `{A[G ⧸ U]}_{U ∈ 𝒰}` is
separating, and its coproduct `∐ U ∈ 𝒰, A[G ⧸ U]` is a separator of `SmoothRep A G`. In
particular, when `G` is locally profinite, the coproduct over compact open subgroups is a
separator, and when `A` and `G` are `w`-small, `SmoothRep.{w} A G` is a Grothendieck abelian
category (`SmoothRep.isGrothendieckAbelian`).

Finally, over a commutative ring, algebraic induction `A[G] ⊗_{A[S]} -` from an open subgroup `S`
preserves smoothness (`Representation.isSmooth_ind_of_isOpen`) as well as exactness. Restricting
the `Rep` induction–restriction adjunction gives `SmoothRep.indResAdjunction` for open subgroups,
from which `SmoothRep.resFunctor A S` preserves injective objects.

## Main definitions

* `TauCeti.SmoothRep.cosetLift`: the morphism `A[G ⧸ U] ⟶ V` attached to a vector fixed by `U`.
* `TauCeti.SmoothRep.cosetHomEquiv`: `Hom_G(A[G ⧸ U], V) ≃ₗ[A] V^U` for commutative `A`.
* `TauCeti.SmoothRep.resFunctor`: restriction `SmoothRep A G ⥤ SmoothRep A S` to a subgroup `S`.
* `TauCeti.SmoothRep.indFunctor`: algebraic induction `SmoothRep A U ⥤ SmoothRep A G` from an
  open subgroup `U`.
* `TauCeti.SmoothRep.indResAdjunction`: the induction–restriction adjunction on smooth
  representations for an open subgroup.

## Main results

* `TauCeti.SmoothRep.ab5OfSize`, `TauCeti.SmoothRep.ab4OfSize`: `SmoothRep A G` satisfies AB5 and
  AB4 in every universe.
* `TauCeti.SmoothRep.isSeparator_coproduct_of_basis`,
  `TauCeti.SmoothRep.isSeparator_coproduct_compactOpen`: `∐ U ∈ 𝒰, A[G ⧸ U]` is a separator for
  any open-subgroup neighborhood basis `𝒰` of `1`, and in particular for compact open subgroups
  when `G` is locally profinite.
* `TauCeti.SmoothRep.isGrothendieckAbelian`: when `A` and `G` are `w`-small, `SmoothRep.{w} A G`
  is a Grothendieck abelian category.
* `Representation.isSmooth_ind_of_isOpen`: algebraic induction from an open subgroup preserves
  smoothness.
* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor`,
  `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_of_isOpen`: restriction to an open
  subgroup preserves injective smooth representations.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1–2.
* J. Bernstein, *Second adjointness for representations of p-adic reductive groups* (1987),
  §1.1–1.2, pp. 3–4.
-/

@[expose] public section

open CategoryTheory Limits Representation
open scoped MonoidAlgebra Topology

universe w w₁ w₂ u v

namespace Representation

section IndOpen

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- **Algebraic induction from an open subgroup preserves smoothness.** If `S ≤ G` is open and
`ρ` is a smooth `S`-representation, then the induced `G`-representation `A[G] ⊗_{A[S]} ρ` is
smooth. -/
theorem isSmooth_ind_of_isOpen (S : Subgroup G) (hS : IsOpen (S : Set G)) {V : Type w}
    [AddCommGroup V] [Module A V] (ρ : Representation A S V) [IsSmooth ρ] :
    IsSmooth (ind S.subtype ρ) := by
  refine isSmooth_iff_forall_mem_smoothVectors.2 fun x ↦ ?_
  have hle : iSup (fun s : G ↦ LinearMap.range (IndV.mk S.subtype ρ s)) ≤
      (ind S.subtype ρ).smoothVectors.toSubmodule := by
    refine iSup_le fun s ↦ ?_
    rintro _ ⟨a, rfl⟩
    refine mem_smoothVectors_iff.2 ?_
    let K : Subgroup S := ρ.stabilizer a
    have hKopen : IsOpen (K : Set S) := IsSmooth.isOpen_stabilizer a
    have hKGopen : IsOpen ((K.map S.subtype : Subgroup G) : Set G) :=
      hS.isOpenMap_subtypeVal _ hKopen
    let L : Subgroup G := (K.map S.subtype).map (MulAut.conj s⁻¹).toMonoidHom
    have hLpre : (L : Set G) = (fun g : G ↦ s * g * s⁻¹) ⁻¹' (K.map S.subtype : Set G) := by
      ext g
      refine ⟨fun ⟨y, hy, hyEq⟩ ↦ ?_, fun hg ↦ ⟨s * g * s⁻¹, hg, ?_⟩⟩
      · have hyeq : s⁻¹ * y * s = g := by simpa [MulAut.conj_apply] using hyEq
        simpa [← hyeq, mul_assoc] using hy
      · simp [mul_assoc]
    have hLopen : IsOpen (L : Set G) :=
      hLpre ▸ hKGopen.preimage ((continuous_mul_const s⁻¹).comp (continuous_const_mul s))
    have hLle : L ≤ (ind S.subtype ρ).stabilizer (IndV.mk S.subtype ρ s a) := by
      rintro g ⟨y, ⟨h, hh, rfl⟩, rfl⟩
      have ha : ρ h a = a := mem_stabilizer.1 hh
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, mem_stabilizer]
      exact (indV_mk_apply_eq_ind S.subtype ρ h s a).symm.trans (congrArg _ ha)
    exact Subgroup.isOpen_mono hLle hLopen
  rw [iSup_range_indV_mk_eq_top] at hle
  exact hle Submodule.mem_top

/-- Algebraic induction from an `OpenSubgroup` preserves smoothness. -/
instance isSmooth_ind_openSubgroup (U : OpenSubgroup G) {V : Type w}
    [AddCommGroup V] [Module A V] (ρ : Representation A U V) [IsSmooth ρ] :
    IsSmooth (ind (U : Subgroup G).subtype ρ) :=
  isSmooth_ind_of_isOpen (U : Subgroup G) U.isOpen ρ

end IndOpen

end Representation

namespace TauCeti

namespace SmoothRep

section AB

variable (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Colimits of shape `J` in `SmoothRep.{w} A G` are exact whenever colimits of shape `J` are
exact in `Rep.{w} A G` and `J` embeds in `w`. -/
theorem hasExactColimitsOfShape (J : Type w₁) [Category.{w₂} J] [UnivLE.{w₁, w}] [UnivLE.{w₂, w}]
    [HasColimitsOfShape J (SmoothRep.{w} A G)] [HasColimitsOfShape J (_root_.Rep.{w} A G)]
    [HasExactColimitsOfShape J (_root_.Rep.{w} A G)] :
    HasExactColimitsOfShape J (SmoothRep.{w} A G) := by
  have : PreservesColimitsOfSize.{w₂, w₁} (ι.{w} A G) :=
    preservesColimitsOfSize_of_univLE.{w, w, w₂, w₁} _
  have : PreservesFiniteLimits (ι.{w} A G) := ObjectProperty.preservesFiniteLimits_ι _
  exact HasExactColimitsOfShape.domain_of_functor J (ι.{w} A G)

/-- **Smooth representations satisfy AB5**: filtered colimits exist and are exact in every
universe. -/
instance ab5OfSize : AB5OfSize.{w, w} (SmoothRep.{w} A G) where
  ofShape J _ _ := by
    have : HasExactColimitsOfShape J (_root_.Rep.{w} A G) :=
      (TauCeti.Rep.ab5.{w} A G).ofShape J
    exact hasExactColimitsOfShape A G J

/-- **Smooth representations satisfy AB4**: coproducts are exact in every universe. -/
instance ab4OfSize : AB4OfSize.{w} (SmoothRep.{w} A G) := by
  have : HasFiniteBiproducts (SmoothRep.{w} A G) := Abelian.hasFiniteBiproducts
  exact AB4.of_AB5 _

/-- `SmoothRep.{w} A G` has coproducts indexed by any `w`-small type. -/
instance hasColimitsOfShape_discrete (ι : Type*) [Small.{w} ι] :
    HasColimitsOfShape (Discrete ι) (SmoothRep.{w} A G) :=
  have : HasColimitsOfShape (Discrete (Shrink.{w} ι)) (SmoothRep.{w} A G) :=
    (SmoothRep.hasColimitsOfSize.{w} A G).has_colimits_of_shape _
  Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} ι)).symm

end AB

section Cosets

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- For a vector `v` of a smooth representation `V` fixed by an open subgroup `U`, the canonical
morphism `A[G ⧸ U] ⟶ V` sending the basis vector of the coset `U` to `v`. -/
noncomputable def cosetLift (U : OpenSubgroup G) {V : SmoothRep.{max u v} A G} (v : V.obj)
    (hU : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) :
    of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V :=
  ObjectProperty.homMk (_root_.Rep.ofHom (V.obj.ρ.cosetLift (U : Subgroup G) v hU))

@[simp]
theorem cosetLift_hom_hom_apply (U : OpenSubgroup G) {V : SmoothRep.{max u v} A G} (v : V.obj)
    (hU : (U : Subgroup G) ≤ V.obj.ρ.stabilizer v) (g : G) (c : A) :
    (cosetLift U v hU).hom.hom (MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) c) =
      c • V.obj.ρ g v :=
  Representation.cosetLift_single _ _ _ _ _

end Cosets

section CommCosets

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- **Universal property of `A[G ⧸ U]` in `SmoothRep`**: morphisms `A[G ⧸ U] ⟶ V` correspond
`A`-linearly to the `U`-invariant vectors `V^U`, via evaluation at the coset `U`. -/
noncomputable def cosetHomEquiv (U : OpenSubgroup G) (V : SmoothRep.{max u v} A G) :
    (of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) ≃ₗ[A]
      Representation.invariants (V.obj.ρ.comp (U : Subgroup G).subtype) where
  toFun f := V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G) f.hom.hom
  map_add' f g :=
    map_add (V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)) f.hom.hom g.hom.hom
  map_smul' r f :=
    map_smul (V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)) r f.hom.hom
  invFun v := ObjectProperty.homMk
    (_root_.Rep.ofHom ((V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)).symm v))
  left_inv f := ObjectProperty.hom_ext _ <| _root_.Rep.hom_ext <|
    (V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)).left_inv f.hom.hom
  right_inv v :=
    (V.obj.ρ.ofMulActionQuotientMapEquiv (U : Subgroup G)).right_inv v

@[simp]
theorem coe_cosetHomEquiv_apply (U : OpenSubgroup G) (V : SmoothRep.{max u v} A G)
    (f : of (ofMulAction A G (G ⧸ (U : Subgroup G))) ⟶ V) :
    (cosetHomEquiv U V f : V.obj) =
      f.hom.hom (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1) :=
  Representation.coe_ofMulActionQuotientMapEquiv_apply V.obj.ρ (U : Subgroup G) f.hom.hom

@[simp]
theorem cosetHomEquiv_symm_apply_single (U : OpenSubgroup G) (V : SmoothRep.{max u v} A G)
    (v : Representation.invariants (V.obj.ρ.comp (U : Subgroup G).subtype)) (g : G) (c : A) :
    ((cosetHomEquiv U V).symm v).hom.hom (MonoidAlgebra.single (g : G ⧸ (U : Subgroup G)) c) =
      c • V.obj.ρ g v :=
  Representation.ofMulActionQuotientMapEquiv_symm_apply_single
    V.obj.ρ (U : Subgroup G) v g c

end CommCosets

section SmallHelpers

variable (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G]

private theorem small_openSubgroup [Small.{w} G] :
    Small.{w} (OpenSubgroup G) :=
  small_of_injective
    (SetLike.coe_injective : Function.Injective fun U : OpenSubgroup G ↦ (U : Set G))

private theorem small_monoidAlgebra_quotient [Small.{w} A] [Small.{w} G] (U : OpenSubgroup G) :
    Small.{w} (MonoidAlgebra A (G ⧸ (U : Subgroup G))) := by
  have : Small.{w} (G ⧸ (U : Subgroup G)) :=
    small_of_surjective QuotientGroup.mk_surjective
  exact small_of_injective
    (DFunLike.coe_injective.comp MonoidAlgebra.coeff_injective :
      Function.Injective fun f : MonoidAlgebra A (G ⧸ (U : Subgroup G)) ↦
        (f.coeff : (G ⧸ (U : Subgroup G)) → A))

private noncomputable def shrinkCosetRep [Small.{w} A] [Small.{w} G] (U : OpenSubgroup G) :
    haveI := small_monoidAlgebra_quotient.{w} A G U
    Representation A G (Shrink.{w} (MonoidAlgebra A (G ⧸ (U : Subgroup G)))) :=
  letI := small_monoidAlgebra_quotient.{w} A G U
  let e := Shrink.linearEquiv.{w} A (MonoidAlgebra A (G ⧸ (U : Subgroup G)))
  { toFun g := e.symm.toLinearMap ∘ₗ ofMulAction A G (G ⧸ (U : Subgroup G)) g ∘ₗ e.toLinearMap
    map_one' := LinearMap.ext fun x ↦ by simp
    map_mul' g h := LinearMap.ext fun x ↦ by simp }

end SmallHelpers

section Separator

variable (A : Type u) [Ring A] (G : Type v) [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

/-- Any cofinal family of open subgroups gives a separating family `{A[G ⧸ U_i]}` in
`SmoothRep.{max u v} A G`. -/
theorem isSeparating_of_cofinal {κ : Type*} (U : κ → OpenSubgroup G)
    (hU : ∀ K : OpenSubgroup G, ∃ i, U i ≤ K) :
    ObjectProperty.IsSeparating (C := SmoothRep.{max u v} A G)
      (.ofObj fun i ↦ of (ofMulAction A G (G ⧸ (U i : Subgroup G)))) := by
  rw [Preadditive.isSeparating_iff]
  intro X Y f hf
  refine ObjectProperty.hom_ext _ <| _root_.Rep.hom_ext <|
    Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  obtain ⟨i, hle⟩ := hU ⟨X.obj.ρ.stabilizer x, IsSmooth.isOpen_stabilizer x⟩
  let h : of (ofMulAction A G (G ⧸ (U i : Subgroup G))) ⟶ X := cosetLift (U i) x hle
  have h0 : h ≫ f = 0 := hf _ (ObjectProperty.ofObj_apply _ i) h
  have happ : (h ≫ f).hom.hom
      (MonoidAlgebra.single ((1 : G) : G ⧸ (U i : Subgroup G)) 1) = 0 := by
    rw [h0]
    rfl
  rw [ObjectProperty.FullSubcategory.comp_hom, _root_.Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, cosetLift_hom_hom_apply, map_one,
    one_apply_eq_self, one_smul] at happ
  exact happ

/-- Any neighborhood basis of `1` consisting of open subgroups yields a separating family
`{A[G ⧸ U_i]}` in `SmoothRep.{max u v} A G`. -/
theorem isSeparating_of_basis {κ : Type*} (p : κ → Prop) (U : κ → OpenSubgroup G)
    (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ ((U i : Subgroup G) : Set G)) :
    ObjectProperty.IsSeparating (C := SmoothRep.{max u v} A G)
      (.ofObj fun i : Subtype p ↦ of (ofMulAction A G (G ⧸ (U i.val : Subgroup G)))) :=
  isSeparating_of_cofinal A G (fun i : Subtype p ↦ U i.val) fun K ↦ by
    obtain ⟨i, hi, hsub⟩ := hU.mem_iff.1 (K.isOpen.mem_nhds (one_mem _))
    exact ⟨⟨i, hi⟩, hsub⟩

/-- **Basis generator of `SmoothRep A G`**: for any small neighborhood basis `𝒰` of `1` by open
subgroups, the coproduct `∐ U ∈ 𝒰, A[G ⧸ U]` is a separator of `SmoothRep.{max u v} A G`. -/
theorem isSeparator_coproduct_of_basis {κ : Type*} (p : κ → Prop) (U : κ → OpenSubgroup G)
    (hU : (𝓝 (1 : G)).HasBasis p fun i ↦ ((U i : Subgroup G) : Set G))
    [Small.{max u v} (Subtype p)] :
    IsSeparator (C := SmoothRep.{max u v} A G)
      (∐ fun i : Subtype p ↦ of (ofMulAction A G (G ⧸ (U i.val : Subgroup G)))) :=
  (isSeparating_of_basis A G p U hU).isSeparator_coproduct

instance hasColimitsOfShape_openSubgroup [Small.{w} G] :
    HasColimitsOfShape (Discrete (OpenSubgroup G)) (SmoothRep.{w} A G) :=
  have : Small.{w} (OpenSubgroup G) := small_openSubgroup G
  hasColimitsOfShape_discrete A G (OpenSubgroup G)

instance hasColimitsOfShape_compactOpenSubgroup [Small.{w} G] :
    HasColimitsOfShape (Discrete {U : OpenSubgroup G // IsCompact (U : Set G)})
      (SmoothRep.{w} A G) :=
  have : Small.{w} (OpenSubgroup G) := small_openSubgroup G
  hasColimitsOfShape_discrete A G {U : OpenSubgroup G // IsCompact (U : Set G)}

/-- **Compact open generator for locally profinite groups**: when `G` is locally profinite, the
coproduct `∐ U, A[G ⧸ U]` over all compact open subgroups `U` is a separator of
`SmoothRep.{max u v} A G`. -/
theorem isSeparator_coproduct_compactOpen [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] :
    IsSeparator (C := SmoothRep.{max u v} A G)
      (∐ fun U : {U : OpenSubgroup G // IsCompact (U : Set G)} ↦
        of (ofMulAction A G (G ⧸ (U.val : Subgroup G)))) := by
  have : Small.{max u v} (OpenSubgroup G) := small_openSubgroup G
  exact isSeparator_coproduct_of_basis A G (fun U : OpenSubgroup G ↦ IsCompact (U : Set G)) id
    NonarchimedeanGroup.nhds_one_hasBasis_isCompact_openSubgroup

/-- The coproduct `∐ U, A[G ⧸ U]` over all open subgroups `U` is a separator of
`SmoothRep.{max u v} A G`. -/
theorem isSeparator_coproduct_openSubgroup :
    IsSeparator (C := SmoothRep.{max u v} A G)
      (∐ fun U : OpenSubgroup G ↦ of (ofMulAction A G (G ⧸ (U : Subgroup G)))) := by
  have : Small.{max u v} (OpenSubgroup G) := small_openSubgroup G
  exact (isSeparating_of_cofinal A G id fun K ↦ ⟨K, le_rfl⟩).isSeparator_coproduct

private theorem shrinkCosetRep_isSmooth [Small.{w} A] [Small.{w} G] (U : OpenSubgroup G) :
    IsSmooth (shrinkCosetRep.{w} A G U) := by
  have := small_monoidAlgebra_quotient.{w} A G U
  let e : Representation.Equiv (shrinkCosetRep.{w} A G U)
      (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
    Representation.Equiv.mk (Shrink.linearEquiv.{w} A _) fun g ↦
      LinearMap.ext fun x ↦ by simp [shrinkCosetRep]
  exact e.isSmooth_iff.2 inferInstance

instance hasSeparator [Small.{w} A] [Small.{w} G] : HasSeparator (SmoothRep.{w} A G) := by
  have : Small.{w} (OpenSubgroup G) := small_openSubgroup G
  let F (U : OpenSubgroup G) : SmoothRep.{w} A G :=
    @of _ _ _ _ _ _ _ _ (shrinkCosetRep.{w} A G U) (shrinkCosetRep_isSmooth A G U)
  refine ⟨∐ F, ObjectProperty.IsSeparating.isSeparator_coproduct ?_⟩
  rw [Preadditive.isSeparating_iff]
  intro X Y f hf
  refine ObjectProperty.hom_ext _ <| _root_.Rep.hom_ext <|
    Representation.IntertwiningMap.ext <| LinearMap.ext fun x ↦ ?_
  let U : OpenSubgroup G := ⟨X.obj.ρ.stabilizer x, IsSmooth.isOpen_stabilizer x⟩
  have := small_monoidAlgebra_quotient.{w} A G U
  let e := Shrink.linearEquiv.{w} A (MonoidAlgebra A (G ⧸ (U : Subgroup G)))
  let equiv :
      (shrinkCosetRep.{w} A G U).IntertwiningMap (ofMulAction A G (G ⧸ (U : Subgroup G))) :=
    ⟨e.toLinearMap, fun g ↦ LinearMap.ext fun v ↦ by
      change e (e.symm (ofMulAction A G (G ⧸ (U : Subgroup G)) g (e v))) =
        ofMulAction A G (G ⧸ (U : Subgroup G)) g (e v)
      exact e.apply_symm_apply _⟩
  let h : F U ⟶ X :=
    ObjectProperty.homMk
      (_root_.Rep.ofHom ((X.obj.ρ.cosetLift (U : Subgroup G) x le_rfl).comp equiv))
  have h0 : h ≫ f = 0 := hf (F U) (ObjectProperty.ofObj_apply F U) h
  have happ : (h ≫ f).hom.hom
      (e.symm (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)) = 0 := by
    rw [h0]
    rfl
  rw [ObjectProperty.FullSubcategory.comp_hom, _root_.Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply] at happ
  change f.hom.hom (X.obj.ρ.cosetLift (U : Subgroup G) x le_rfl
    (e (e.symm (MonoidAlgebra.single ((1 : G) : G ⧸ (U : Subgroup G)) 1)))) = 0 at happ
  rw [e.apply_symm_apply, Representation.cosetLift_single, map_one, one_apply_eq_self,
    one_smul] at happ
  exact happ

/-- **Smooth representations form a Grothendieck abelian category**, whenever `A` and `G` are
`w`-small (in particular in `SmoothRep.{max u v} A G`). -/
instance isGrothendieckAbelian [Small.{w} A] [Small.{w} G] :
    IsGrothendieckAbelian.{w} (SmoothRep.{w} A G) where

end Separator

section Res

variable (A : Type u) [Ring A] {G : Type v} [Group G] [TopologicalSpace G]

/-- Restriction of smooth representations to a subgroup `S ≤ G`. -/
noncomputable def resFunctor (S : Subgroup G) : SmoothRep.{w} A G ⥤ SmoothRep.{w} A S :=
  ObjectProperty.lift _ (ι.{w} A G ⋙ _root_.Rep.resFunctor S.subtype)
    fun V ↦ show IsSmooth (V.obj.ρ.comp S.subtype) from inferInstance

variable {A}

@[simp]
theorem resFunctor_obj_obj (S : Subgroup G) (V : SmoothRep.{w} A G) :
    ((resFunctor.{w} A S).obj V).obj = (_root_.Rep.resFunctor S.subtype).obj V.obj :=
  rfl

@[simp]
theorem resFunctor_map_hom (S : Subgroup G) {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    ((resFunctor.{w} A S).map f).hom = ((_root_.Rep.resFunctor S.subtype).map f.hom) :=
  rfl

section ExactRes

variable [SeparatelyContinuousMul G]

instance (S : Subgroup G) : (resFunctor.{w} A S).Additive where

instance (S : Subgroup G) :
    PreservesFiniteLimits (resFunctor.{w} A S) := by
  have : PreservesFiniteLimits (ι.{w} A G) := ObjectProperty.preservesFiniteLimits_ι _
  have : PreservesFiniteLimits (resFunctor.{w} A S ⋙ ι.{w} A S) :=
    inferInstanceAs (PreservesFiniteLimits (ι.{w} A G ⋙ _root_.Rep.resFunctor S.subtype))
  exact ⟨fun J _ _ ↦ ⟨fun {F} ↦
    preservesLimit_of_reflects_of_preserves (resFunctor.{w} A S) (ι.{w} A S)⟩⟩

instance (S : Subgroup G) :
    PreservesFiniteColimits (resFunctor.{w} A S) := by
  have : PreservesFiniteColimits (ι.{w} A G) := ObjectProperty.preservesFiniteColimits_ι _
  have : PreservesFiniteColimits (resFunctor.{w} A S ⋙ ι.{w} A S) :=
    inferInstanceAs (PreservesFiniteColimits (ι.{w} A G ⋙ _root_.Rep.resFunctor S.subtype))
  exact ⟨fun J _ _ ↦ ⟨fun {F} ↦
    preservesColimit_of_reflects_of_preserves (resFunctor.{w} A S) (ι.{w} A S)⟩⟩

instance (S : Subgroup G) : (resFunctor.{w} A S).PreservesHomology :=
  Functor.preservesHomologyOfExact _

instance (S : Subgroup G) : (resFunctor.{w} A S).PreservesMonomorphisms :=
  inferInstance

instance (S : Subgroup G) : (resFunctor.{w} A S).PreservesEpimorphisms :=
  inferInstance

end ExactRes

end Res

section CommInd

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]

instance (S : Subgroup G) : (resFunctor.{w} A S).Linear A where

variable (A) in
/-- Algebraic induction of smooth representations from an open subgroup `U ≤ G`. -/
noncomputable def indFunctor (U : OpenSubgroup G) :
    SmoothRep.{w} A U ⥤ SmoothRep.{max w v u} A G :=
  ObjectProperty.lift _ (ι.{w} A U ⋙ _root_.Rep.indFunctor A (U : Subgroup G).subtype)
    fun V ↦ show IsSmooth (Representation.ind (U : Subgroup G).subtype V.obj.ρ) from inferInstance

@[simp]
theorem indFunctor_obj_obj (U : OpenSubgroup G) (V : SmoothRep.{w} A U) :
    ((indFunctor.{w} A U).obj V).obj =
      (_root_.Rep.indFunctor A (U : Subgroup G).subtype).obj V.obj :=
  rfl

@[simp]
theorem indFunctor_map_hom (U : OpenSubgroup G) {V W : SmoothRep.{w} A U} (f : V ⟶ W) :
    ((indFunctor.{w} A U).map f).hom =
      ((_root_.Rep.indFunctor A (U : Subgroup G).subtype).map f.hom) :=
  rfl

instance (U : OpenSubgroup G) : (indFunctor.{w} A U).Additive where
  map_add {_ _} f g := ObjectProperty.hom_ext _ <| by
    change (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype).map (f.hom + g.hom) =
      (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype).map f.hom +
      (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype).map g.hom
    exact (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype).map_add

instance (U : OpenSubgroup G) :
    PreservesFiniteLimits (indFunctor.{w} A U) := by
  have : PreservesFiniteLimits (ι.{w} A U) := ObjectProperty.preservesFiniteLimits_ι _
  have : PreservesFiniteLimits (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype) :=
    inferInstance
  have : PreservesFiniteLimits (indFunctor.{w} A U ⋙ ι.{max w v u} A G) :=
    inferInstanceAs
      (PreservesFiniteLimits (ι.{w} A U ⋙ _root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype))
  exact ⟨fun J _ _ ↦ ⟨fun {F} ↦
    preservesLimit_of_reflects_of_preserves (indFunctor.{w} A U) (ι.{max w v u} A G)⟩⟩

instance (U : OpenSubgroup G) :
    PreservesFiniteColimits (indFunctor.{w} A U) := by
  have : PreservesFiniteColimits (ι.{w} A U) := ObjectProperty.preservesFiniteColimits_ι _
  have : PreservesFiniteColimits (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype) :=
    inferInstance
  have : PreservesFiniteColimits (indFunctor.{w} A U ⋙ ι.{max w v u} A G) :=
    inferInstanceAs
      (PreservesFiniteColimits
        (ι.{w} A U ⋙ _root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype))
  exact ⟨fun J _ _ ↦ ⟨fun {F} ↦
    preservesColimit_of_reflects_of_preserves (indFunctor.{w} A U) (ι.{max w v u} A G)⟩⟩

instance (U : OpenSubgroup G) : (indFunctor.{w} A U).PreservesHomology :=
  Functor.preservesHomologyOfExact _

instance preservesMonomorphisms_indFunctor (U : OpenSubgroup G) :
    (indFunctor.{w} A U).PreservesMonomorphisms := by
  have : (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype).PreservesMonomorphisms :=
    inferInstance
  exact ⟨fun {X Y} f _ ↦ (ι.{max w v u} A G).mono_of_mono_map
    (Functor.map_mono (_root_.Rep.indFunctor.{w} A (U : Subgroup G).subtype) ((ι.{w} A U).map f))⟩

instance (U : OpenSubgroup G) : (indFunctor.{w} A U).PreservesEpimorphisms :=
  inferInstance

variable (A) in
/-- **Frobenius reciprocity for smooth induction from an open subgroup**: algebraic induction
`A[G] ⊗_{A[U]} -` is left adjoint to restriction `SmoothRep A G ⥤ SmoothRep A U`. -/
noncomputable def indResAdjunction (U : OpenSubgroup G) :
    indFunctor.{max w v u} A U ⊣ resFunctor.{max w v u} A (U : Subgroup G) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        ((ObjectProperty.fullyFaithfulι _).homEquiv.trans
          ((_root_.Rep.indResAdjunction.{max w v u} A (U : Subgroup G).subtype).homEquiv
            X.obj Y.obj)).trans
          (ObjectProperty.fullyFaithfulι _).homEquiv.symm
      homEquiv_naturality_left_symm {X₁ X₂ Y} f g := by
        apply (ι _ _).map_injective
        exact (_root_.Rep.indResAdjunction.{max w v u} A
          (U : Subgroup G).subtype).homEquiv_naturality_left_symm f.hom g.hom
      homEquiv_naturality_right {X Y₁ Y₂} f g := by
        apply (ι _ _).map_injective
        exact (_root_.Rep.indResAdjunction.{max w v u} A
          (U : Subgroup G).subtype).homEquiv_naturality_right f.hom g.hom }

variable (A) in
/-- **Restriction to an `OpenSubgroup` preserves injective smooth representations.** -/
instance preservesInjectiveObjects_resFunctor (U : OpenSubgroup G) :
    (resFunctor.{max w v u} A (U : Subgroup G)).PreservesInjectiveObjects :=
  have : (indFunctor.{max w v u} A U).PreservesMonomorphisms :=
    preservesMonomorphisms_indFunctor.{max w v u} U
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (indResAdjunction.{w} A U)

variable (A) in
/-- **Restriction to an open subgroup preserves injective smooth representations**: algebraic
induction is exact and preserves smoothness. -/
theorem preservesInjectiveObjects_resFunctor_of_isOpen (S : Subgroup G)
    (hS : IsOpen (S : Set G)) :
    (resFunctor.{max w v u} A S).PreservesInjectiveObjects :=
  preservesInjectiveObjects_resFunctor A ⟨S, hS⟩

end CommInd

end SmoothRep

end TauCeti
