/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.RepresentationTheory.Irreducible.Quotient
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated

/-!
# Jacquet modules of finitely generated representations

Let `N` be a normal subgroup of a topological group `P` and `φ : M → P` a continuous homomorphism
with `P = φ(M) N`, for instance the inclusion of a Levi factor of a parabolic subgroup `P = M ⋉ N`.
If a smooth representation `V` of `P` is finitely generated, so is its Jacquet module `V_N` as a
representation of `M`, since `N` acts trivially on it.

If `P` is a subgroup of `G` with `G = P C` for a compact set `C`, a finitely generated smooth
representation of `G` is finitely generated over `P`
(`Representation.finite_asModule_comp_subtype_of_isCompact`), so its Jacquet module is finitely
generated over `M`. For a parabolic subgroup of a `p`-adic reductive group the Iwasawa
decomposition gives such a `C`.

The second half of the file starts from a quotient homomorphism `φ : P → M` with kernel `N`, for
instance the projection of a parabolic subgroup onto its Levi quotient, instead of a map `M → P`.
A finitely generated smooth representation of `P` with nonzero Jacquet module `X_N` then has an
irreducible quotient on which `N` acts trivially. If `P` is a cocompact subgroup of `G`, Frobenius
reciprocity turns this into an embedding of an irreducible smooth representation of `G` into a
parabolically induced representation.

The coefficients are an arbitrary commutative ring.

## Main results

* `TauCeti.SmoothRep.finite_asModule_jacquetFunctor`: for `V` finitely generated over `P`.
* `TauCeti.SmoothRep.finite_asModule_jacquetFunctor_resFunctor`: for `V` finitely generated over
  `G = P C`.
* `TauCeti.SmoothRep.exists_surjective_intertwiningMap_charTwist`: a nonzero Jacquet module of a
  finitely generated representation has an irreducible quotient.
* `TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd`: if `G ⧸ P` is compact, an
  irreducible smooth representation of `G` with a nonzero Jacquet module embeds into the parabolic
  induction of an irreducible representation of `M`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.2, pp. 33–34, and Theorem 3.3.1, p. 35.
-/

public section

open CategoryTheory Representation Topology
open scoped MonoidAlgebra Pointwise
open TauCeti.ContinuousMonoidHom (subgroupSubtype)

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} [CommRing A] {M : Type v'} [Group M] [TopologicalSpace M]

/-- **The Jacquet module of a finitely generated representation is finitely generated.** If
`P = φ(M) N` and the smooth representation `V` is finitely generated over `A[P]`, then `V_N` is
finitely generated over `A[M]`, by the classes of generators of `V`. -/
theorem finite_asModule_jacquetFunctor {P : Type v} [Group P] [TopologicalSpace P]
    [SeparatelyContinuousMul P] {N : Subgroup P} [N.Normal] {φ : M →ₜ* P}
    (hφ : (φ : M →* P).range ⊔ N = ⊤) (V : SmoothRep.{w} A P)
    [Module.Finite A[P] V.obj.ρ.asModule] :
    Module.Finite A[M] ((jacquetFunctor A N φ).obj V).obj.ρ.asModule := by
  have : Module.Finite A[P] (V.obj.ρ.toCoinvariants N).asModule :=
    finite_asModule_of_surjective (V.obj.ρ.toCoinvariantsMkQ N) (Coinvariants.mk_surjective _)
  rw [jacquetFunctor_obj_obj_ρ]
  -- `N` acts trivially on `V_N`, so each vector has a single translate by `N`.
  refine (V.obj.ρ.toCoinvariants N).finite_asModule_comp_of_finite_image (φ : M →* P)
    (C := (N : Set P)) (fun p ↦ ?_) fun x ↦ (Set.finite_singleton x).subset ?_
  · obtain ⟨_, ⟨m, rfl⟩, n, hn, h⟩ := Subgroup.mem_sup_of_normal_right.1 (hφ ▸ Subgroup.mem_top p)
    exact ⟨m, n, hn, h⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact isTrivial_apply ((V.obj.ρ.toCoinvariants N).comp N.subtype) ⟨n, hn⟩ x

/-- **Jacquet modules preserve finite generation.** Let `P` be a subgroup of `G` with `G = P C` for
a compact set `C`, and let `P = φ(M) N`. If the smooth representation `V` of `G` is finitely
generated over `A[G]`, then the Jacquet module `V_N` is finitely generated over `A[M]`. -/
theorem finite_asModule_jacquetFunctor_resFunctor {G : Type v} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {P : Subgroup G} {C : Set G} (hC : IsCompact C)
    (hPC : (P : Set G) * C = Set.univ) {N : Subgroup P} [N.Normal] {φ : M →ₜ* P}
    (hφ : (φ : M →* P).range ⊔ N = ⊤) (V : SmoothRep.{w} A G)
    [Module.Finite A[G] V.obj.ρ.asModule] :
    Module.Finite A[M]
      ((resFunctor A (subgroupSubtype P) ⋙ jacquetFunctor A N φ).obj V).obj.ρ.asModule :=
  have : Module.Finite A[P] ((resFunctor A (subgroupSubtype P)).obj V).obj.ρ.asModule :=
    -- The restriction to `P` is by definition the same module, on which `P` acts by
    -- `V.obj.ρ.comp P.subtype`.
    V.obj.ρ.finite_asModule_comp_subtype_of_isCompact hC hPC
  finite_asModule_jacquetFunctor hφ ((resFunctor A (subgroupSubtype P)).obj V)

/-- **Irreducible quotients of Jacquet modules.** Let `φ : P → M` be a quotient homomorphism with
kernel `N`, and let `X` be a finitely generated smooth representation of `P` with `X_N ≠ 0`. Then
the Jacquet module `X_N` has an irreducible quotient. The statement allows a twist by a smooth
character `δ` of `P` that is trivial on `N`: there are an irreducible smooth representation `σ` of
`M` and a surjection from `X` to `δ ⊗ σ`, with `σ` inflated to `P`. -/
theorem exists_surjective_intertwiningMap_charTwist {P : Type v} [Group P] [TopologicalSpace P]
    [SeparatelyContinuousMul P] {φ : P →ₜ* M} (hφ : IsQuotientMap φ) {δ : P →* Aˣ}
    (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1) (X : SmoothRep.{w} A P)
    [Module.Finite A[P] X.obj.ρ.asModule]
    [Nontrivial (Coinvariants (X.obj.ρ.comp (φ : P →* M).ker.subtype))] :
    ∃ (σ : SmoothRep.{w} A M) (_ : IsSimpleOrder (Subrepresentation σ.obj.ρ))
      (π : X.obj.ρ.IntertwiningMap (charTwist δ (σ.obj.ρ.comp (φ : P →* M)))),
      Function.Surjective π := by
  let N := (φ : P →* M).ker
  have : Module.Finite A[P] (X.obj.ρ.toCoinvariants N).asModule :=
    finite_asModule_of_surjective (X.obj.ρ.toCoinvariantsMkQ N) (Coinvariants.mk_surjective _)
  obtain ⟨T, hT⟩ := IsCoatomic.exists_coatom (Subrepresentation (X.obj.ρ.toCoinvariants N))
  let π : X.obj.ρ.IntertwiningMap T.quotient := T.mkQ.comp (X.obj.ρ.toCoinvariantsMkQ N)
  have hπ : Function.Surjective π := T.mkQ_surjective.comp (Coinvariants.mk_surjective _)
  -- `N` acts trivially on the twist of this quotient by `δ⁻¹`, so the `P`-action descends to `M`.
  let θ := charTwist δ⁻¹ T.quotient
  have : IsTrivial (θ.comp N.subtype) := ⟨fun n ↦ LinearMap.ext fun x ↦ by
    obtain ⟨y, rfl⟩ := T.mkQ_surjective x
    have h : T.quotient (n : P) (T.mkQ y) = T.mkQ y :=
      (T.mkQ.isIntertwining _ _ (n : P) y).symm.trans
        (congrArg T.mkQ (isTrivial_apply ((X.obj.ρ.toCoinvariants N).comp N.subtype) n y))
    have hn : δ⁻¹ (n : P) = 1 := by rw [inv_apply, hδφ n n.property, inv_one]
    refine (charTwist_apply_apply δ⁻¹ T.quotient (n : P) _).trans ?_
    rw [hn, h, Units.val_one, one_smul, LinearMap.id_apply]⟩
  let e := QuotientGroup.quotientKerEquivOfSurjective (φ : P →* M) hφ.surjective
  let τ : Representation A M _ := (θ.ofQuotient N).comp (e.symm : M →* P ⧸ N)
  have he (p : P) : e.symm (φ p) = (p : P ⧸ N) :=
    QuotientGroup.quotientKerEquivOfSurjective_symm_apply (φ : P →* M) hφ.surjective p
  have hτ : τ.comp (φ : P →* M) = θ := MonoidHom.ext fun p ↦ LinearMap.ext fun x ↦
    (congrArg (θ.ofQuotient N · x) (he p)).trans (θ.ofQuotient_coe_apply N p x)
  have : IsSmooth T.quotient := .of_surjective π hπ
  have : IsSmooth (τ.comp (φ : P →* M)) := hτ ▸ (hδ.inv.isSmooth_charTwist_iff _).mpr this
  have : IsSmooth τ := .of_comp_isCoinducing (φ := (φ : P →* M)) hφ.isCoinducing
  have : IsSimpleOrder (Subrepresentation (τ.comp (φ : P →* M))) :=
    hτ ▸ (subrepresentationCharTwistOrderIso δ⁻¹ T.quotient).isSimpleOrder_iff.mpr
      (Subrepresentation.isSimpleOrder_quotient_iff_isCoatom.mpr hT)
  have hT' : charTwist δ (τ.comp (φ : P →* M)) = T.quotient := by
    rw [hτ, charTwist_charTwist_inv]
  exact ⟨.of τ, ((φ : P →* M).resSubrepresentationOrderIso τ
    (hφ.surjective.range_comp τ).ge).isSimpleOrder_iff.mp ‹_›,
    ⟨π.toLinearMap, fun p ↦ (π.isIntertwining' p).trans
      (congrArg (· ∘ₗ π.toLinearMap) (DFunLike.congr_fun hT' p).symm)⟩, hπ⟩

/-- **Irreducible representations with a nonzero Jacquet module embed into a parabolically induced
representation.** Let `P` be a cocompact subgroup of a topological group `G`, let `φ : P → M` be
a quotient homomorphism with kernel `N`, and let `X` be an irreducible smooth representation of `G`
with `X_N ≠ 0`. Then `X` embeds into the representation parabolically induced from an irreducible
smooth representation `σ` of `M`. The induction may be twisted by any smooth character `δ` of `P`
that is trivial on `N`: for `δ = 1` it is unnormalised, and for `δ = δ_P^{1/2}` it is normalized.
Evaluation at `1` maps `X` onto `σ`, so `σ` is, up to the twist, a quotient of `X_N`. -/
theorem exists_injective_hom_twistedParabolicInd {G : Type v} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {P : Subgroup G} [CompactSpace (G ⧸ P)] {φ : P →ₜ* M}
    (hφ : IsQuotientMap φ) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1)
    (X : SmoothRep.{max v w} A G)
    [IsSimpleOrder (Subrepresentation X.obj.ρ)]
    [Nontrivial (Coinvariants ((X.obj.ρ.comp P.subtype).comp (φ : P →* M).ker.subtype))] :
    ∃ (σ : SmoothRep.{max v w} A M) (_ : IsSimpleOrder (Subrepresentation σ.obj.ρ))
      (f : X ⟶ (twistedParabolicInd.{u, v, v', w} A P φ hδ).obj σ),
      Function.Injective f.hom.hom ∧ Function.Surjective fun x ↦ (f.hom.hom x).val.val 1 := by
  have : IsSimpleModule A[G] X.obj.ρ.asModule := (isSimpleModule_iff _ _).mpr
    (Subrepresentation.subrepresentationSubmoduleOrderIso.isSimpleOrder_iff.mp ‹_›)
  -- `X` is finitely generated over `P`.
  let ρ : Representation A P X.obj := X.obj.ρ.comp P.subtype
  have : IsSmooth ρ := inferInstance
  have : Module.Finite A[P] ρ.asModule :=
    X.obj.ρ.finite_asModule_comp_subtype_of_compactSpace_quotient P
  obtain ⟨σ, hσ, π, hπ⟩ := exists_surjective_intertwiningMap_charTwist hφ hδ hδφ (.of ρ)
  -- By definition, the restriction of `X` to `P` has the action `ρ` (`Rep.res_obj_ρ`), and `P` acts
  -- on the twist of the inflation of `σ` by `charTwist δ (σ ∘ φ)` (`resFunctor_obj_obj`,
  -- `twist_obj_obj_ρ_apply`).
  let f := resIndHomEquiv X ((twist δ hδ).obj ((resFunctor A φ).obj σ)) (Rep.ofHom π)
  have hf (x) : (f.hom.hom x).val.val 1 = π x :=
    (resIndHomEquiv_apply_hom_hom_apply_val_val _ x 1).trans
      (congrArg π (by rw [map_one, one_apply_eq_self]))
  refine ⟨σ, hσ, f, ?_, fun y ↦ (hπ y).imp fun x hx ↦ (hf x).trans hx⟩
  -- By Schur's lemma, `f` is injective or zero, and it is not zero because `σ ≠ 0`.
  refine ((IntertwiningMap.equivLinearMapAsModule _ _ f.hom.hom).injective_or_eq_zero).resolve_right
    fun h ↦ ?_
  have : Nontrivial σ.obj :=
    (Submodule.nontrivial_iff A).mp
      (Subrepresentation.toSubmodule_injective (ρ := σ.obj.ρ)).nontrivial
  obtain ⟨y, hy⟩ := exists_ne (0 : σ.obj)
  obtain ⟨x, rfl⟩ := hπ y
  refine hy ((hf x).symm.trans ?_)
  rw [(LinearEquiv.map_eq_zero_iff _).mp h]
  simp only [IntertwiningMap.coe_zero, Pi.zero_apply, ZeroMemClass.coe_zero]
  -- The twist of the inflation of `σ` has the same underlying module as `σ`, so the same zero.
  rfl

end TauCeti.SmoothRep
