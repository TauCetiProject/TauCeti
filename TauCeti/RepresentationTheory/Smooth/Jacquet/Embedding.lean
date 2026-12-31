/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible.Quotient
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated

/-!
# Embeddings into parabolically induced representations

Let `φ : P → M` be a quotient homomorphism of topological groups with kernel `N`, for instance the
projection of a parabolic subgroup onto its Levi quotient. If the Jacquet module `X_N` of a smooth
representation `X` of `P` is nonzero and finitely generated, then `X` has an irreducible quotient on
which `N` acts trivially. If `P` is a cocompact subgroup of `G`, Frobenius reciprocity turns this
into an embedding of an irreducible smooth representation of `G` into a parabolically induced
representation. The coefficients are an arbitrary commutative ring.

## Main results

* `TauCeti.SmoothRep.exists_surjective_intertwiningMap_charTwist`: a nonzero finitely generated
  Jacquet module has an irreducible quotient.
* `TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd`: if `G ⧸ P` is compact, an
  irreducible smooth representation of `G` with a nonzero Jacquet module embeds into the parabolic
  induction of an irreducible representation of `M`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 3.3.1, p. 35.
-/

public section

open CategoryTheory Representation Topology
open scoped MonoidAlgebra

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} [CommRing A] {M : Type v'} [Group M] [TopologicalSpace M]

/-- **Irreducible quotients of Jacquet modules.** Let `φ : P → M` be a quotient homomorphism with
kernel `N`, and let `X` be a smooth representation of `P` whose Jacquet module `X_N` is nonzero and
finitely generated, for instance because `X` is. Then `X_N` has an irreducible quotient. The
statement allows a twist by a smooth character `δ` of `P` that is trivial on `N`: there are an
irreducible smooth representation `σ` of `M` and a surjection from `X` to `δ ⊗ σ`, with `σ` inflated
to `P`. -/
theorem exists_surjective_intertwiningMap_charTwist {P : Type v} [Group P] [TopologicalSpace P]
    [SeparatelyContinuousMul P] {φ : P →ₜ* M} (hφ : IsQuotientMap φ) {δ : P →* Aˣ}
    (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1) (X : SmoothRep.{w} A P)
    [Module.Finite A[P] (X.obj.ρ.toCoinvariants (φ : P →* M).ker).asModule]
    [Nontrivial (Coinvariants (X.obj.ρ.comp (φ : P →* M).ker.subtype))] :
    ∃ (σ : SmoothRep.{w} A M) (_ : IsSimpleOrder (Subrepresentation σ.obj.ρ))
      (π : X.obj.ρ.IntertwiningMap (charTwist δ (σ.obj.ρ.comp (φ : P →* M)))),
      Function.Surjective π := by
  let N := (φ : P →* M).ker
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
  let τ := θ.ofSurjective (φ : P →* M) hφ.surjective
  have hτ : τ.comp (φ : P →* M) = θ := θ.ofSurjective_comp _ hφ.surjective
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
  -- `X` is finitely generated over `P`, so its Jacquet module is.
  let ρ : Representation A P X.obj := X.obj.ρ.comp P.subtype
  have : IsSmooth ρ := inferInstance
  have : Module.Finite A[P] ρ.asModule :=
    X.obj.ρ.finite_asModule_comp_subtype_of_compactSpace_quotient P
  have : Module.Finite A[P] (ρ.toCoinvariants (φ : P →* M).ker).asModule :=
    finite_asModule_of_surjective (ρ.toCoinvariantsMkQ _) (Coinvariants.mk_surjective _)
  obtain ⟨σ, hσ, π, hπ⟩ := exists_surjective_intertwiningMap_charTwist hφ hδ hδφ (.of ρ)
  -- By definition, the restriction of `X` to `P` has the action `ρ` (`Rep.res_obj_ρ`), and `P` acts
  -- on the twist of the inflation of `σ` by `charTwist δ (σ ∘ φ)` (`resFunctor_obj_obj`,
  -- `twist_obj_obj_ρ_apply`).
  let Y := (twist δ hδ).obj ((resFunctor A φ).obj σ)
  let f := resIndHomEquiv X Y (Rep.ofHom π)
  have hf (x) : (f.hom.hom x).val.val 1 = π x :=
    (resIndHomEquiv_apply_hom_hom_apply_val_val _ x 1).trans
      (congrArg π (by rw [map_one, one_apply_eq_self]))
  refine ⟨σ, hσ, f, ?_, fun y ↦ (hπ y).imp fun x hx ↦ (hf x).trans hx⟩
  -- By Schur's lemma `f` is injective or zero, and `f x` has the value `π x` at `1`.
  suffices h : Function.Injective (IntertwiningMap.equivLinearMapAsModule _ _ f.hom.hom) by
    refine (injective_iff_map_eq_zero f.hom.hom).mpr fun x hx ↦ ?_
    have hx' : X.obj.ρ.asModuleEquiv.symm x ∈
        LinearMap.ker (IntertwiningMap.equivLinearMapAsModule _ _ f.hom.hom) :=
      (IntertwiningMap.mem_ker_equivLinearMapAsModule_iff _).mpr
        (by rwa [LinearEquiv.apply_symm_apply])
    rwa [LinearMap.ker_eq_bot.mpr h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hx'
  refine (LinearMap.injective_or_eq_zero _).resolve_right fun h ↦ ?_
  have : Nontrivial σ.obj := (Submodule.nontrivial_iff A).mp
    (Subrepresentation.toSubmodule_injective (ρ := σ.obj.ρ)).nontrivial
  obtain ⟨y, hy⟩ := exists_ne (0 : σ.obj)
  obtain ⟨x, rfl⟩ := hπ y
  have hf₀ : f = 0 := ObjectProperty.hom_ext _ <| Rep.hom_ext <| by
    rw [(IntertwiningMap.equivLinearMapAsModule _ _).map_eq_zero_iff.mp h, ObjectProperty.zero_hom,
      Rep.zero_hom]
  exact hy <| (hf x).symm.trans <|
    (congrArg (fun k : X ⟶ (indFunctor A P).obj Y ↦ (k.hom.hom x).val.val 1) hf₀).trans
      (zero_hom_hom_apply_val_val (Y := Y) x 1)

end TauCeti.SmoothRep
