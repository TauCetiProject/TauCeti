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
representation `X` of `P` is nonzero and each of its proper subrepresentations lies in a maximal
one, for instance because it is finitely generated, then `X` has an irreducible quotient on which
`N` acts trivially. If `P` is a subgroup of `G`, Frobenius reciprocity turns this into an embedding
of an irreducible smooth representation of `G` into a parabolically induced representation. If
`G ⧸ P` is compact, the Jacquet module is finitely generated. The coefficients are an arbitrary
commutative ring.

## Main results

* `TauCeti.SmoothRep.exists_surjective_intertwiningMap_charTwist`: a nonzero Jacquet module, each
  of whose proper subrepresentations lies in a maximal one, has an irreducible quotient.
* `TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd_of_isCoatomic`: an irreducible smooth
  representation of `G` whose Jacquet module has this property embeds into the parabolic induction
  of an irreducible representation of `M`.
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
kernel `N`, and let `X` be a smooth representation of `P` whose Jacquet module `X_N` is nonzero.
Suppose that each proper subrepresentation of `X_N` lies in a maximal one, for instance because
`X_N` is finitely generated. Then `X_N` has an irreducible quotient. The statement allows a twist by
a smooth character `δ` of `P` that is trivial on `N`: there are an irreducible smooth representation
`σ` of `M` and a surjection from `X` to `δ ⊗ σ`, with `σ` inflated to `P`. -/
theorem exists_surjective_intertwiningMap_charTwist {P : Type v} [Group P] [TopologicalSpace P]
    [SeparatelyContinuousMul P] {φ : P →ₜ* M} (hφ : IsQuotientMap φ) {δ : P →* Aˣ}
    (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1) (X : SmoothRep.{w} A P)
    [IsCoatomic (Subrepresentation (X.obj.ρ.toCoinvariants (φ : P →* M).ker))]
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
  have : IsTrivial (θ.comp N.subtype) := (isTrivial_comp_subtype_iff_le_ker _).mpr <|
    (le_inf (fun n hn ↦ by rw [MonoidHom.mem_ker, inv_apply, hδφ n hn, inv_one])
      (((isTrivial_comp_subtype_iff_le_ker _).mp inferInstance).trans T.ker_le_ker_quotient)).trans
      (ker_inf_ker_le_ker_charTwist δ⁻¹ T.quotient)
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
representation**, for a subgroup `P` that need not be cocompact. Let `P` be a subgroup of a
topological group `G`, let `φ : P → M` be a quotient homomorphism with kernel `N`, and let `X` be an
irreducible smooth representation of `G` with `X_N ≠ 0`. Suppose that each proper
`P`-subrepresentation of `X_N` lies in a maximal one, for instance because `X_N` is finitely
generated. Then `X` embeds into the representation parabolically induced from an irreducible smooth
representation `σ` of `M`, twisted by any smooth character `δ` of `P` that is trivial on `N`.
Evaluation at `1` maps `X` onto `σ`. If `G ⧸ P` is compact, the condition on `X_N` holds, see
`TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd`. -/
theorem exists_injective_hom_twistedParabolicInd_of_isCoatomic {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {P : Subgroup G} {φ : P →ₜ* M}
    (hφ : IsQuotientMap φ) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1)
    (X : SmoothRep.{max v w} A G)
    [IsSimpleOrder (Subrepresentation X.obj.ρ)]
    [IsCoatomic (Subrepresentation (toCoinvariants (X.obj.ρ.comp P.subtype) (φ : P →* M).ker))]
    [Nontrivial (Coinvariants ((X.obj.ρ.comp P.subtype).comp (φ : P →* M).ker.subtype))] :
    ∃ (σ : SmoothRep.{max v w} A M) (_ : IsSimpleOrder (Subrepresentation σ.obj.ρ))
      (f : X ⟶ (twistedParabolicInd.{u, v, v', w} A P φ hδ).obj σ),
      Function.Injective f.hom.hom ∧ Function.Surjective fun x ↦ (f.hom.hom x).val.val 1 := by
  have : IsSimpleModule A[G] X.obj.ρ.asModule := (isSimpleModule_iff _ _).mpr
    (Subrepresentation.subrepresentationSubmoduleOrderIso.isSimpleOrder_iff.mp ‹_›)
  obtain ⟨σ, hσ, π, hπ⟩ :=
    exists_surjective_intertwiningMap_charTwist hφ hδ hδφ (.of (X.obj.ρ.comp P.subtype))
  -- By definition, the restriction of `X` to `P` has the action `X.obj.ρ.comp P.subtype`
  -- (`Rep.res_obj_ρ`), and `P` acts on the twist of the inflation of `σ` by `charTwist δ (σ ∘ φ)`
  -- (`resFunctor_obj_obj`, `twist_obj_obj_ρ_apply`).
  let Y := (twist δ hδ).obj ((resFunctor A φ).obj σ)
  let f := resIndHomEquiv X Y (Rep.ofHom π)
  have hf (x) : (f.hom.hom x).val.val 1 = π x :=
    (resIndHomEquiv_apply_hom_hom_apply_val_val _ x 1).trans
      (congrArg π (by rw [map_one, one_apply_eq_self]))
  refine ⟨σ, hσ, f, ?_, fun y ↦ (hπ y).imp fun x hx ↦ (hf x).trans hx⟩
  -- By Schur's lemma `f` is injective or zero: by definition, the `A[G]`-linear map attached to `f`
  -- has the same underlying function (`IntertwiningMap.equivLinearMapAsModule_apply`).
  refine (LinearMap.injective_or_eq_zero
    (IntertwiningMap.equivLinearMapAsModule _ _ f.hom.hom)).resolve_right fun h ↦ ?_
  -- It is not zero, because `f x` has the value `π x` at `1` and `σ ≠ 0`.
  have : Nontrivial σ.obj := (Submodule.nontrivial_iff A).mp
    (Subrepresentation.toSubmodule_injective (ρ := σ.obj.ρ)).nontrivial
  obtain ⟨y, hy⟩ := exists_ne (0 : σ.obj)
  obtain ⟨x, rfl⟩ := hπ y
  refine hy ((hf x).symm.trans ((indEvalOne_hom_apply Y _).symm.trans ?_))
  rw [(IntertwiningMap.equivLinearMapAsModule _ _).map_eq_zero_iff.mp h, IntertwiningMap.coe_zero,
    Pi.zero_apply]
  exact map_zero (indEvalOne P Y).hom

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
  -- `X` is finitely generated over `P`, so its Jacquet module is.
  have : IsSimpleModule A[G] X.obj.ρ.asModule := (isSimpleModule_iff _ _).mpr
    (Subrepresentation.subrepresentationSubmoduleOrderIso.isSimpleOrder_iff.mp ‹_›)
  have : Module.Finite A[P] (asModule (X.obj.ρ.comp P.subtype)) :=
    X.obj.ρ.finite_asModule_comp_subtype_of_compactSpace_quotient P
  have : Module.Finite A[P] (toCoinvariants (X.obj.ρ.comp P.subtype) (φ : P →* M).ker).asModule :=
    finite_asModule_of_surjective (toCoinvariantsMkQ _ _) (Coinvariants.mk_surjective _)
  exact exists_injective_hom_twistedParabolicInd_of_isCoatomic hφ hδ hδφ X

end TauCeti.SmoothRep
