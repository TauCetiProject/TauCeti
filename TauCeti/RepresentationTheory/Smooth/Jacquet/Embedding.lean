/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
import TauCeti.RepresentationTheory.Quotient
import TauCeti.RepresentationTheory.Smooth.FinitelyGenerated
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Embeddings into parabolically induced representations

Let `φ : P → M` be a quotient homomorphism of topological groups with kernel `N`, for instance the
projection of a parabolic subgroup onto its Levi quotient, and let `X` be a smooth representation of
`P` with Jacquet module `X_N`. For every subrepresentation `T` of `X_N`, the action of `P` on the
quotient `X_N ⧸ T` descends to `M`, and the quotient is irreducible exactly when `T` is maximal. If
`P` is a subgroup of `G`, Frobenius reciprocity turns a nonzero quotient of `X_N` into an embedding
of an irreducible smooth representation `X` of `G` into a parabolically induced representation
(`TauCeti.SmoothRep.resIndHomEquiv_apply_injective_of_ne_zero`).

A maximal `T` exists if `X_N` is nonzero and each of its proper subrepresentations lies in a maximal
one, for instance because `X_N` is finitely generated. This is the case if `X` is an irreducible
representation of `G` with `X_N ≠ 0` and `G ⧸ P` is compact. The coefficients are an arbitrary
commutative ring.

## Main results

* `TauCeti.SmoothRep.exists_surjective_intertwiningMap_charTwist_ker_eq`: every quotient of the
  Jacquet module comes from a smooth representation of `M`, which is irreducible exactly when the
  quotient is by a maximal subrepresentation.
* `TauCeti.SmoothRep.exists_surjective_intertwiningMap_charTwist`: a nonzero Jacquet module, each
  of whose proper subrepresentations lies in a maximal one, has an irreducible quotient.
* `TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd_of_ne_top`: every nonzero quotient of
  the Jacquet module of an irreducible smooth representation of `G` gives an embedding of this
  representation into a parabolically induced one.
* `TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd_of_isCoatomic`: an irreducible smooth
  representation of `G` whose Jacquet module is nonzero and has each proper subrepresentation in a
  maximal one embeds into the parabolic induction of an irreducible representation of `M`.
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

/-- **Quotients of Jacquet modules.** Let `φ : P → M` be a quotient homomorphism with kernel `N`,
let `X` be a smooth representation of `P`, and let `T` be a subrepresentation of its Jacquet module
`X_N`. Then the quotient `X_N ⧸ T` comes from a smooth representation of `M`. The statement allows a
twist by a smooth character `δ` of `P` that is trivial on `N`: there are a smooth representation `σ`
of `M` and a surjection from `X` to `δ ⊗ σ`, with `σ` inflated to `P`, whose kernel is the inverse
image of `T` in `X`. The representation `σ` is irreducible exactly when `T` is maximal. -/
theorem exists_surjective_intertwiningMap_charTwist_ker_eq {P : Type v} [Group P]
    [TopologicalSpace P] [SeparatelyContinuousMul P] {φ : P →ₜ* M} (hφ : IsQuotientMap φ)
    {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1) (X : SmoothRep.{w} A P)
    (T : Subrepresentation (X.obj.ρ.toCoinvariants (φ : P →* M).ker)) :
    ∃ (σ : SmoothRep.{w} A M)
      (π : X.obj.ρ.IntertwiningMap (charTwist δ (σ.obj.ρ.comp (φ : P →* M)))),
      (IsSimpleOrder (Subrepresentation σ.obj.ρ) ↔ IsCoatom T) ∧ Function.Surjective π ∧
        π.ker = T.comap (X.obj.ρ.toCoinvariantsMkQ (φ : P →* M).ker) := by
  let N := (φ : P →* M).ker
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
  have hsimple : IsSimpleOrder (Subrepresentation (τ.comp (φ : P →* M))) ↔ IsCoatom T := by
    rw [hτ, ← Subrepresentation.isSimpleOrder_quotient_iff_isCoatom]
    exact (subrepresentationCharTwistOrderIso δ⁻¹ T.quotient).isSimpleOrder_iff
  have hT : charTwist δ (τ.comp (φ : P →* M)) = T.quotient := by
    rw [hτ, charTwist_charTwist_inv]
  -- The same linear map as `π`, with values in the twist by `δ` of the inflation of `τ`.
  let π' : X.obj.ρ.IntertwiningMap (charTwist δ (τ.comp (φ : P →* M))) :=
    ⟨π.toLinearMap, fun p ↦ (π.isIntertwining' p).trans
      (congrArg (· ∘ₗ π.toLinearMap) (DFunLike.congr_fun hT p).symm)⟩
  refine ⟨.of τ, π', ((φ : P →* M).resSubrepresentationOrderIso τ
    (hφ.surjective.range_comp τ).ge).isSimpleOrder_iff.symm.trans hsimple, hπ,
    SetLike.ext fun x ↦ (IntertwiningMap.mem_ker _ _ π' x).trans ?_⟩
  -- `π' x` is the class in `X_N ⧸ T` of the class of `x` in `X_N`.
  rw [Subrepresentation.mem_comap, ← SetLike.ext_iff.mp T.ker_mkQ]
  exact (IntertwiningMap.mem_ker _ _ T.mkQ _).symm

/-- **Irreducible quotients of Jacquet modules.** Let `φ : P → M` be a quotient homomorphism with
kernel `N`, and let `X` be a smooth representation of `P` whose Jacquet module `X_N` is nonzero.
Suppose that each proper subrepresentation of `X_N` lies in a maximal one, for instance because
`X_N` is finitely generated. Then `X_N` has an irreducible quotient. The statement allows a twist by
a smooth character `δ` of `P` that is trivial on `N`: there are an irreducible smooth representation
`σ` of `M` and a surjection from `X` to `δ ⊗ σ`, with `σ` inflated to `P`. For the quotient by a
given subrepresentation see
`TauCeti.SmoothRep.exists_surjective_intertwiningMap_charTwist_ker_eq`. -/
theorem exists_surjective_intertwiningMap_charTwist {P : Type v} [Group P] [TopologicalSpace P]
    [SeparatelyContinuousMul P] {φ : P →ₜ* M} (hφ : IsQuotientMap φ) {δ : P →* Aˣ}
    (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1) (X : SmoothRep.{w} A P)
    [IsCoatomic (Subrepresentation (X.obj.ρ.toCoinvariants (φ : P →* M).ker))]
    [Nontrivial (Coinvariants (X.obj.ρ.comp (φ : P →* M).ker.subtype))] :
    ∃ (σ : SmoothRep.{w} A M) (_ : IsSimpleOrder (Subrepresentation σ.obj.ρ))
      (π : X.obj.ρ.IntertwiningMap (charTwist δ (σ.obj.ρ.comp (φ : P →* M)))),
      Function.Surjective π := by
  obtain ⟨T, hT⟩ := IsCoatomic.exists_coatom
    (Subrepresentation (X.obj.ρ.toCoinvariants (φ : P →* M).ker))
  obtain ⟨σ, π, hσ, hπ, -⟩ := exists_surjective_intertwiningMap_charTwist_ker_eq hφ hδ hδφ X T
  exact ⟨σ, hσ.mpr hT, π, hπ⟩

/-- **Quotients of the Jacquet module give embeddings into parabolically induced representations.**
Let `P` be a subgroup of a topological group `G`, let `φ : P → M` be a quotient homomorphism with
kernel `N`, let `X` be an irreducible smooth representation of `G`, and let `T` be a proper
`P`-subrepresentation of `X_N`. Then `X` embeds into the representation parabolically induced from a
smooth representation `σ` of `M`, twisted by any smooth character `δ` of `P` that is trivial on `N`.
Evaluation at `1` maps `X` onto `σ`, and its kernel is the inverse image of `T`, so `σ` is, up to
the twist, the quotient `X_N ⧸ T`. It is irreducible exactly when `T` is maximal. -/
theorem exists_injective_hom_twistedParabolicInd_of_ne_top {G : Type v} [Group G]
    [TopologicalSpace G] [SeparatelyContinuousMul G] {P : Subgroup G} {φ : P →ₜ* M}
    (hφ : IsQuotientMap φ) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ) (hδφ : ∀ p, φ p = 1 → δ p = 1)
    (X : SmoothRep.{max v w} A G) [IsSimpleOrder (Subrepresentation X.obj.ρ)]
    {T : Subrepresentation (toCoinvariants (X.obj.ρ.comp P.subtype) (φ : P →* M).ker)}
    (hT : T ≠ ⊤) :
    ∃ (σ : SmoothRep.{max v w} A M) (f : X ⟶ (twistedParabolicInd.{u, v, v', w} A P φ hδ).obj σ),
      (IsSimpleOrder (Subrepresentation σ.obj.ρ) ↔ IsCoatom T) ∧ Function.Injective f.hom.hom ∧
        (Function.Surjective fun x ↦ (f.hom.hom x).val.val 1) ∧
        ∀ x, (f.hom.hom x).val.val 1 = 0 ↔ Coinvariants.mk _ x ∈ T := by
  obtain ⟨σ, π, hσ, hπ, hker⟩ := exists_surjective_intertwiningMap_charTwist_ker_eq hφ hδ hδφ
    (.of (X.obj.ρ.comp P.subtype)) T
  -- By definition, the restriction of `X` to `P` has the action `X.obj.ρ.comp P.subtype`
  -- (`Rep.res_obj_ρ`), and `P` acts on the twist of the inflation of `σ` by `charTwist δ (σ ∘ φ)`
  -- (`resFunctor_obj_obj`, `twist_obj_obj_ρ_apply`).
  let Y := (twist δ hδ).obj ((resFunctor A φ).obj σ)
  let f := resIndHomEquiv X Y (Rep.ofHom π)
  have hf (x) : (f.hom.hom x).val.val 1 = π x :=
    (resIndHomEquiv_apply_hom_hom_apply_val_val _ x 1).trans
      (congrArg π (by rw [map_one, one_apply_eq_self]))
  refine ⟨σ, f, hσ, resIndHomEquiv_apply_injective_of_ne_zero fun h ↦ hT ?_,
    fun y ↦ (hπ y).imp fun x hx ↦ (hf x).trans hx, fun x ↦ ?_⟩
  · -- If `π` is zero, its kernel, the inverse image of `T`, is everything.
    have h0 : π = 0 := (Rep.hom_ofHom π).symm.trans ((congrArg Rep.Hom.hom h).trans Rep.zero_hom)
    refine (Subrepresentation.comap_eq_top_iff (Coinvariants.mk_surjective _)).mp
      (hker.symm.trans (eq_top_iff.mpr fun x _ ↦ ?_))
    rw [IntertwiningMap.mem_ker, h0, IntertwiningMap.coe_zero, Pi.zero_apply]
  · exact (iff_of_eq (congrArg (· = 0) (hf x))).trans
      ((IntertwiningMap.mem_ker _ _ π x).symm.trans
        ((SetLike.ext_iff.mp hker x).trans Subrepresentation.mem_comap))

/-- **Irreducible representations with a nonzero Jacquet module embed into a parabolically induced
representation**, for a subgroup `P` that need not be cocompact. Let `P` be a subgroup of a
topological group `G`, let `φ : P → M` be a quotient homomorphism with kernel `N`, and let `X` be an
irreducible smooth representation of `G` with `X_N ≠ 0`. Suppose that each proper
`P`-subrepresentation of `X_N` lies in a maximal one, for instance because `X_N` is finitely
generated. Then `X` embeds into the representation parabolically induced from an irreducible smooth
representation `σ` of `M`, twisted by any smooth character `δ` of `P` that is trivial on `N`.
Evaluation at `1` maps `X` onto `σ`. If `G ⧸ P` is compact, the condition on `X_N` holds, see
`TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd`. For the quotient by a given
subrepresentation of `X_N` see
`TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd_of_ne_top`. -/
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
  obtain ⟨T, hT⟩ := IsCoatomic.exists_coatom
    (Subrepresentation (toCoinvariants (X.obj.ρ.comp P.subtype) (φ : P →* M).ker))
  obtain ⟨σ, f, hσ, hf, hf', -⟩ :=
    exists_injective_hom_twistedParabolicInd_of_ne_top hφ hδ hδφ X hT.ne_top
  exact ⟨σ, hσ.mpr hT, f, hf, hf'⟩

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
