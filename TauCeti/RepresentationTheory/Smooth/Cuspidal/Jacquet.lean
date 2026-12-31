/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Modulus
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.LeviQuotient
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CompactExhaustion
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Noetherian
import TauCeti.RepresentationTheory.Coinvariants

/-!
# Cuspidality of minimal Jacquet modules

Let `G` be a smooth affine group over a nonarchimedean local field `F` with trivial unipotent
radical, for instance a reductive group. Jacquet's subrepresentation theorem says that every
irreducible smooth representation `X` of `G(F)` embeds into the representation parabolically induced
from an irreducible cuspidal representation `σ` of a Levi quotient of some parabolic subgroup of
`G`. This file finds the parabolic subgroup and proves that `σ` is cuspidal.

The parabolic subgroup `P` is any one that is minimal among those whose Jacquet module `X_N` is
nonzero, for the unipotent radical `N` of `P`. In terms of Hopf ideals it is maximal, and it exists
because the coordinate algebra of `G` is noetherian. Let `σ` be a quotient of `X_N`. For a proper
parabolic subgroup `Q` of the Levi quotient, the Jacquet module of `σ` for `Q` is a quotient of the
Jacquet module of `X` for the inverse image of `Q` in `P`. This is a smaller parabolic subgroup of
`G`, so the Jacquet module is zero. Hence `σ` is quasi-cuspidal, and cuspidal if it is irreducible.

By Frobenius reciprocity, an irreducible representation `σ` of `M(F)` with a nonzero map from `X` to
its parabolic induction is such a quotient, so it is cuspidal. This needs that `P(F) → M(F)` is
surjective, which holds in characteristic zero
(`TauCeti.HopfIdeal.IsLeviQuotient.quotientPointsMap_surjective`), and for the projection onto a
Levi factor (`TauCeti.PointTopology.quotientPointsMap_surjective_of_comp_eq_id`). Levi quotients
always exist (`TauCeti.HopfIdeal.exists_isLeviQuotient`). If `G(F) ⧸ P(F)` is compact and `X` is
irreducible, then `X` embeds into the parabolic induction of some irreducible `σ`, by
`TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd`.

The coefficients are an arbitrary commutative ring. Induction may be twisted by any smooth character
of `P(F)` that is trivial on the unipotent radicals of the parabolic subgroups of `G` contained in
`P`. A character that is trivial on compact subgroups has this property, by
`MonoidHom.apply_eq_one_of_coe_mem_unipotentRadicalPoints`. The square root `δ_P^{1/2}` of the
modulus character is trivial on compact subgroups, so this covers normalized parabolic induction.

## Main results

* `Representation.exists_maximal_isParabolic_nontrivial_coinvariants`: there is a parabolic subgroup
  that is minimal among those with nonzero Jacquet module, if `G` is smooth with trivial unipotent
  radical.
* `Representation.IsQuasiCuspidal.of_maximal`: quotients of the Jacquet module for such a parabolic
  subgroup are quasi-cuspidal.
* `TauCeti.SmoothRep.isCuspidal_of_hom_twistedParabolicInd_ne_zero`,
  `TauCeti.SmoothRep.isCuspidal_of_hom_normalizedParabolicInd_ne_zero`: if `X` has a nonzero map to
  the parabolic induction of an irreducible `σ` for such a parabolic subgroup, then `σ` is cuspidal,
  in characteristic zero. The versions with the suffix `_of_surjective` hold in any characteristic
  if `P(F) → M(F)` is surjective.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.3, Lemma 17, p. 37.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.1.2.
-/

public section

open CategoryTheory Function Representation TauCeti
open TauCeti.PointTopology (quotientPointsMap)
open scoped ValuativeRel TauCeti.PointTopology

namespace Representation

universe u

variable {F : Type u} [Field F] {G M : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G}
  {A V W : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A (WithConv (G →ₐ[F] F)) V} {σ : Representation A (WithConv (M →ₐ[F] F)) W}

/-- **There is a parabolic subgroup minimal among those with nonzero Jacquet module**, for a nonzero
representation of `G(F)`, if `G` is smooth with trivial unipotent radical. It is cut out by a
maximal Hopf ideal among those of the parabolic subgroups `P` with `V_N ≠ 0`, for the unipotent
radical `N` of `P`. -/
theorem exists_maximal_isParabolic_nontrivial_coinvariants [Algebra.Smooth F G]
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation F G)
    [Nontrivial V] (ρ : Representation A (WithConv (G →ₐ[F] F)) V) :
    ∃ I : HopfIdeal F G, Maximal (fun K : HopfIdeal F G ↦ K.IsParabolic F G.obj ∧
      Nontrivial (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype))) I := by
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing F G
  -- The whole group is a parabolic subgroup with this property.
  refine (inferInstance : WellFoundedGT (HopfIdeal F G)).exists_maximal
    {K | K.IsParabolic F G.obj ∧
      Nontrivial (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype))} ⟨⊥,
    (HopfIdeal.isParabolic_bot_iff G.obj).mpr ((smoothCommHopfAlgProperty_iff _).mpr ‹_›), ?_⟩
  have : IsTrivial (ρ.comp (⊥ : HopfIdeal F G).unipotentRadicalPoints.subtype) := ⟨fun ⟨g, hg⟩ ↦ by
    rw [HopfIdeal.unipotentRadicalPoints, HopfIdeal.unipotentRadical_bot, hG] at hg
    obtain rfl := CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation _ _ hg
    exact map_one ρ⟩
  exact (coinvariantsEquivOfIsTrivial _).toEquiv.nontrivial

/-- **Quotients of a minimal nonzero Jacquet module are quasi-cuspidal.** Let `P` be a parabolic
subgroup of `G` that is minimal among those with `V_N ≠ 0`, for the unipotent radical `N` of `P`,
and let `P → M` be a Levi quotient. Let `W` be a smooth representation of `M(F)` with a surjective
linear map `π : V → W`. If `π` is compatible with the actions of the rational points of the
unipotent radicals of the parabolic subgroups of `G` contained in `P`, then `W` is quasi-cuspidal.
-/
theorem IsQuasiCuspidal.of_maximal [TopologicalSpace F] [IsSmooth σ]
    (hI : Maximal (fun K : HopfIdeal F G ↦ K.IsParabolic F G.obj ∧
      Nontrivial (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype))) I)
    {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp : I.IsLeviQuotient p) (π : V →ₗ[A] W)
    (hπ : Surjective π)
    (h : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I ≤ K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (.of F F),
        g.val ∈ K.unipotentRadicalPoints → ∀ x, π (ρ g.val x) = σ (quotientPointsMap F p g) (π x)) :
    IsQuasiCuspidal σ := by
  refine isQuasiCuspidal_iff_coinvariantsKer_eq_top.mpr ⟨inferInstance, fun J hJ hJ' ↦ ?_⟩
  -- The inverse image `V(K)` of `V(J)` in `P` is a smaller parabolic subgroup, so `V_{N'} = 0` for
  -- its unipotent radical `N'`.
  let K : HopfIdeal F G := (J.map p.hom).comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
    (CommHopfAlgCat.mkQuotient_surjective _ _)
  have hIK : I ≤ K := CommHopfAlgCat.le_comapOfSurjective_mkQuotient _
  have hKp : K.IsParabolic F G.obj := hp.isParabolic_comapOfSurjective_map hI.prop.1 hJ
  have hK : Subsingleton (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype)) :=
    not_nontrivial_iff_subsingleton.mp fun hK ↦ hJ' <| by
      have hKI : K ≤ I := hI.le_of_ge ⟨hKp, hK⟩ hIK
      exact HopfIdeal.map_injective_of_faithfullyFlat p.hom
        (p.faithfullyFlat_of_injective hp.injective)
        ((CommHopfAlgCat.eq_bot_of_comapOfSurjective_le _ hKI).trans (HopfIdeal.map_bot p.hom).symm)
  have hle : K.unipotentRadicalPoints ≤ CommHopfAlgCat.quotientPointsSubgroup G.obj I (.of F F) :=
    K.unipotentRadicalPoints_le.trans (CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hIK _)
  -- Since `N'(F)` maps into the unipotent radical of `V(J)`, this passes to the quotient `W`.
  have hmap := coinvariantsKer_map_le (ρ.comp K.unipotentRadicalPoints.subtype)
    (ρ' := σ.comp J.unipotentRadicalPoints.subtype)
    (fun n ↦ ⟨_, HopfIdeal.quotientPointsMap_mem_unipotentRadicalPoints hp.injective
      ⟨n, hle n.property⟩ n.property⟩) π
    fun n x ↦ h K hKp hIK ⟨n, hle n.property⟩ n.property x
  rw [(Coinvariants.subsingleton_iff _).mp hK, Submodule.map_top,
    LinearMap.range_eq_top.mpr hπ] at hmap
  exact top_le_iff.mp hmap

end Representation

namespace TauCeti.SmoothRep

universe a u w

variable {F : Type u} [Field F] [TopologicalSpace F]
  {G M : FiniteTypeCommHopfAlgCat.{u, u} F} {A : Type a} [CommRing A]
  {X : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))} {I : HopfIdeal F G}
  (hI : Maximal (fun K : HopfIdeal F G ↦ K.IsParabolic F G.obj ∧
    Nontrivial (Coinvariants (X.obj.ρ.comp K.unipotentRadicalPoints.subtype))) I)
  {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp : I.IsLeviQuotient p)

include hI hp

/-- **Maps into twisted parabolically induced representations have cuspidal inducing data.** Let `X`
be a smooth representation of `G(F)`, let `P` be a parabolic subgroup that is minimal among those
with nonzero Jacquet module `X_N`, and let `P → M` be a Levi quotient with `P(F) → M(F)` surjective,
for instance the projection onto a Levi factor. Let `δ` be a smooth character of `P(F)` that is
trivial on the rational points of the unipotent radical of each parabolic subgroup of `G` contained
in `P`. If `σ` is an irreducible smooth representation of `M(F)` with a nonzero map
`X → Ind (δ ⊗ σ)`, then `σ` is cuspidal. For `δ = 1` this is unnormalised parabolic induction. If
`X` is irreducible, the map is an embedding. -/
theorem isCuspidal_of_hom_twistedParabolicInd_ne_zero_of_surjective
    (hsurj : Surjective (quotientPointsMap F p))
    {δ : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →* Aˣ}
    (hδ : IsSmoothCharacter δ)
    (hδ' : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I ≤ K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F),
        g.val ∈ K.unipotentRadicalPoints → δ g = 1)
    {σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F))} [IsSimpleOrder (Subrepresentation σ.obj.ρ)]
    {f : X ⟶ (twistedParabolicInd.{a, u, u, w} A _ (quotientPointsMap F p) hδ).obj σ}
    (hf : f ≠ 0) : IsCuspidal σ.obj.ρ := by
  -- By Frobenius reciprocity, `ψ x = f x 1` is a nonzero map of representations of `P(F)` from `X`
  -- to the twist of the inflation of `σ` by `δ`.
  obtain ⟨ψ, hψ₀, hψ⟩ : ∃ ψ : X.obj →ₗ[A] σ.obj, ψ ≠ 0 ∧
      ∀ (g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F)) (x : X.obj),
        ψ (X.obj.ρ g.val x) = (δ g : A) • σ.obj.ρ (quotientPointsMap F p g) (ψ x) := by
    let Y := (twist δ hδ).obj ((resFunctor A (quotientPointsMap F p)).obj σ)
    let π := (resIndHomEquiv X Y).symm f
    refine ⟨π.hom.toLinearMap, fun h ↦ hf <| resIndHomEquiv_symm_eq_zero_iff.mp <|
      Rep.hom_ext <| IntertwiningMap.ext <| by
        rw [h, Rep.zero_hom, IntertwiningMap.zero_toLinearMap]
        -- `Y` has by definition the underlying module of `σ`, so the zero maps agree.
        rfl, fun g x ↦ ?_⟩
    -- The restriction of `X` to `P(F)` has the action `X.obj.ρ ∘ P(F).subtype`.
    rw [← Subgroup.subtype_apply, ← Rep.coe_res_obj_ρ']
    refine (π.hom.isIntertwining _ _ g x).trans ((twist_obj_obj_ρ_apply δ hδ _ g _).trans ?_)
    exact congrArg _ (LinearMap.congr_fun
      (resFunctor_obj_obj_ρ_apply (quotientPointsMap F p) σ g) _)
  -- The image of `ψ` is a nonzero subrepresentation of `σ`, since `P(F) → M(F)` is surjective.
  let S : Subrepresentation σ.obj.ρ :=
    { toSubmodule := LinearMap.range ψ
      apply_mem_toSubmodule := by
        rintro m _ ⟨x, rfl⟩
        obtain ⟨g, rfl⟩ := hsurj m
        refine ⟨((δ g)⁻¹ : Aˣ) • X.obj.ρ g.val x, ?_⟩
        rw [Units.smul_def, map_smul, hψ, smul_smul, Units.inv_mul, one_smul] }
  have hS : S = ⊤ := (eq_bot_or_eq_top S).resolve_left fun hS ↦
    hψ₀ (LinearMap.range_eq_bot.mp
      (congr(($hS).toSubmodule).trans Subrepresentation.toSubmodule_bot))
  have : IsQuasiCuspidal σ.obj.ρ := .of_maximal hI hp ψ
    (LinearMap.range_eq_top.mp
      (congr(($hS).toSubmodule).trans Subrepresentation.toSubmodule_top)) fun K hK hIK g hg x ↦ by
      rw [hψ, hδ' K hK hIK g hg, Units.val_one, one_smul]
  exact IsQuasiCuspidal.isCuspidal

/-- **Maps into twisted parabolically induced representations have cuspidal inducing data**, in
characteristic zero. This is `isCuspidal_of_hom_twistedParabolicInd_ne_zero_of_surjective` for an
arbitrary Levi quotient `P → M`, since `P(F) → M(F)` is surjective. -/
theorem isCuspidal_of_hom_twistedParabolicInd_ne_zero [CharZero F]
    {δ : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →* Aˣ}
    (hδ : IsSmoothCharacter δ)
    (hδ' : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I ≤ K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F),
        g.val ∈ K.unipotentRadicalPoints → δ g = 1)
    {σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F))} [IsSimpleOrder (Subrepresentation σ.obj.ρ)]
    {f : X ⟶ (twistedParabolicInd.{a, u, u, w} A _ (quotientPointsMap F p) hδ).obj σ}
    (hf : f ≠ 0) : IsCuspidal σ.obj.ρ :=
  isCuspidal_of_hom_twistedParabolicInd_ne_zero_of_surjective hI hp hp.quotientPointsMap_surjective
    hδ hδ' hf

/-- **Maps into normalized parabolically induced representations have cuspidal inducing data.** Let
`F` be a nonarchimedean local field of residue characteristic `ℓ`, let `X` be a smooth
representation of `G(F)`, let `P` be a parabolic subgroup that is minimal among those with nonzero
Jacquet module `X_N`, and let `P → M` be a Levi quotient with `P(F) → M(F)` surjective, for instance
the projection onto a Levi factor. If `σ` is an irreducible smooth representation of `M(F)` with a
nonzero map from `X` to the normalized parabolic induction of `σ`, then `σ` is cuspidal. The
normalization uses a unit `r` of the coefficient ring. If `r` is a square root of `ℓ`, the twist is
`δ_P^{1/2}`. If `X` is irreducible, the map is an embedding. -/
theorem isCuspidal_of_hom_normalizedParabolicInd_ne_zero_of_surjective [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (hsurj : Surjective (quotientPointsMap F p))
    (ℓ : ℕ) [CharP 𝓀[F] ℓ] (r : Aˣ)
    {σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F))} [IsSimpleOrder (Subrepresentation σ.obj.ρ)]
    {f : X ⟶ (normalizedParabolicInd.{a, u, u, w} A (quotientPointsMap F p)
      I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
      (CharP.char_is_prime 𝓀[F] ℓ).one_lt
      (I.exists_conjModulus_unipotentRadicalPoints_apply_eq_zpow ℓ) r).obj σ}
    (hf : f ≠ 0) : IsCuspidal σ.obj.ρ :=
  isCuspidal_of_hom_twistedParabolicInd_ne_zero_of_surjective.{a, u, w} hI hp hsurj _
    (fun K _ _ _ hg ↦ MonoidHom.apply_eq_one_of_coe_mem_unipotentRadicalPoints
      (PointTopology.isClosed_quotientPointsSubgroup F G.obj I) _
      (fun _ hK _ hg ↦ Subgroup.modulusChar_apply_eq_one_of_isCompact _ _ _ r hK hg) K hg) hf

/-- **Maps into normalized parabolically induced representations have cuspidal inducing data**, in
characteristic zero. This is `isCuspidal_of_hom_normalizedParabolicInd_ne_zero_of_surjective` for an
arbitrary Levi quotient `P → M`, since `P(F) → M(F)` is surjective. -/
theorem isCuspidal_of_hom_normalizedParabolicInd_ne_zero [CharZero F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (ℓ : ℕ) [CharP 𝓀[F] ℓ] (r : Aˣ)
    {σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F))} [IsSimpleOrder (Subrepresentation σ.obj.ρ)]
    {f : X ⟶ (normalizedParabolicInd.{a, u, u, w} A (quotientPointsMap F p)
      I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
      (CharP.char_is_prime 𝓀[F] ℓ).one_lt
      (I.exists_conjModulus_unipotentRadicalPoints_apply_eq_zpow ℓ) r).obj σ}
    (hf : f ≠ 0) : IsCuspidal σ.obj.ρ :=
  isCuspidal_of_hom_normalizedParabolicInd_ne_zero_of_surjective.{a, u, w} hI hp
    hp.quotientPointsMap_surjective ℓ r hf

end TauCeti.SmoothRep
