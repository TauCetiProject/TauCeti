/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Jacquet.FinitelyGenerated

/-!
# Jacquet's subrepresentation theorem

Let `G` be a smooth affine group over a nonarchimedean local field `F` with trivial unipotent
radical, for instance a reductive group. **Jacquet's subrepresentation theorem** says that every
irreducible smooth representation `X` of `G(F)` embeds into the representation parabolically induced
from an irreducible cuspidal representation of a Levi quotient of some parabolic subgroup of `G`.

The parabolic subgroup `P` is any one that is minimal among those whose Jacquet module `X_N` is
nonzero, for the unipotent radical `N` of `P`. In terms of Hopf ideals it is maximal, and it exists
because the coordinate algebra of `G` is noetherian. If `G(F) ⧸ P(F)` is compact, the Jacquet module
`X_N` is finitely generated, so it has an irreducible quotient `σ`. Frobenius reciprocity gives a
nonzero map from `X` to the induced representation of `σ`, and it is injective because `X` is
irreducible. Finally `σ` is cuspidal. For a proper parabolic subgroup `Q` of the Levi quotient, the
Jacquet module of `σ` for `Q` is a quotient of the Jacquet module of `X` for the inverse image of
`Q` in `P`, which is a smaller parabolic subgroup of `G`.

The coefficients are an arbitrary commutative ring. Induction may be twisted by any smooth character
of `P(F)` that is trivial on the unipotent radicals of the parabolic subgroups of `G` contained in
`P`. A character that is trivial on compact subgroups has this property, by
`MonoidHom.apply_eq_one_of_coe_mem_unipotentRadicalPoints`. The square root of the modulus character
is one, so the theorem holds for normalized parabolic induction. There, the modulus of conjugation
by `P(F)` on `N(F)` is assumed to take values in the powers of an integer `q > 1`, which is the
cardinality of the residue field in the usual case.

The compactness of `G(F) ⧸ P(F)` is a hypothesis here. The Levi quotient `P → M` is given as data,
and `P(F) → M(F)` is assumed to be surjective. Both hold for the projection onto a Levi factor of
`P`, see `TauCeti.HopfIdeal.isLeviQuotient_of_comp_eq_id` and
`TauCeti.PointTopology.quotientPointsMap_surjective_of_comp_eq_id`.

## Main results

* `Representation.exists_maximal_isParabolic_nontrivial_coinvariants`: there is a minimal parabolic
  subgroup with nonzero Jacquet module, if `G` is smooth with trivial unipotent radical.
* `Representation.IsQuasiCuspidal.of_maximal`: quotients of the Jacquet module for such a parabolic
  subgroup are quasi-cuspidal.
* `TauCeti.SmoothRep.exists_isCuspidal_injective_hom_twistedParabolicInd`,
  `TauCeti.SmoothRep.exists_isCuspidal_injective_hom_normalizedParabolicInd`: **Jacquet's
  subrepresentation theorem** for such a parabolic subgroup, with a twist and in normalized form.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.3, Lemma 17, p. 37.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.1.2.
-/

public section

open CategoryTheory Function Representation TauCeti
open TauCeti.PointTopology (quotientPointsMap)
open scoped TauCeti.PointTopology

namespace Representation

universe u

variable {F : Type u} [Field F] {G M : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G}
  {A V W : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A (WithConv (G →ₐ[F] F)) V} {σ : Representation A (WithConv (M →ₐ[F] F)) W}

/-- **There is a minimal parabolic subgroup with nonzero Jacquet module**, for a nonzero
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

/-- **Quotients of a minimal nonzero Jacquet module are quasi-cuspidal.** Let `P` be a minimal
parabolic subgroup of `G` with `V_N ≠ 0`, for the unipotent radical `N` of `P`, and let `P → M` be a
Levi quotient. Let `W` be a smooth representation of `M(F)` with a surjective linear map
`π : V → W`. If `π` is compatible with the actions of the rational points of the unipotent radicals
of the parabolic subgroups of `G` contained in `P`, then `W` is quasi-cuspidal. -/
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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A : Type a} [CommRing A] (X : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F)))
  [IsSimpleOrder (Subrepresentation X.obj.ρ)]
  {I : HopfIdeal F G}
  [CompactSpace (WithConv (G →ₐ[F] F) ⧸ CommHopfAlgCat.quotientPointsSubgroup G.obj I (.of F F))]
  (hI : Maximal (fun K : HopfIdeal F G ↦ K.IsParabolic F G.obj ∧
    Nontrivial (Coinvariants (X.obj.ρ.comp K.unipotentRadicalPoints.subtype))) I)
  {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp : I.IsLeviQuotient p)
  (hsurj : Surjective (quotientPointsMap F p))

include hI hp hsurj

/-- **The embedding into a twisted parabolically induced representation.** Let `X` be an irreducible
smooth representation of `G(F)`, let `P` be a minimal parabolic subgroup with nonzero Jacquet module
`X_N`, and let `P → M` be a Levi quotient with `P(F) → M(F)` surjective. Suppose that `G(F) ⧸ P(F)`
is compact. Let `δ` be a smooth character of `P(F)` that is trivial on the rational points of the
unipotent radical of each parabolic subgroup of `G` contained in `P`. Then `X` embeds into
`Ind (δ ⊗ σ)` for an irreducible cuspidal representation `σ` of `M(F)`. For `δ = 1` this is
unnormalised parabolic induction. -/
theorem exists_isCuspidal_injective_hom_twistedParabolicInd
    {δ : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →* Aˣ}
    (hδ : IsSmoothCharacter δ)
    (hδ' : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I ≤ K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F),
        g.val ∈ K.unipotentRadicalPoints → δ g = 1) :
    ∃ (σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F)))
      (f : X ⟶ (twistedParabolicInd.{a, u, u, w} A _ (quotientPointsMap F p) hδ).obj σ),
      IsSimpleOrder (Subrepresentation σ.obj.ρ) ∧ IsCuspidal σ.obj.ρ ∧ Injective f.hom.hom := by
  have hN : Nontrivial (Coinvariants ((X.obj.ρ.comp (CommHopfAlgCat.quotientPointsSubgroup G.obj I
      (CommAlgCat.of F F)).subtype).comp (quotientPointsMap F p :
        CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →*
          WithConv (M →ₐ[F] F)).ker.subtype)) := by
    rw [← not_subsingleton_iff_nontrivial, Coinvariants.subsingleton_iff, hp.ker_quotientPointsMap,
      coinvariantsKer_comp_subtype_subgroupOf _ I.unipotentRadicalPoints_le,
      ← Coinvariants.subsingleton_iff, not_subsingleton_iff_nontrivial]
    exact hI.prop.2
  obtain ⟨σ, hσ, f, hf, hf₁⟩ := exists_injective_hom_twistedParabolicInd.{w, a, u, u}
    (PointTopology.isQuotientMap_quotientPointsMap p hsurj) hδ (fun g hg ↦ hδ' I hI.prop.1 le_rfl g
      (Subgroup.mem_subgroupOf.mp (hp.ker_quotientPointsMap.le (MonoidHom.mem_ker.mpr hg)))) X
  have hσ' : IsQuasiCuspidal σ.obj.ρ := by
    -- By Frobenius reciprocity, `x ↦ f x 1` is a map of representations of `P(F)` from `X` to the
    -- twist of the inflation of `σ` by `δ`.
    let π := (resIndHomEquiv X
      ((twist δ hδ).obj ((resFunctor A (quotientPointsMap F p)).obj σ))).symm f
    have hπ (x) : π.hom x = (f.hom.hom x).val.val 1 := resIndHomEquiv_symm_apply_hom_apply f x
    refine .of_maximal hI hp π.hom.toLinearMap (fun y ↦ (hf₁ y).imp fun x hx ↦ (hπ x).trans hx)
      fun K hK hIK g hg x ↦ ?_
    -- The restriction of `X` to `P(F)` has the action `X.obj.ρ ∘ P(F).subtype`.
    rw [← Subgroup.subtype_apply, ← Rep.coe_res_obj_ρ']
    refine (π.hom.isIntertwining _ _ g x).trans ?_
    refine (twist_obj_obj_ρ_apply δ hδ _ g _).trans ?_
    rw [hδ' K hK hIK g hg, one_smul]
    exact LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply (quotientPointsMap F p) σ g) _
  exact ⟨σ, f, hσ, IsQuasiCuspidal.isCuspidal, hf⟩

/-- **Jacquet's subrepresentation theorem.** Let `X` be an irreducible smooth representation of
`G(F)`, and let `P` be a minimal parabolic subgroup with nonzero Jacquet module `X_N`, which exists
if `G` is reductive (`Representation.exists_maximal_isParabolic_nontrivial_coinvariants`). Let
`P → M` be a Levi quotient with `P(F) → M(F)` surjective, for instance the projection onto a Levi
factor, and suppose that `G(F) ⧸ P(F)` is compact. Suppose also that the modulus of conjugation by
`P(F)` on `N(F)`, for the unipotent radical `N` of `P`, takes values in the powers of an integer
`q > 1`. Then `X` embeds into the normalized parabolic induction of an irreducible cuspidal
representation of `M(F)`. The normalization uses a unit `r` of the coefficient ring. In the usual
case `q` is the cardinality of the residue field and `r` is a square root of it. -/
theorem exists_isCuspidal_injective_hom_normalizedParabolicInd
    {q : ℕ} (hq : 1 < q) (h : ∀ g, ∃ k : ℤ, I.unipotentRadicalPoints.conjModulus (Subgroup.inclusion
      I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints g) = (q : ℚ≥0) ^ k) (r : Aˣ) :
    ∃ (σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F)))
      (f : X ⟶ (normalizedParabolicInd.{a, u, u, w} A (quotientPointsMap F p)
        I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints hq h r).obj σ),
      IsSimpleOrder (Subrepresentation σ.obj.ρ) ∧ IsCuspidal σ.obj.ρ ∧ Injective f.hom.hom :=
  exists_isCuspidal_injective_hom_twistedParabolicInd.{a, u, w} X hI hp hsurj _
    fun K _ _ _ hg ↦ MonoidHom.apply_eq_one_of_coe_mem_unipotentRadicalPoints _
      (fun _ hK _ hg ↦ Subgroup.modulusChar_apply_eq_one_of_isCompact _ hq h r hK hg) K hg

end TauCeti.SmoothRep
