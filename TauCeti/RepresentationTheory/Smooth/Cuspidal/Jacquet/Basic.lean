/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Basic
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.LeviQuotient
public import TauCeti.NumberTheory.LocalField.Haar.UnipotentRadicalModulus
public import TauCeti.NumberTheory.LocalField.Topology
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Basic
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.Topology.Algebra.PointTopology.Separation
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Comap
import TauCeti.Algebra.AlgebraicGroup.Parabolic.CompactQuotient
import TauCeti.Algebra.AlgebraicGroup.Parabolic.Quotient
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CompactExhaustion
import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Noetherian
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Jacquet.Embedding

/-!
# Jacquet's subrepresentation theorem

Let `G` be a smooth affine group over a nonarchimedean local field `F` with trivial unipotent
radical, for instance a reductive group. Jacquet's subrepresentation theorem says that every
irreducible smooth representation `X` of `G(F)` embeds into the representation parabolically induced
from an irreducible cuspidal representation `σ` of a Levi quotient of some parabolic subgroup of
`G`. This file finds the parabolic subgroup, proves that `σ` is cuspidal, and deduces the theorem
for `F` of characteristic zero.

The parabolic subgroup `P` is any one that is minimal among those whose Jacquet module `X_N` is
nonzero, for the unipotent radical `N` of `P`. In terms of Hopf ideals it is maximal, and it exists
because the coordinate algebra of `G` is noetherian. The proof that `σ` is cuspidal uses only that
the Jacquet modules of `X` are zero for the parabolic subgroups strictly contained in `P`, and the
theorems on cuspidality below assume only this. Let `P → M` be a Levi quotient, and let `σ` be a
smooth representation of `M(F)` whose inflation to `P(F)` is a quotient of `X_N`. For a proper
parabolic subgroup `Q` of `M`, the Jacquet module of `σ` for `Q` is a quotient of the Jacquet module
of `X` for the inverse image of `Q` in `P`. This is a smaller parabolic subgroup of `G`, so the
Jacquet module is zero. Hence `σ` is quasi-cuspidal. The argument applies to every quotient
homomorphism `P → M` with smooth kernel, and the theorems on cuspidality are stated in this
generality. The kernel of a Levi quotient is smooth
(`TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.smooth_kernel`).

By Frobenius reciprocity, a map from `X` to the parabolic induction of `σ`, twisted by a character
`δ` of `P(F)`, is a map of `P(F)`-representations from `X` to `δ ⊗ σ`, with `σ` inflated to `P(F)`.
If `P(F) → M(F)` is surjective, `σ` is irreducible and `δ` is trivial on `N(F)`, a nonzero map
makes `δ ⊗ σ` a quotient of `X_N`, so that `σ` is a quotient of the twist of `X_N` by `δ⁻¹`. The
proof here does not need this surjectivity: by the argument above, the vectors in the image are zero
in every proper Jacquet module of `σ`, and for an irreducible `σ` one such nonzero vector is enough
(`Representation.IsCuspidal.of_forall_mem_coinvariantsKer`). So `σ` is cuspidal in every
characteristic.

Levi quotients always exist (`TauCeti.FiniteTypeCommHopfAlgCat.exists_isLeviQuotient`), and
`G(F) ⧸ P(F)` is compact
(`TauCeti.HopfIdeal.IsParabolic.compactSpace_quotient_of_isNonarchimedeanLocalField`).
Suppose that `X` is irreducible and that `P(F) → M(F)` is surjective. Then `P(F) → M(F)` is a
quotient map (`TauCeti.PointTopology.isOpenQuotientMap_quotientPointsMap`), and `X` embeds into the
parabolic induction of some irreducible `σ`
(`TauCeti.SmoothRep.exists_injective_hom_twistedParabolicInd`), which is cuspidal by the above. This
is the theorem. The surjectivity holds in characteristic zero
(`TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.quotientPointsMap_surjective`), and for the
projection onto a Levi factor (`TauCeti.CommHopfAlgCat.quotientPointsMap_surjective_of_comp_eq_id`).
For `GL_{n+1}` the second case gives the theorem in every characteristic, in
`TauCeti/RepresentationTheory/Smooth/Cuspidal/Jacquet/GeneralLinear.lean`.

The coefficients are an arbitrary commutative ring. In the theorems on cuspidality, induction may be
twisted by any smooth character of `P(F)` that is trivial on the unipotent radicals of the parabolic
subgroups of `G` strictly contained in `P`. The embedding theorem
`TauCeti.SmoothRep.exists_isCuspidal_injective_hom_twistedParabolicInd` is for Levi quotients. It
also assumes that the Jacquet module of `X` for `P` is nonzero and that the character is trivial on
the unipotent radical of `P` itself. A character that is trivial on compact subgroups is trivial on
all these unipotent radicals, by
`MonoidHom.apply_eq_one_of_coe_mem_unipotentRadicalPoints`. The square root `δ_P^{1/2}` of the
modulus character is trivial on compact subgroups, so this covers normalized parabolic induction.

## Main results

* `Representation.exists_ge_isParabolic_forall_lt_subsingleton_coinvariants`: a parabolic subgroup
  with nonzero Jacquet module contains one that is minimal among those with nonzero Jacquet module.
* `Representation.exists_isParabolic_forall_lt_subsingleton_coinvariants`: there is such a minimal
  parabolic subgroup if `G` is smooth with trivial unipotent radical.
* `Representation.apply_mem_coinvariantsKer_of_forall_lt`: a map from `X` to `σ` that is compatible
  with the unipotent radicals of the smaller parabolic subgroups has its image in the kernels of the
  projections of `σ` to its proper Jacquet modules.
* `Representation.IsQuasiCuspidal.of_forall_lt`: if such a map is surjective and `σ` is smooth, then
  `σ` is quasi-cuspidal.
* `TauCeti.SmoothRep.isCuspidal_of_hom_twistedParabolicInd_ne_zero`,
  `TauCeti.SmoothRep.isCuspidal_of_hom_normalizedParabolicInd_ne_zero`: if `X` has a nonzero map to
  the parabolic induction of an irreducible `σ` for such a parabolic subgroup, then `σ` is cuspidal.
* `TauCeti.SmoothRep.exists_isCuspidal_injective_hom_twistedParabolicInd`: an irreducible `X` embeds
  into the parabolic induction of an irreducible cuspidal `σ` if `P(F) → M(F)` is surjective, for a
  minimal parabolic subgroup `P` with nonzero Jacquet module and a Levi quotient `P → M`.
* `TauCeti.SmoothRep.exists_isCuspidal_injective_hom_normalizedParabolicInd_of_surjective`: the same
  for normalized parabolic induction.
* `TauCeti.SmoothRep.exists_isCuspidal_injective_hom_normalizedParabolicInd`: Jacquet's
  subrepresentation theorem in characteristic zero, for normalized parabolic induction.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.3, Lemma 17, p. 37.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 5.1.2.
-/

public section

open CategoryTheory Function Representation TauCeti
open scoped ValuativeRel TauCeti.PointTopology

namespace Representation

universe u

variable {F : Type u} [Field F] {G M : FiniteTypeCommHopfAlgCat.{u, u} F} {I : HopfIdeal F G}
  {A V W : Type*} [CommRing A] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
  {ρ : Representation A (WithConv (G →ₐ[F] F)) V} {σ : Representation A (WithConv (M →ₐ[F] F)) W}

/-- **Every parabolic subgroup with nonzero Jacquet module contains a minimal one.** Let `P` be a
parabolic subgroup of `G` with `V_N ≠ 0`, for the unipotent radical `N` of `P`. Then `P` contains a
parabolic subgroup `P'` with nonzero Jacquet module such that the Jacquet module of `V` is zero for
all parabolic subgroups strictly contained in `P'`. The Hopf ideal of `P'` is maximal, and it exists
because the coordinate algebra is noetherian. -/
theorem exists_ge_isParabolic_forall_lt_subsingleton_coinvariants
    (ρ : Representation A (WithConv (G →ₐ[F] F)) V) (hI : I.IsParabolic F G.obj)
    [Nontrivial (Coinvariants (ρ.comp I.unipotentRadicalPoints.subtype))] :
    ∃ J : HopfIdeal F G, I ≤ J ∧ J.IsParabolic F G.obj ∧
      Nontrivial (Coinvariants (ρ.comp J.unipotentRadicalPoints.subtype)) ∧
      ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → J < K →
        Subsingleton (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype)) := by
  have : IsNoetherianRing G := Algebra.FiniteType.isNoetherianRing F G
  obtain ⟨J, hIJ, hJ⟩ := exists_maximal_ge_of_wellFoundedGT (fun K : HopfIdeal F G ↦
    K.IsParabolic F G.obj ∧ Nontrivial (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype)))
    I ⟨hI, ‹_›⟩
  exact ⟨J, hIJ, hJ.prop.1, hJ.prop.2, fun K hK hJK ↦
    not_nontrivial_iff_subsingleton.mp fun h ↦ hJ.not_prop_of_gt hJK ⟨hK, h⟩⟩

/-- **There is a parabolic subgroup minimal among those with nonzero Jacquet module**, for a nonzero
representation `V` of `G(F)`, if `G` is smooth with trivial unipotent radical: the Jacquet module of
`V` is nonzero for this subgroup and zero for all parabolic subgroups strictly contained in it. -/
theorem exists_isParabolic_forall_lt_subsingleton_coinvariants [Algebra.Smooth F G]
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation F G)
    [Nontrivial V] (ρ : Representation A (WithConv (G →ₐ[F] F)) V) :
    ∃ I : HopfIdeal F G, I.IsParabolic F G.obj ∧
      Nontrivial (Coinvariants (ρ.comp I.unipotentRadicalPoints.subtype)) ∧
      ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I < K →
        Subsingleton (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype)) := by
  -- The Jacquet module for the whole group is `V`.
  have : IsTrivial (ρ.comp (⊥ : HopfIdeal F G).unipotentRadicalPoints.subtype) := ⟨fun ⟨g, hg⟩ ↦ by
    rw [HopfIdeal.unipotentRadicalPoints, HopfIdeal.unipotentRadical_bot, hG] at hg
    obtain rfl := CommHopfAlgCat.eq_one_of_mem_quotientPointsSubgroup_augmentation _ _ hg
    exact map_one ρ⟩
  have := (coinvariantsEquivOfIsTrivial
    (ρ.comp (⊥ : HopfIdeal F G).unipotentRadicalPoints.subtype)).toEquiv.nontrivial
  obtain ⟨I, -, hI⟩ := exists_ge_isParabolic_forall_lt_subsingleton_coinvariants ρ
    ((HopfIdeal.isParabolic_bot_iff G.obj).mpr ((smoothCommHopfAlgProperty_iff _).mpr ‹_›))
  exact ⟨I, hI⟩

/-- **Maps out of a representation with vanishing smaller Jacquet modules.** Let `P` be a parabolic
subgroup of `G` such that the Jacquet module of `V` is zero for all parabolic subgroups strictly
contained in `P`, for instance a minimal one with nonzero Jacquet module, and let `P → M` be a
quotient homomorphism with smooth kernel, for instance a Levi quotient
(`TauCeti.FiniteTypeCommHopfAlgCat.IsLeviQuotient.smooth_kernel`). Let `W` be a representation of
`M(F)`, and let `π : V → W` be a linear map that is compatible with the actions of the rational
points of the unipotent radicals of the parabolic subgroups of `G` strictly contained in `P`. Then
the image of `π` maps to zero in the Jacquet module of `W` for every proper parabolic subgroup of
`M`. -/
theorem apply_mem_coinvariantsKer_of_forall_lt
    (hI : I.IsParabolic F G.obj) (hV : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I < K →
      Subsingleton (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype)))
    {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp : Injective p.hom)
    (hN : smoothCommHopfAlgProperty F
      (CommHopfAlgCat.quotient _ (CommHopfAlgCat.kernelHopfIdeal p)))
    (π : V →ₗ[A] W)
    (h : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I < K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (.of F F),
        g.val ∈ K.unipotentRadicalPoints → ∀ x,
          π (ρ g.val x) = σ (CommHopfAlgCat.quotientPointsMap F p g) (π x))
    {J : HopfIdeal F M} (hJ : J.IsParabolic F M.obj) (hJ' : J ≠ ⊥) (x : V) :
    π x ∈ Coinvariants.ker (σ.comp J.unipotentRadicalPoints.subtype) := by
  -- The inverse image `V(K)` of `V(J)` in `P` is a strictly smaller parabolic subgroup, so
  -- `V_{N'} = 0` for its unipotent radical `N'`.
  let K : HopfIdeal F G := (J.map p.hom).comapOfSurjective (CommHopfAlgCat.mkQuotient G.obj I).hom
    (CommHopfAlgCat.mkQuotient_surjective _ _)
  have hIK : I < K := lt_of_le_not_ge (CommHopfAlgCat.le_comapOfSurjective_mkQuotient _) fun hKI ↦
    hJ' <| HopfIdeal.map_injective_of_faithfullyFlat p.hom
      (p.faithfullyFlat_of_injective hp)
      ((CommHopfAlgCat.eq_bot_of_comapOfSurjective_le _ hKI).trans (HopfIdeal.map_bot p.hom).symm)
  have hKp : K.IsParabolic F G.obj := hI.comapOfSurjective_map hp hN hJ
  have hle : K.unipotentRadicalPoints ≤ CommHopfAlgCat.quotientPointsSubgroup G.obj I (.of F F) :=
    K.unipotentRadicalPoints_le.trans (CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hIK.le _)
  -- Since `N'(F)` maps into the unipotent radical of `V(J)`, this passes to the image of `π`.
  refine coinvariantsKer_map_le (ρ.comp K.unipotentRadicalPoints.subtype)
    (ρ' := σ.comp J.unipotentRadicalPoints.subtype)
    (fun n ↦ ⟨_, HopfIdeal.quotientPointsMap_mem_quotientPointsSubgroup_unipotentRadical hp
      ⟨n.val, hle n.property⟩ n.property⟩) π
    (fun n x ↦ h K hKp hIK ⟨n, hle n.property⟩ n.property x) (Submodule.mem_map_of_mem ?_)
  rw [(Coinvariants.subsingleton_iff _).mp (hV K hKp hIK)]
  exact Submodule.mem_top

/-- **Quotients of a minimal nonzero Jacquet module are quasi-cuspidal.** Let `P` be a parabolic
subgroup of `G` such that the Jacquet module of `V` is zero for all parabolic subgroups strictly
contained in `P`, for instance a minimal one with nonzero Jacquet module, and let `P → M` be a
quotient homomorphism with smooth kernel, for instance a Levi quotient. Let `W` be a smooth
representation of `M(F)` with a surjective linear map `π : V → W`. If `π` is compatible with the
actions of the rational points of the unipotent radicals of the parabolic subgroups of `G` strictly
contained in `P`, then `W` is quasi-cuspidal. -/
theorem IsQuasiCuspidal.of_forall_lt [TopologicalSpace F] [IsSmooth σ]
    (hI : I.IsParabolic F G.obj) (hV : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I < K →
      Subsingleton (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype)))
    {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp : Injective p.hom)
    (hN : smoothCommHopfAlgProperty F
      (CommHopfAlgCat.quotient _ (CommHopfAlgCat.kernelHopfIdeal p)))
    (π : V →ₗ[A] W) (hπ : Surjective π)
    (h : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I < K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (.of F F),
        g.val ∈ K.unipotentRadicalPoints → ∀ x,
          π (ρ g.val x) = σ (CommHopfAlgCat.quotientPointsMap F p g) (π x)) :
    IsQuasiCuspidal σ :=
  isQuasiCuspidal_iff_coinvariantsKer_eq_top.mpr ⟨inferInstance, fun _ hJ hJ' ↦
    Submodule.eq_top_iff'.mpr <| hπ.forall.mpr <|
      apply_mem_coinvariantsKer_of_forall_lt hI hV hp hN π h hJ hJ'⟩

end Representation

namespace TauCeti.SmoothRep

universe a u w

variable {F : Type u} [Field F] [TopologicalSpace F]
  {G M : FiniteTypeCommHopfAlgCat.{u, u} F} {A : Type a} [CommRing A]
  {X : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F))} {I : HopfIdeal F G}
  (hI : I.IsParabolic F G.obj) (hX : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I < K →
    Subsingleton (Coinvariants (X.obj.ρ.comp K.unipotentRadicalPoints.subtype)))
  {p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I} (hp : Injective p.hom)
  (hN : smoothCommHopfAlgProperty F
    (CommHopfAlgCat.quotient _ (CommHopfAlgCat.kernelHopfIdeal p)))

include hI hX hp hN

/-- **Maps into twisted parabolically induced representations have cuspidal inducing data.** Let `X`
be a smooth representation of `G(F)`, let `P` be a parabolic subgroup such that the Jacquet module
of `X` is zero for all parabolic subgroups strictly contained in `P`, for instance a minimal one
with nonzero Jacquet module, and let `P → M` be a quotient homomorphism with smooth kernel, for
instance a Levi quotient. Let `δ` be a smooth character of `P(F)` that is trivial on the rational
points of the unipotent radical of each parabolic subgroup of `G` strictly contained in `P`. If `σ`
is an irreducible smooth representation of `M(F)` with a nonzero map `X → Ind (δ ⊗ σ)`, then `σ` is
cuspidal. For `δ = 1` this is unnormalised parabolic induction. If `X` is irreducible, the map is an
embedding. -/
theorem isCuspidal_of_hom_twistedParabolicInd_ne_zero
    {δ : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →* Aˣ}
    (hδ : IsSmoothCharacter δ)
    (hδ' : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I < K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F),
        g.val ∈ K.unipotentRadicalPoints → δ g = 1)
    {σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F))} [IsSimpleOrder (Subrepresentation σ.obj.ρ)]
    {f : X ⟶ (twistedParabolicInd.{a, u, u, w} A _ (PointTopology.quotientPointsMap F p) hδ).obj σ}
    (hf : f ≠ 0) : IsCuspidal σ.obj.ρ := by
  -- Frobenius reciprocity: `π x = f x 1` is linear, compatible with the smaller unipotent radicals
  -- and nonzero. The representation `Y` has the same underlying module as `σ`, so `π` is also a
  -- linear map to `σ`, and `twistedParabolicInd` is an abbreviation for the composite whose last
  -- factor is `indFunctor`, so `f` is a map from `X` to `(indFunctor A _).obj Y`.
  let Y := (twist δ hδ).obj ((resFunctor A (PointTopology.quotientPointsMap F p)).obj σ)
  let π := ((resIndHomEquiv X Y).symm f).hom
  obtain ⟨x, hx⟩ : ∃ x, π x ≠ 0 := by
    by_contra! h
    refine hf (((resIndHomEquiv X Y).apply_symm_apply f).symm.trans
      (resIndHomEquiv_apply_eq_zero_iff.mpr ?_))
    ext x
    exact h x
  refine .of_forall_mem_coinvariantsKer hx fun J hJ hJ' ↦
    apply_mem_coinvariantsKer_of_forall_lt hI hX hp hN π.toLinearMap
      (fun K hK hIK g hg x ↦ ?_) hJ hJ' x
  refine (π.isIntertwining _ _ g x).trans ((twist_obj_obj_ρ_apply δ hδ _ g _).trans ?_)
  rw [hδ' K hK hIK g hg, one_smul, ← PointTopology.coe_quotientPointsMap]
  exact congr($(resFunctor_obj_obj_ρ_apply (PointTopology.quotientPointsMap F p) σ g) (π x))

/-- **Maps into normalized parabolically induced representations have cuspidal inducing data.** Let
`F` be a nonarchimedean local field with residue field of order `q`, let `X` be a smooth
representation of `G(F)`, let `P` be a parabolic subgroup such that the Jacquet module of `X` is
zero for all parabolic subgroups strictly contained in `P`, for instance a minimal one with nonzero
Jacquet module, and let `P → M` be a quotient homomorphism with smooth kernel, for instance a Levi
quotient. If `σ` is an irreducible smooth representation of `M(F)` with a nonzero map from `X` to
the normalized parabolic induction of `σ`, then `σ` is cuspidal. The normalization uses a unit `r`
of the coefficient ring. If `r` is a square root of `q`, the twist is `δ_P^{1/2}`. If `X` is
irreducible, the map is an embedding. -/
theorem isCuspidal_of_hom_normalizedParabolicInd_ne_zero [ValuativeRel F]
    [IsNonarchimedeanLocalField F] (r : Aˣ)
    {σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F))} [IsSimpleOrder (Subrepresentation σ.obj.ρ)]
    {f : X ⟶ (normalizedParabolicInd.{a, u, u, w} A (PointTopology.quotientPointsMap F p)
      I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun g ↦ ⟨_, I.conjModulus_unipotentRadicalPoints_eq_zpow g⟩) r).obj σ}
    (hf : f ≠ 0) : IsCuspidal σ.obj.ρ :=
  isCuspidal_of_hom_twistedParabolicInd_ne_zero.{a, u, w} hI hX hp hN _
    (fun K _ _ _ hg ↦ MonoidHom.apply_eq_one_of_coe_mem_unipotentRadicalPoints
      (PointTopology.isClosed_quotientPointsSubgroup F G.obj I) _
      (fun _ hK _ hg ↦ Subgroup.modulusChar_apply_eq_one_of_isCompact _ _ _ r hK hg) K hg) hf

omit hp hN in
/-- **Embeddings with cuspidal inducing data.** Let `F` be a nonarchimedean local field, let `G` be
smooth, and let `P` be a parabolic subgroup that is minimal among those with nonzero Jacquet module,
for an irreducible smooth representation `X` of `G(F)`. Let `P → M` be a Levi quotient such that
`P(F) → M(F)` is surjective, and let `δ` be a smooth character of `P(F)` that is trivial on the
rational points of the unipotent radicals of `P` and of the parabolic subgroups of `G` contained in
`P`. Then `X` embeds into `Ind (δ ⊗ σ)` for an irreducible cuspidal representation `σ` of `M(F)`. -/
theorem exists_isCuspidal_injective_hom_twistedParabolicInd [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Algebra.Smooth F G]
    [Nontrivial (Coinvariants (X.obj.ρ.comp I.unipotentRadicalPoints.subtype))]
    [IsSimpleOrder (Subrepresentation X.obj.ρ)]
    (hL : FiniteTypeCommHopfAlgCat.IsLeviQuotient (P := FiniteTypeCommHopfAlgCat.quotient G I) p)
    (hs : Surjective (CommHopfAlgCat.quotientPointsMap F p))
    {δ : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F) →* Aˣ}
    (hδ : IsSmoothCharacter δ)
    (hδ' : ∀ K : HopfIdeal F G, K.IsParabolic F G.obj → I ≤ K →
      ∀ g : CommHopfAlgCat.quotientPointsSubgroup G.obj I (CommAlgCat.of F F),
        g.val ∈ K.unipotentRadicalPoints → δ g = 1) :
    ∃ (σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F)))
      (f : X ⟶ (twistedParabolicInd.{a, u, u, w} A _ (PointTopology.quotientPointsMap F p) hδ).obj
        σ), IsSimpleOrder (Subrepresentation σ.obj.ρ) ∧ IsCuspidal σ.obj.ρ ∧
          Injective f.hom.hom := by
  have := hI.compactSpace_quotient_of_isNonarchimedeanLocalField
  let P : Subgroup (WithConv (G →ₐ[F] F)) := CommHopfAlgCat.quotientPointsSubgroup G.obj I (.of F F)
  let φ : P →ₜ* WithConv (M →ₐ[F] F) := PointTopology.quotientPointsMap F p
  have hφ : Topology.IsQuotientMap φ :=
    (PointTopology.isOpenQuotientMap_quotientPointsMap p <| by
      rwa [PointTopology.coe_quotientPointsMap]).isQuotientMap
  -- The kernel of `φ` is `R_u(P)(F)`, so the Jacquet module for this kernel is not zero.
  have hker (g) : φ g = 1 ↔ g.val ∈ I.unipotentRadicalPoints := by
    rw [PointTopology.coe_quotientPointsMap, ← MonoidHom.mem_ker, hL.ker_quotientPointsMap,
      Subgroup.mem_subgroupOf]
  have hXI : Nontrivial (Coinvariants (X.obj.ρ.comp I.unipotentRadicalPoints.subtype)) := ‹_›
  have : Nontrivial (Coinvariants ((X.obj.ρ.comp P.subtype).comp
      (φ : P →* WithConv (M →ₐ[F] F)).ker.subtype)) := by
    rw [← not_subsingleton_iff_nontrivial, Coinvariants.subsingleton_iff] at hXI ⊢
    exact fun h ↦ hXI <| top_le_iff.mp <| h.ge.trans <|
      coinvariantsKer_comp_le (X.obj.ρ.comp I.unipotentRadicalPoints.subtype)
        ((P.subtype.comp (φ : P →* WithConv (M →ₐ[F] F)).ker.subtype).codRestrict _ fun g ↦
          (hker g).mp g.property)
  obtain ⟨σ, hσ, f, hf, -⟩ := exists_injective_hom_twistedParabolicInd.{w, a, u, u} hφ hδ
    (fun g hg ↦ hδ' I hI le_rfl g ((hker g).mp hg)) X
  refine ⟨σ, f, hσ, isCuspidal_of_hom_twistedParabolicInd_ne_zero.{a, u, w} hI hX hL.injective
    hL.smooth_kernel hδ (fun K hK hIK ↦ hδ' K hK hIK.le) (f := f) fun h ↦ ?_, hf⟩
  have : Nontrivial X.obj := (Coinvariants.mk_surjective
    (X.obj.ρ.comp I.unipotentRadicalPoints.subtype)).nontrivial
  obtain ⟨x, hx⟩ := exists_ne (0 : X.obj)
  have h0 : f.hom.hom = 0 := (congrArg (·.hom.hom) h).trans Rep.zero_hom
  exact hx (hf (by rw [h0, IntertwiningMap.coe_zero, Pi.zero_apply, Pi.zero_apply]))

omit hp hN in
/-- **Embeddings into normalized parabolic inductions with cuspidal inducing data.** Let `F` be a
nonarchimedean local field with residue field of order `q`, let `G` be smooth, and let `P` be a
parabolic subgroup that is minimal among those with nonzero Jacquet module, for an irreducible
smooth representation `X` of `G(F)`. Let `P → M` be a Levi quotient such that `P(F) → M(F)` is
surjective. Then `X` embeds into the normalized parabolic induction of an irreducible cuspidal
representation `σ` of `M(F)`. The normalization uses a unit `r` of the coefficient ring. If `r` is a
square root of `q`, the twist is `δ_P^{1/2}`. -/
theorem exists_isCuspidal_injective_hom_normalizedParabolicInd_of_surjective [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Algebra.Smooth F G]
    [Nontrivial (Coinvariants (X.obj.ρ.comp I.unipotentRadicalPoints.subtype))]
    [IsSimpleOrder (Subrepresentation X.obj.ρ)]
    (hL : FiniteTypeCommHopfAlgCat.IsLeviQuotient (P := FiniteTypeCommHopfAlgCat.quotient G I) p)
    (hs : Surjective (CommHopfAlgCat.quotientPointsMap F p)) (r : Aˣ) :
    ∃ (σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F)))
      (f : X ⟶ (normalizedParabolicInd.{a, u, u, w} A (PointTopology.quotientPointsMap F p)
        I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun g ↦ ⟨_, I.conjModulus_unipotentRadicalPoints_eq_zpow g⟩) r).obj σ),
      IsSimpleOrder (Subrepresentation σ.obj.ρ) ∧ IsCuspidal σ.obj.ρ ∧ Injective f.hom.hom :=
  exists_isCuspidal_injective_hom_twistedParabolicInd.{a, u, w} hI hX hL hs
    (Subgroup.isSmoothCharacter_modulusChar
      I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
      (one_lt_natCard_residueField (K := F) (R := ℕ))
      (fun g ↦ ⟨_, I.conjModulus_unipotentRadicalPoints_eq_zpow g⟩) r)
    (fun K _ _ _ hg ↦ MonoidHom.apply_eq_one_of_coe_mem_unipotentRadicalPoints
      (PointTopology.isClosed_quotientPointsSubgroup F G.obj I) _
      (fun _ hK _ hg ↦ Subgroup.modulusChar_apply_eq_one_of_isCompact _ _ _ r hK hg) K hg)

omit hI hX hp hN in
/-- **Jacquet's subrepresentation theorem** in characteristic zero. Let `F` be a nonarchimedean
local field of characteristic zero with residue field of order `q`, and let `G` be an affine group
of finite type over `F` with trivial unipotent radical, for instance a reductive group. Every
irreducible smooth representation `X` of `G(F)` embeds into the normalized parabolic induction of an
irreducible cuspidal representation `σ` of `M(F)`, for a parabolic subgroup `P` of `G` with Levi
quotient `P → M`. The normalization uses a unit `r` of the coefficient ring. If `r` is a square root
of `q`, the twist is `δ_P^{1/2}`. -/
theorem exists_isCuspidal_injective_hom_normalizedParabolicInd [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (hG : FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal G = HopfIdeal.augmentation F G)
    (r : Aˣ) (X : SmoothRep.{max u w} A (WithConv (G →ₐ[F] F)))
    [IsSimpleOrder (Subrepresentation X.obj.ρ)] :
    ∃ (I : HopfIdeal F G) (M : FiniteTypeCommHopfAlgCat.{u, u} F)
      (p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I)
      (σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F)))
      (f : X ⟶ (normalizedParabolicInd.{a, u, u, w} A (PointTopology.quotientPointsMap F p)
        I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
        (one_lt_natCard_residueField (K := F) (R := ℕ))
        (fun g ↦ ⟨_, I.conjModulus_unipotentRadicalPoints_eq_zpow g⟩) r).obj σ),
      I.IsParabolic F G.obj ∧
        FiniteTypeCommHopfAlgCat.IsLeviQuotient (P := FiniteTypeCommHopfAlgCat.quotient G I) p ∧
        IsSimpleOrder (Subrepresentation σ.obj.ρ) ∧ IsCuspidal σ.obj.ρ ∧
        Injective f.hom.hom := by
  -- `G` is smooth by Cartier's theorem.
  have : Algebra.Smooth F G := HopfAlgebra.smooth_of_charZero F G
  have : Nontrivial X.obj :=
    (Subrepresentation.nontrivial_iff (ρ := X.obj.ρ)).mp inferInstance
  obtain ⟨I, hI, _, hX⟩ := exists_isParabolic_forall_lt_subsingleton_coinvariants hG X.obj.ρ
  obtain ⟨M, p, hL⟩ :=
    FiniteTypeCommHopfAlgCat.exists_isLeviQuotient (FiniteTypeCommHopfAlgCat.quotient G I)
  obtain ⟨σ, f, h⟩ := exists_isCuspidal_injective_hom_normalizedParabolicInd_of_surjective.{a, u, w}
    hI hX hL (hL.quotientPointsMap_surjective F) r
  exact ⟨I, M, p, σ, f, hI, hL, h⟩

end TauCeti.SmoothRep
