/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.BlockWeight
public import TauCeti.RepresentationTheory.Smooth.Cuspidal.Jacquet.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Unipotent.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Rational
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Reductive.Basic

/-!
# Jacquet's subrepresentation theorem for `GLₙ`

Let `F` be a nonarchimedean local field of any characteristic. This file proves that every
irreducible smooth representation `X` of `GL_{n+1}(F)` embeds into the normalized parabolic
induction of an irreducible cuspidal representation of a Levi quotient of a standard parabolic
subgroup.

For a general group `G` the theorem needs a parabolic subgroup `P` with Levi quotient `P → M` such
that the Jacquet module of `X` for `P` is nonzero, those for the smaller parabolic subgroups are
zero, and `P(F) → M(F)` is surjective
(`TauCeti.SmoothRep.exists_isCuspidal_injective_hom_normalizedParabolicInd_of_surjective`). In
characteristic zero the surjectivity holds for every `P`. For `GL_{n+1}` a different argument works
over every field. A conjugate of `P` by a rational point has the same properties, and every
parabolic subgroup of `GL_{n+1}` is such a conjugate of a standard one
(`TauCeti.GeneralLinear.exists_conjugate_standardWeight_eq_of_isParabolic`). So `P` can be taken
standard. The block diagonal matrices are then a section of `P → M`, and the surjectivity follows.

The standard parabolic subgroups are those of the labels `J : Finset (Fin n)`, where
`J = Finset.univ` gives the whole group. For this label the statement says that `X` itself is
cuspidal, up to the identification of `M` with `GL_{n+1}`.

## Main results

* `Representation.exists_standardWeight_forall_lt_subsingleton_coinvariants`: for a nonzero
  representation of `GL_{n+1}(F)`, over any field `F`, some standard parabolic subgroup is minimal
  among all the parabolic subgroups with nonzero Jacquet module.
* `TauCeti.SmoothRep.exists_standardWeight_isCuspidal_injective_hom_normalizedParabolicInd`:
  Jacquet's subrepresentation theorem for `GL_{n+1}`.

## References

* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter II, §1.3, Lemma 17, p. 37.
* I. N. Bernstein and A. V. Zelevinsky, *Representations of the group `GL(n, F)` where `F` is a
  non-archimedean local field*, Russian Math. Surveys 31:3 (1976), 1–68, §3.
-/

public section

open CategoryTheory Function Representation TauCeti TauCeti.GeneralLinear
open scoped ValuativeRel TauCeti.PointTopology

universe a u w

/-- **A minimal parabolic subgroup of `GL_{n+1}` with nonzero Jacquet module can be taken
standard.** For a nonzero representation `V` of `GL_{n+1}(F)`, there is a standard parabolic
subgroup `P_J` with nonzero Jacquet module such that the Jacquet module of `V` is zero for all
parabolic subgroups strictly contained in `P_J`, standard or not. -/
theorem Representation.exists_standardWeight_forall_lt_subsingleton_coinvariants {F : Type u}
    [Field F] {n : ℕ} {A V : Type*} [CommRing A] [AddCommGroup V] [Module A V] [Nontrivial V]
    (ρ : Representation A
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1)) →ₐ[F] F)) V) :
    ∃ J : Finset (Fin n),
      Nontrivial (Coinvariants (ρ.comp (HopfIdeal.unipotentRadicalPoints
        (G := FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1)))
        (weightParabolicDefiningHopfIdeal F (standardWeight J))).subtype)) ∧
      ∀ K : HopfIdeal F (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1))),
        K.IsParabolic F (coordinateHopfAlgebra F (n + 1)) →
          weightParabolicDefiningHopfIdeal F (standardWeight J) < K →
            Subsingleton (Coinvariants (ρ.comp K.unipotentRadicalPoints.subtype)) := by
  have hG := (reductiveCommHopfAlgProperty_finiteTypeCoordinateHopfAlgebra F
    (n + 1)).unipotentRadicalDefiningIdeal_eq_augmentation
  rw [finiteTypeCoordinateHopfAlgebra_eq_of] at hG
  have : Algebra.Smooth F (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1))) :=
    inferInstanceAs (Algebra.Smooth F (coordinateHopfAlgebra F (n + 1)))
  obtain ⟨I, hI, hnt, hlt⟩ := exists_isParabolic_forall_lt_subsingleton_coinvariants hG ρ
  obtain ⟨J, g, rfl⟩ := exists_conjugate_standardWeight_eq_of_isParabolic hI
  rw [← not_subsingleton_iff_nontrivial,
    subsingleton_coinvariants_unipotentRadicalPoints_conjugate_iff,
    not_subsingleton_iff_nontrivial] at hnt
  refine ⟨J, hnt, fun K hK hJK ↦ ?_⟩
  rw [← subsingleton_coinvariants_unipotentRadicalPoints_conjugate_iff K g]
  exact hlt _ (hK.conjugate g) (lt_iff_lt_of_le_iff_le' (HopfIdeal.conjugate_le_conjugate_iff ..)
    (HopfIdeal.conjugate_le_conjugate_iff ..) |>.mpr hJK)

/-- **Jacquet's subrepresentation theorem for `GL_{n+1}`**, in every characteristic. Let `F` be a
nonarchimedean local field with residue field of order `q`. For every irreducible smooth
representation `X` of `GL_{n+1}(F)` there is a standard parabolic subgroup `P_J` such that, for
every Levi quotient `P_J → M`, the representation `X` embeds into the normalized parabolic induction
of an irreducible cuspidal representation `σ` of `M(F)`. The normalization uses a unit `r` of the
coefficient ring. If `r` is a square root of `q`, the twist is `δ_P^{1/2}`. -/
theorem TauCeti.SmoothRep.exists_standardWeight_isCuspidal_injective_hom_normalizedParabolicInd
    {F : Type u} [Field F] [TopologicalSpace F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    {n : ℕ} {A : Type a} [CommRing A] (r : Aˣ) (X : SmoothRep.{max u w} A
      (WithConv (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1)) →ₐ[F] F)))
    [IsSimpleOrder (Subrepresentation X.obj.ρ)] :
    ∃ J : Finset (Fin n),
      let G := FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1))
      let I : HopfIdeal F G := weightParabolicDefiningHopfIdeal F (standardWeight J)
      ∀ (M : FiniteTypeCommHopfAlgCat.{u, u} F) (p : M.obj ⟶ CommHopfAlgCat.quotient G.obj I),
        FiniteTypeCommHopfAlgCat.IsLeviQuotient (P := FiniteTypeCommHopfAlgCat.quotient G I) p →
        ∃ (σ : SmoothRep.{max u w} A (WithConv (M →ₐ[F] F)))
          (f : X ⟶ (normalizedParabolicInd.{a, u, u, w} A (PointTopology.quotientPointsMap F p)
            I.quotientPointsSubgroup_le_normalizer_unipotentRadicalPoints
            (one_lt_natCard_residueField (K := F) (R := ℕ))
            (fun g ↦ ⟨_, I.conjModulus_unipotentRadicalPoints_eq_zpow g⟩) r).obj σ),
          IsSimpleOrder (Subrepresentation σ.obj.ρ) ∧ IsCuspidal σ.obj.ρ ∧
            Injective f.hom.hom := by
  have : Algebra.Smooth F (FiniteTypeCommHopfAlgCat.of F (coordinateHopfAlgebra F (n + 1))) :=
    inferInstanceAs (Algebra.Smooth F (coordinateHopfAlgebra F (n + 1)))
  have : Nontrivial X.obj := X.nontrivial_of_nontrivial_subrepresentation
  obtain ⟨J, hnt, hlt⟩ := exists_standardWeight_forall_lt_subsingleton_coinvariants X.obj.ρ
  refine ⟨J, fun M p hp ↦ ?_⟩
  exact exists_isCuspidal_injective_hom_normalizedParabolicInd_of_surjective.{a, u, w}
    (isParabolic_weightParabolicDefiningHopfIdeal F _) hlt hp
    (quotientPointsMap_weightParabolicDefiningHopfIdeal_surjective F _ hp F) r
