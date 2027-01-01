/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.UnipotentRadical.Topology
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.Algebra.AlgebraicGroup.Unipotent.CompactExhaustion
import TauCeti.Algebra.Group.Subgroup.SubgroupOf
import TauCeti.RepresentationTheory.Smooth.Jacquet.Adjunction

/-!
# Parabolic induction preserves injectives and Jacquet functors preserve projectives

Let `P = M ⋉ N` be a parabolic subgroup of a group `G`, given by the projection `φ : P → M` with
kernel `N` and the inclusion `ι : M → P`. By first adjointness, the normalized Jacquet functor `r_P`
on smooth representations of `G` is left adjoint to normalized parabolic induction `i_P^G`, if
conjugation by elements of `N` has modulus `1` on `N`. Therefore

* `i_P^G` preserves injective objects if `r_P` is exact, for instance if `N` is the union of a
  directed family of compact subgroups whose pro-orders are invertible in the coefficient ring;
* `r_P` preserves projective objects if `i_P^G` is exact, for instance if `G` is locally profinite
  and `G ⧸ P` is compact.

There are variants without the condition on the modulus, under stronger exactness hypotheses, on
functors defined on all smooth representations of `P`: `i_P^G` preserves injective objects if the
normalized Jacquet functor is exact on smooth representations of `P`, and `r_P` preserves projective
objects if smooth induction from `P` to `G` is exact. The second one is a statement about
restriction from `G` to `P`: as a functor on the smooth representations of `P`, the Jacquet functor
always preserves projective objects.

Inflation along `φ`, and hence unnormalised parabolic induction, preserves injective objects without
a section `ι` of `φ`: it is enough that `φ` is a quotient map and that the coinvariants of its
kernel preserve monomorphisms. This applies to the projection of the rational points of a parabolic
subgroup, over a nonarchimedean local field, to the quotient by the rational points of its unipotent
radical, if the residue characteristic is a unit in the coefficient ring.

## Main results

* `TauCeti.SmoothRep.preservesProjectiveObjects_jacquetFunctor`,
  `TauCeti.SmoothRep.preservesProjectiveObjects_normalizedJacquetFunctor`: the Jacquet functors on
  smooth representations of `P` preserve projective objects.
* `TauCeti.SmoothRep.preservesProjectiveObjects_resFunctor_comp_normalizedJacquetFunctor`: `r_P`
  preserves projective objects on smooth representations of `G` if smooth induction from `P` to `G`
  preserves epimorphisms.
* `TauCeti.SmoothRep.preservesInjectiveObjects_normalizedParabolicInd`: `i_P^G` preserves injective
  objects if the normalized Jacquet functor on smooth representations of `P` preserves
  monomorphisms.
* In the namespace `TauCeti.SmoothRep`,
  `preservesProjectiveObjects_resFunctor_comp_normalizedJacquetFunctor_of_preservesEpimorphisms`
  and `preservesInjectiveObjects_normalizedParabolicInd_of_preservesMonomorphisms_resFunctor_comp`:
  `r_P` preserves projective objects if `i_P^G` preserves epimorphisms, and `i_P^G` preserves
  injective objects if `r_P` preserves monomorphisms. Here `r_P` is a functor on smooth
  representations of `G`. There are similar results for the unnormalised functors and for twists by
  any smooth character of `P` that is trivial on `N`.
* `TauCeti.SmoothRep.preservesInjectiveObjects_resFunctor_of_preservesMonomorphisms_jacquetFunctor`:
  inflation from `M` to `P` preserves injective objects if the Jacquet functor preserves
  monomorphisms.
* `TauCeti.HopfIdeal.preservesInjectiveObjects_resFunctor_leviQuotientMap`,
  `TauCeti.HopfIdeal.preservesInjectiveObjects_parabolicInd`: over a nonarchimedean local field
  whose residue characteristic is a unit in the coefficient ring, inflation from the quotient of the
  rational points of a closed subgroup by those of its unipotent radical preserves injective
  objects, and so does unnormalised parabolic induction.
* `TauCeti.SmoothRep.preservesProjectiveObjects_normalizedJacquetFunctorGL`,
  `TauCeti.SmoothRep.preservesInjectiveObjects_normalizedParabolicIndGL`: the case of `GL m F`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), Theorem 3.2.4.
-/

public section

open CategoryTheory Representation Topology ValuativeRel
open scoped TauCeti.PointTopology

universe u v v' w

namespace TauCeti.SmoothRep

section Inflation

variable {A : Type u} [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M] {N : Subgroup P}
  [N.Normal] (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m) (hN : N = (φ : P →* M).ker)

include hι hN

/-- **The Jacquet functor preserves projective objects** on the smooth representations of
`P = M ⋉ N`, over every commutative coefficient ring: it is left adjoint to inflation, which is
exact. -/
theorem preservesProjectiveObjects_jacquetFunctor :
    (jacquetFunctor.{w} A N ι).PreservesProjectiveObjects :=
  have : SeparatelyContinuousMul M :=
    have hι' := Function.LeftInverse.isEmbedding hι φ.continuous ι.continuous
    hι'.isInducing.separatelyContinuousMul ι
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (jacquetResAdjunction A φ ι hι hN)

/-- **Inflation from the Levi factor preserves injective objects** if the Jacquet functor preserves
monomorphisms. -/
theorem preservesInjectiveObjects_resFunctor_of_preservesMonomorphisms_jacquetFunctor
    [(jacquetFunctor.{w} A N ι).PreservesMonomorphisms] :
    (resFunctor.{w} A φ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (jacquetResAdjunction A φ ι hι hN)

end Inflation

section Adjunction

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P : Subgroup G} {M : Type v'} [Group M] [TopologicalSpace M]
  {N : Subgroup P} [N.Normal] (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
  (hN : N = (φ : P →* M).ker)

include hι hN

/-- **The Jacquet functor preserves projective objects** on the smooth representations of `G` if
unnormalised parabolic induction preserves epimorphisms, for instance if it is exact. -/
theorem preservesProjectiveObjects_resFunctor_comp_jacquetFunctor_of_preservesEpimorphisms
    [(parabolicInd.{u, v, v', w} A P φ).PreservesEpimorphisms] :
    (resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
      jacquetFunctor A N ι).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN)

/-- **Unnormalised parabolic induction preserves injective objects** if the Jacquet functor on
smooth representations of `G` preserves monomorphisms, for instance if it is exact. -/
theorem preservesInjectiveObjects_parabolicInd_of_preservesMonomorphisms_resFunctor_comp
    [(resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
      jacquetFunctor A N ι).PreservesMonomorphisms] :
    (parabolicInd.{u, v, v', w} A P φ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (jacquetParabolicIndAdjunction.{u, v, v', w} A φ ι hι hN)

variable [SeparatelyContinuousMul M] {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
  (hδN : ∀ n ∈ N, δ n = 1)

include hδN

/-- **Twisted Jacquet functors preserve projective objects** on the smooth representations of `G`
if parabolic induction twisted by `δ` preserves epimorphisms. Here `δ` is a smooth character of `P`
that is trivial on `N`. -/
theorem preservesProjectiveObjects_resFunctor_comp_jacquetFunctor_comp_twist
    [(twistedParabolicInd.{u, v, v', w} A P φ hδ).PreservesEpimorphisms] :
    (resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
      jacquetFunctor A N ι ⋙
        twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN)

/-- **Twisted parabolic induction preserves injective objects** if the twisted Jacquet functor on
smooth representations of `G` preserves monomorphisms. Here the twist is by a smooth character `δ`
of `P` that is trivial on `N`. -/
theorem preservesInjectiveObjects_twistedParabolicInd_of_preservesMonomorphisms_resFunctor_comp
    [(resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
      jacquetFunctor A N ι ⋙
        twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).PreservesMonomorphisms] :
    (twistedParabolicInd.{u, v, v', w} A P φ hδ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (twistedJacquetAdjunction.{u, v, v', w} A φ ι hι hN hδ hδN)

end Adjunction

section Normalized

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N : Subgroup G} [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  [(N.subgroupOf P).Normal] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
  (hN : N.subgroupOf P = (φ : P →* M).ker) (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ}
  (hq : 1 < q)
  (h : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k) (r : Aˣ)

include hι hN

/-- **The normalized Jacquet functor preserves projective objects** on the smooth representations of
`P`, over every commutative coefficient ring. -/
theorem preservesProjectiveObjects_normalizedJacquetFunctor :
    (normalizedJacquetFunctor.{u, v, v', w} A ι hP hq h r).PreservesProjectiveObjects :=
  have := preservesProjectiveObjects_jacquetFunctor.{u, v, v', w} (A := A) φ ι hι hN
  inferInstance

/-- **The normalized Jacquet functor `r_P` preserves projective objects** on the smooth
representations of `G` if smooth induction from `P` to `G` preserves epimorphisms, on all smooth
representations of `P`. This holds if `G` is locally profinite and `G ⧸ P` is compact. -/
theorem preservesProjectiveObjects_resFunctor_comp_normalizedJacquetFunctor
    [(indFunctor.{u, v, w} A P).PreservesEpimorphisms] :
    (resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
      normalizedJacquetFunctor A ι hP hq h r).PreservesProjectiveObjects :=
  have := preservesProjectiveObjects_jacquetFunctor.{u, v, v', max v w} (A := A) φ ι hι hN
  inferInstance

/-- **Normalized parabolic induction `i_P^G` preserves injective objects** if the normalized Jacquet
functor on smooth representations of `P` preserves monomorphisms. This asks more than exactness of
`r_P` on smooth representations of `G`, but nothing about the modulus of conjugation by elements of
`N`. -/
theorem preservesInjectiveObjects_normalizedParabolicInd
    [(normalizedJacquetFunctor.{u, v, v', max v w} A ι hP hq h r).PreservesMonomorphisms] :
    (normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).PreservesInjectiveObjects :=
  -- `r_P` is the unnormalised Jacquet functor followed by a twist, which is an equivalence.
  have : (jacquetFunctor.{max v w} A (N.subgroupOf P) ι).PreservesMonomorphisms :=
    Functor.preservesMonomorphisms_of_preserves_of_reflects _
      (twist ((N.modulusChar hP hq h r).comp (ι : M →* P))⁻¹
        ((Subgroup.isSmoothCharacter_modulusChar hP hq h r).comp ι.continuous).inv)
  have := preservesInjectiveObjects_resFunctor_of_preservesMonomorphisms_jacquetFunctor.{u, v, v',
    max v w} (A := A) φ ι hι hN
  inferInstance

variable (hmod : ∀ p : P, (p : G) ∈ N → N.conjModulus (Subgroup.inclusion hP p) = 1)

include hmod

/-- **The normalized Jacquet functor `r_P` preserves projective objects** on the smooth
representations of `G` if normalized parabolic induction `i_P^G` preserves epimorphisms, for
instance if it is exact. Here conjugation by an element of `N` has modulus `1` on `N`, which holds
if `N` is a union of compact subgroups. -/
theorem
    preservesProjectiveObjects_resFunctor_comp_normalizedJacquetFunctor_of_preservesEpimorphisms
    [(normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).PreservesEpimorphisms] :
    (resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
      normalizedJacquetFunctor A ι hP hq h r).PreservesProjectiveObjects :=
  preservesProjectiveObjects_resFunctor_comp_jacquetFunctor_comp_twist.{u, v, v', w} φ ι hι hN
    (Subgroup.isSmoothCharacter_modulusChar hP hq h r) fun n hn ↦
      Subgroup.modulusChar_apply_eq_one hP hq h r (hmod n hn)

/-- **Normalized parabolic induction `i_P^G` preserves injective objects** if the normalized Jacquet
functor `r_P` on smooth representations of `G` preserves monomorphisms, for instance if it is exact.
Here conjugation by an element of `N` has modulus `1` on `N`, which holds if `N` is a union of
compact subgroups. -/
theorem preservesInjectiveObjects_normalizedParabolicInd_of_preservesMonomorphisms_resFunctor_comp
    [(resFunctor.{max v w} A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
      normalizedJacquetFunctor A ι hP hq h r).PreservesMonomorphisms] :
    (normalizedParabolicInd.{u, v, v', w} A φ hP hq h r).PreservesInjectiveObjects :=
  preservesInjectiveObjects_twistedParabolicInd_of_preservesMonomorphisms_resFunctor_comp.{u, v, v',
    w} φ ι hι hN (Subgroup.isSmoothCharacter_modulusChar hP hq h r) fun n hn ↦
      Subgroup.modulusChar_apply_eq_one hP hq h r (hmod n hn)

end Normalized

section GeneralLinear

variable {A : Type u} [CommRing A] {m : Type v'} [Fintype m] [DecidableEq m] {α : Type*}
  [LinearOrder α] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {b : m → α} (r : Aˣ)

/-- **The normalized Jacquet functor for `GL m F` preserves projective objects**, over every
commutative ring of coefficients. -/
instance preservesProjectiveObjects_normalizedJacquetFunctorGL :
    (normalizedJacquetFunctorGL.{u, v, v', max v v' w} A (F := F) b r).PreservesProjectiveObjects :=
  Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
    (normalizedJacquetAdjunctionGL.{u, v, v', w} A b r)

/-- **Normalized parabolic induction for `GL m F` preserves injective objects** if the normalized
Jacquet functor preserves monomorphisms. -/
instance preservesInjectiveObjects_normalizedParabolicIndGL
    [(normalizedJacquetFunctorGL.{u, v, v', max v v' w} A (F := F) b r).PreservesMonomorphisms] :
    (normalizedParabolicIndGL.{u, v, v', w} A (F := F) b r).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (normalizedJacquetAdjunctionGL.{u, v, v', w} A b r)

end GeneralLinear

end TauCeti.SmoothRep

namespace TauCeti.HopfIdeal

open SmoothRep

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {p : ℕ} [CharP 𝓀[F] p] {G : FiniteTypeCommHopfAlgCat.{u, u} F}
  {A : Type v} [CommRing A]

/-- Let `B` be a closed subgroup of an affine group `G` of finite type over a nonarchimedean local
field `F`, with unipotent radical `N`. If the residue characteristic of `F` is a unit in `A`, then
inflation of smooth representations along `B(F) → B(F) ⧸ N(F)` preserves injective objects. -/
theorem preservesInjectiveObjects_resFunctor_leviQuotientMap (B : HopfIdeal F G)
    (hp : IsUnit (p : A)) :
    (resFunctor.{w} A B.leviQuotientMap).PreservesInjectiveObjects := by
  obtain ⟨K, hK, hN, hKA⟩ :=
    B.exists_monotone_compactSpace_hasUnitProOrder_unipotentRadicalPoints_eq_iSup hp
  have hle (i) := (le_iSup K i).trans (hN.ge.trans B.unipotentRadicalPoints_le)
  have hc (i) := (hKA i).1
  -- The compact subgroups `K i` of `G(F)` lie in `B(F)`, and there they exhaust `N(F)`.
  let K' (i) := (K i).subgroupOf
    (CommHopfAlgCat.quotientPointsSubgroup G.obj B (CommAlgCat.of F F))
  have hcK' (i) : CompactSpace (K' i) :=
    (Subgroup.subgroupOfContinuousMulEquivOfLe (hle i)).symm.toHomeomorph.compactSpace
  exact preservesInjectiveObjects_resFunctor_of_hasUnitProOrder _ (QuotientGroup.isQuotientMap_mk _)
    (K := K') (Monotone.directed_le fun i j hij ↦ Subgroup.subgroupOf_mono _ (hK hij))
    ((QuotientTopGroup.ker_mk _).trans <|
      (congrArg (Subgroup.subgroupOf · _) hN).trans (Subgroup.subgroupOf_iSup hle))
    fun i ↦ (Subgroup.hasUnitProOrder_subgroupOf_iff (hle i)).2 (hKA i).2

/-- **Parabolic induction over a nonarchimedean local field preserves injective objects** if the
residue characteristic is a unit in the coefficient ring. Here `B` is a closed subgroup of an affine
group `G`, such as a parabolic subgroup of a reductive group, with unipotent radical `N`, and
representations of `B(F) ⧸ N(F)` are inflated to `B(F)` and induced to `G(F)`. -/
theorem preservesInjectiveObjects_parabolicInd (B : HopfIdeal F G) (hp : IsUnit (p : A)) :
    (parabolicInd.{v, u, u, w} A _ B.leviQuotientMap).PreservesInjectiveObjects :=
  have := B.preservesInjectiveObjects_resFunctor_leviQuotientMap.{u, v, max u w} hp
  inferInstance

end TauCeti.HopfIdeal
