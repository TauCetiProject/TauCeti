/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Smooth.Fiberwise
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.NumberTheory.HeckeRing.DoubleCosetSpan.Mul
public import TauCeti.Topology.Algebra.PointTopology.Basic
import TauCeti.Algebra.Algebra.Tower
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.IwahoriFactorization.Positive
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.Algebra.AlgebraicGroup.Dynamic.CartanDecomposition.Torus
import TauCeti.Algebra.Ring.Card
import TauCeti.Data.Nat.Cast.IsUnit
import TauCeti.NumberTheory.HeckeRing.CartanDecomposition
import TauCeti.RepresentationTheory.Smooth.Admissible.Uniform
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex

/-!
# Uniform admissibility for quasi-split groups with good reduction

Let `E` be a nonarchimedean local field with valuation ring `𝒪[E]`, and let `G` be a smooth affine
group over `𝒪[E]` with connected fibres. Let `λ` be a cocharacter of `G` over `𝒪[E]` such that
`P(λ)` and `P(-λ)` are parabolic subgroups, and such that the centralizer `Z(λ)` is a torus over
`𝒪[E]`. The torus need not be split. Then `P(λ)` and `P(-λ)` are opposite Borel subgroups over
`𝒪[E]`, so the generic fibre of `G` is quasi-split. The example to have in mind is a reductive
group scheme over `𝒪[E]`, that is, an unramified reductive group over `E` with a hyperspecial
maximal compact subgroup `G(𝒪[E])`, and a regular cocharacter `λ` of a maximal split torus.

This file proves Bernstein's uniform admissibility theorem for `G(E)`: if `k` is an algebraically
closed field in which the order of the residue field of `E` is invertible, then for every open
subgroup `K` of `G(E)` there is a constant that bounds the dimension of `V^K` for all irreducible
admissible representations `V` of `G(E)` over `k`.

The proof follows Bernstein. Let `K` be the congruence subgroup of `G(𝒪[E])` of a positive level. It
is normal in `G(𝒪[E])`, and it has an Iwahori factorization for `λ`. By the Cartan decomposition
`G(E) = G(𝒪[E]) T G(𝒪[E])`, for a finitely generated monoid `T` of elements of `Z(λ)(E)` that are
positive for `G(𝒪[E])`. Since `Z(λ)` is a torus, these elements are also positive for `K`. So the
Hecke algebra of `(G(E), K)` is a finite sum `∑ uᵢ C vⱼ` with a finitely generated commutative
subalgebra `C`, and this bounds the dimension of `V^K`
(`TauCeti.RepresentationTheory.Smooth.Admissible.Uniform`).

## Main results

* `TauCeti.HopfAlgebra.isHeckeTriple_map_congruenceSubgroup`: for every affine group `G` of finite
  type over `𝒪[E]`, the congruence subgroups of `G(𝒪[E])` are commensurated by `G(E)`.
* `TauCeti.Cocharacter.exists_finite_span_mul_adjoin_mul_span_eq_top`: the decomposition of the
  Hecke algebra for a congruence subgroup of positive level.
* `TauCeti.Cocharacter.exists_forall_rank_invariants_le`: uniform admissibility.

## References

* J. Bernstein, *Representations of `p`-adic groups* (lecture notes by K. E. Rumelhart, Harvard
  University, 1992), Chapter II, §§1.1, 1.4, 2.1 and 2.2.
* I. N. Bernstein, *All reductive `p`-adic groups are tame*, Functional Anal. Appl. 8 (1974), no. 2,
  91–93.
-/

public section

open Representation TensorProduct TauCeti.HopfAlgebra ValuativeRel WithConv
open scoped HeckeCosetModule Pointwise TauCeti.PointTopology

universe u w

namespace TauCeti

variable {E : Type u} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] {H : Type u} [CommRing H] [HopfAlgebra 𝒪[E] H]

variable (E H) in
/-- The image in `G(E)` of a congruence subgroup of `G(𝒪[E])` is open and compact. -/
private theorem isOpen_and_isCompact_map_congruenceSubgroup [Algebra.FiniteType 𝒪[E] H] (m : ℕ) :
    IsOpen (((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map (AlgHom.mapValue (Algebra.ofId 𝒪[E] E)) :
      Subgroup (WithConv (H →ₐ[𝒪[E]] E))) : Set (WithConv (H →ₐ[𝒪[E]] E))) ∧
    IsCompact (((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map
      (AlgHom.mapValue (Algebra.ofId 𝒪[E] E)) : Subgroup (WithConv (H →ₐ[𝒪[E]] E))) :
        Set (WithConv (H →ₐ[𝒪[E]] E))) := by
  rw [← IsScalarTower.toAlgHom_eq_ofId]
  exact ⟨isOpen_map_mapValue_of_congruenceSubgroup_le le_rfl,
    isCompact_map_mapValue_of_congruenceSubgroup_le le_rfl⟩

/-- The image in `G(E)` of a congruence subgroup of `G(𝒪[E])` is commensurated by `G(E)`. -/
instance HopfAlgebra.isHeckeTriple_map_congruenceSubgroup [Algebra.FiniteType 𝒪[E] H] (m : ℕ) :
    IsHeckeTriple (⊤ : Submonoid (WithConv (H →ₐ[𝒪[E]] E)))
      ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map (AlgHom.mapValue (Algebra.ofId 𝒪[E] E)))
      ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map (AlgHom.mapValue (Algebra.ofId 𝒪[E] E))) :=
  have h := isOpen_and_isCompact_map_congruenceSubgroup E H m
  .top_of_isCompact_of_isOpen h.2 h.1

namespace Cocharacter

variable [Algebra.Smooth 𝒪[E] H] [ConnectedSpace (PrimeSpectrum (𝓀[E] ⊗[𝒪[E]] H))]
  [ConnectedSpace (PrimeSpectrum (E ⊗[𝒪[E]] H))] {l : H →ₐc[𝒪[E]] LaurentPolynomial 𝒪[E]}
  (hl : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] H) (parabolicDefiningHopfIdeal l))
  (hl' : HopfIdeal.IsParabolicOver 𝒪[E] (.of 𝒪[E] H)
    (parabolicDefiningHopfIdeal l.oppositeCocharacter))
  (hT : smoothFiberwiseCommHopfAlgPropertyOver torusCommHopfAlgProperty 𝒪[E]
    (.quotient (.of 𝒪[E] H) (leviDefiningHopfIdeal l)))

include hl hl' hT

/-- **The Hecke algebra of a quasi-split group.** Let `G` be a smooth affine group over `𝒪[E]` with
connected fibres, and let `λ` be a cocharacter of `G` such that `P(λ)` and `P(-λ)` are parabolic
subgroups and the centralizer `Z(λ)` is a torus over `𝒪[E]`. Let `K` be the congruence subgroup of
`G(𝒪[E])` of level `𝓂[E] ^ m` with `m ≠ 0`. Then the Hecke ring of `(G(E), K)` over `A` is a finite
sum `∑ uᵢ C vⱼ`, where `C` is the subalgebra generated by a finite set `c` of commuting elements. -/
theorem exists_finite_span_mul_adjoin_mul_span_eq_top (A : Type*) [CommSemiring A] {m : ℕ}
    (hm : m ≠ 0) :
    ∃ u c v : Set (𝕋 (⊤ : Submonoid (WithConv (H →ₐ[𝒪[E]] E)))
        ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map (AlgHom.mapValue (Algebra.ofId 𝒪[E] E))) A),
      u.Finite ∧ c.Finite ∧ v.Finite ∧ c.Pairwise Commute ∧
      Submodule.span A u * Subalgebra.toSubmodule (Algebra.adjoin A c) * Submodule.span A v =
        ⊤ := by
  have := isMulCommutative_levi hT E
  obtain ⟨T, hTfg, hTle, h⟩ := exists_fg_range_mul_map_mul_range_eq_univ E hl hl' hT
  have hI : 𝓂[E] ^ m ≤ Ideal.jacobson ⊥ :=
    (Ideal.pow_le_self hm).trans (IsLocalRing.maximalIdeal_le_jacobson _)
  let ι : WithConv (H →ₐ[𝒪[E]] 𝒪[E]) →* WithConv (H →ₐ[𝒪[E]] E) :=
    AlgHom.mapValue (Algebra.ofId 𝒪[E] E)
  have hr : ι.range = (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ 0)).map ι := by
    rw [pow_zero, Ideal.one_eq_top, congruenceSubgroup_top, MonoidHom.range_eq_map]
  have : ((congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m)).map ι).IsFiniteRelIndex ι.range := by
    rw [hr]
    exact Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact
      (isOpen_and_isCompact_map_congruenceSubgroup E H m).1
      (isOpen_and_isCompact_map_congruenceSubgroup E H 0).2
  refine Subgroup.exists_finite_span_mul_adjoin_mul_span_eq_top_of_hasIwahoriFactorization
    (K₀ := ι.range) ?_
    (BialgHom.hasIwahoriFactorization_map_congruenceSubgroup l _ hI)
    (BialgHom.range_subtype_levi_le_normalizer_unipotent l) hTfg
    (hTle.trans (positiveSubmonoid_range_le_positiveSubmonoid_map_congruenceSubgroup E hT _ _ _)) h
  rw [MonoidHom.range_eq_map, ← Subgroup.normalizer_eq_top (congruenceSubgroup 𝒪[E] H (𝓂[E] ^ m))]
  exact Subgroup.le_normalizer_map _

/-- **Uniform admissibility for quasi-split groups with good reduction.** Let `G` be a smooth affine
group over the valuation ring `𝒪[E]` of a nonarchimedean local field `E`, with connected fibres. Let
`λ` be a cocharacter of `G` such that `P(λ)` and `P(-λ)` are parabolic subgroups and the centralizer
`Z(λ)` is a torus over `𝒪[E]`. Let `k` be an algebraically closed field in which the order of the
residue field of `E` is not zero. For every open subgroup `K` of `G(E)` there is a natural number
that bounds the dimension of `V^K` for all irreducible admissible representations `V` of `G(E)` over
`k`. -/
theorem exists_forall_rank_invariants_le {k : Type*} [Field k] [IsAlgClosed k]
    (hq : (Nat.card 𝓀[E] : k) ≠ 0) (K : OpenSubgroup (WithConv (H →ₐ[𝒪[E]] E))) :
    ∃ C : ℕ, ∀ (V : Type w) [AddCommGroup V] [Module k V]
      (ρ : Representation k (WithConv (H →ₐ[𝒪[E]] E)) V) [IsAdmissible ρ] [ρ.IsIrreducible],
      Module.rank k (invariants (ρ.comp K.subtype)) ≤ C := by
  obtain ⟨V, m, hm, hVm, hVc, hV, hVK⟩ :=
    exists_openSubgroup_eq_map_congruenceSubgroup (ringChar 𝓀[E]) (K.isOpen.mem_nhds K.one_mem)
  rw [IsScalarTower.toAlgHom_eq_ofId] at hVm
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc
  have : IsTopologicalGroup V := inferInstanceAs (IsTopologicalGroup V.toSubgroup)
  -- The residue characteristic divides the order of the residue field, so it is a unit in `k`.
  have hV' : HasUnitProOrder k V.toSubgroup :=
    hV.hasUnitProOrder (hq.isUnit.natCast_of_dvd (ringChar_dvd_natCard _))
  refine Representation.exists_forall_rank_invariants_le
    ⟨V.toSubgroup, hVK, V.isOpen, hVc, hV', ?_⟩
  rw [hVm]
  exact ⟨inferInstance, exists_finite_span_mul_adjoin_mul_span_eq_top hl hl' hT k hm⟩

end Cocharacter

end TauCeti
