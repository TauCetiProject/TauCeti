/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Stabilizer
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Support

/-!
# Representations that are compact modulo the centre, in terms of averages

Let `ρ` be a smooth representation of a topological group `G` with a compact open subgroup whose
pro-order is invertible in the coefficients, and let `e_K` be the averaging projector onto the
vectors fixed by such a subgroup `K`. This file compares two conditions: the matrix coefficients of
`ρ` for smooth linear forms are supported in sets that are compact modulo the centre
(`Representation.HasCompactMatrixCoefficientsModCenter`), and so are all the functions
`g ↦ e_K (ρ(g) v)`. The second condition always implies the first, and over a field they are
equivalent. For representations that are compact, not only modulo the centre, the equivalence is
`Representation.hasCompactMatrixCoefficients_iff_hasCompactSupport_smoothAverage`, which assumes
that the compact open subgroups of invertible pro-order form a neighbourhood basis of `1`.

The kernel of `e_K` is the span `V(K)` of the vectors `k w - w` with `k ∈ K`, so `e_K (ρ(g) v)` is
zero exactly when the class of `ρ(g) v` in the coinvariants `V_K = V / V(K)` is. There are two
statements on these classes, without a condition on pro-orders. If, for every open subgroup `K`, the
vectors `ρ(g) v` lie in `V(K)` for all `g` outside the product of a compact set and the centre, then
`ρ` is compact modulo the centre. Conversely, if `ρ` is compact modulo the centre, then over a field
and for every open subgroup `K`, the support of `g ↦ [ρ(g) v]` has relatively compact image in
`G ⧸ Z(G)`.

Over a field, this file also proves that an admissible representation is compact modulo the centre
if and only if its smooth dual is.

## Main results

In the namespace `Representation`:

* `hasCompactMatrixCoefficientsModCenter_iff_isCompact_closure_image_support_smoothAverage`:
  the equivalence for smooth representations over a field.
* `HasCompactMatrixCoefficientsModCenter.of_isCompact_closure_image_support_smoothAverage`:
  the implication for all smooth representations over a commutative ring.
* `HasCompactMatrixCoefficientsModCenter.of_forall_apply_mem_coinvariantsKer`: the sufficient
  condition in terms of `V(K)` for all open subgroups `K`.
* `isCompact_closure_image_support_coinvariantsMk_of_forall_apply_mem_coinvariantsKer`: the same
  condition for one open subgroup `K` and one vector `v` gives the statement on the classes of
  `ρ(g) v` in `V_K`, modulo any subgroup of `G`. For the averages `e_K (ρ(g) v)` this is
  `isCompact_closure_image_support_smoothAverage_of_forall_apply_mem_coinvariantsKer`.
* `HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_coinvariantsMk`: the
  support of the classes of `ρ(g) v` in `V_K` for an open subgroup `K`, when `ρ` is compact modulo
  the centre. It is the case of the centre in
  `OpenSubgroup.isCompact_closure_image_mk_support_of_forall_dual`.
* `hasCompactMatrixCoefficientsModCenter_smoothDual_iff`: an admissible representation is compact
  modulo the centre if and only if its smooth dual is.
* `HasCompactMatrixCoefficientsModCenter.of_smoothDual` and
  `HasCompactMatrixCoefficientsModCenter.smoothDual_of_surjective`: over a commutative semiring, one
  implication holds for all smooth representations, and the other if evaluation into the smooth
  bidual is surjective.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §1.3, Theorem 11, pp. 34–37.
-/

public section

open Function Module Set
open scoped Pointwise

namespace Representation

section Average

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [AddCommGroup V] [Module A V]
  {ρ : Representation A G V}

/-- Let `K` be an open subgroup and `V(K)` the span of the vectors `k w - w` with `k ∈ K`. If
`ρ(g) v` lies in `V(K)` for all `g` outside the product of a compact set and a subgroup `N`, for
instance the centre, then the support of the function `g ↦ [ρ(g) v]` with values in the coinvariants
`V_K` has relatively compact image in `G ⧸ N`. -/
theorem isCompact_closure_image_support_coinvariantsMk_of_forall_apply_mem_coinvariantsKer
    [SeparatelyContinuousMul G] (K : OpenSubgroup G) {v : V} {C : Set G} {N : Subgroup G}
    (hC : IsCompact C)
    (h : ∀ g ∉ C * (N : Set G), ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype)) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ N) ''
      support fun g ↦ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v))) := by
  have hst := K.isOpen_stabilizer_support_of_forall_mul_eq
    (f := fun g ↦ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v)) fun u hu g ↦
      ρ.coinvariantsMk_map_mul_apply K.toSubgroup.subtype ⟨u, hu⟩ g v
  rw [(QuotientGroup.isClopen_image_mk_of_isOpen_stabilizer N hst).isClosed.closure_eq]
  exact QuotientGroup.isCompact_image_mk_of_isOpen_stabilizer_of_subset_mul hst hC
    (support_subset_iff'.2 fun g hg ↦ (Coinvariants.mk_eq_zero _).2 (h g hg))

variable [IsSmooth ρ]

/-- For an open subgroup `K`, let `V(K)` be the span of the vectors `k w - w` with `k ∈ K`. If, for
every open subgroup `K` and every `v`, the vector `ρ(g) v` lies in `V(K)` for all `g` outside the
product of a compact set and the centre, then the representation is compact modulo the centre. -/
theorem HasCompactMatrixCoefficientsModCenter.of_forall_apply_mem_coinvariantsKer
    [SeparatelyContinuousMul G]
    (h : ∀ (K : OpenSubgroup G) (v : V), ∃ C : Set G, IsCompact C ∧ ∀ g ∉
      C * (Subgroup.center G : Set G), ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype)) :
    HasCompactMatrixCoefficientsModCenter ρ where
  isCompact_closure_image_support_matrixCoefficient {l} hl v := by
    -- `l` is fixed by an open subgroup `K`, so it vanishes on `V(K)`.
    obtain ⟨K, hK⟩ :=
      (ρ.mem_smoothVectors_dual_iff_exists_openSubgroup_coinvariantsKer_le).1 hl
    obtain ⟨C, hC, h⟩ := h K v
    refine (isCompact_closure_image_support_coinvariantsMk_of_forall_apply_mem_coinvariantsKer
      K hC h).of_isClosed_subset isClosed_closure <| closure_mono <| image_mono <|
        support_subset_iff'.2 fun g hg ↦ ?_
    rw [matrixCoefficient_apply,
      LinearMap.mem_ker.1 (hK ((Coinvariants.mk_eq_zero _).1 (notMem_support.1 hg)))]

/-- Let `K` be a compact open subgroup of invertible pro-order and `V(K)` the span of the vectors
`k w - w` with `k ∈ K`. If `ρ(g) v` lies in `V(K)` for all `g` outside the product of a compact set
and a subgroup `N`, for instance the centre, then the support of `g ↦ e_K (ρ(g) v)` has relatively
compact image in `G ⧸ N`. -/
theorem isCompact_closure_image_support_smoothAverage_of_forall_apply_mem_coinvariantsKer
    [SeparatelyContinuousMul G] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder A K) {v : V} {C : Set G} {N : Subgroup G} (hC : IsCompact C)
    (h : ∀ g ∉ C * (N : Set G), ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype)) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ N) ''
      support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  rw [support_smoothAverage_eq_support_coinvariantsMk]
  exact isCompact_closure_image_support_coinvariantsMk_of_forall_apply_mem_coinvariantsKer K hC h

/-- Suppose that some compact open subgroup of `G` has invertible pro-order in `A`. If, for every
such subgroup `K`, the supports of all the functions `g ↦ e_K (ρ(g) v)` of a smooth representation
have relatively compact image in `G ⧸ Z(G)`, then the representation is compact modulo the
centre. -/
theorem HasCompactMatrixCoefficientsModCenter.of_isCompact_closure_image_support_smoothAverage
    [SeparatelyContinuousMul G] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder A U₀)
    (h : ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder A K) (v : V),
      IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
        support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)))) :
    HasCompactMatrixCoefficientsModCenter ρ where
  isCompact_closure_image_support_matrixCoefficient {l} hl v := by
    -- `l` does not change when its argument is averaged over a suitable `K`.
    obtain ⟨K, _, hK, hKl⟩ := ρ.exists_openSubgroup_comp_smoothAverage_eq hU₀ hA hl
    refine (h K hK v).of_isClosed_subset isClosed_closure <| closure_mono <| image_mono <|
      support_subset_iff'.2 fun g hg ↦ ?_
    rw [matrixCoefficient_apply, ← hKl, LinearMap.comp_apply, notMem_support.1 hg, map_zero]

end Average

section SmoothDual

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] {ρ : Representation A G V}

/-- A smooth representation is compact modulo the centre if its smooth dual is. -/
theorem HasCompactMatrixCoefficientsModCenter.of_smoothDual [IsSmooth ρ]
    [HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual] :
    HasCompactMatrixCoefficientsModCenter ρ where
  isCompact_closure_image_support_matrixCoefficient {l} hl v :=
    (isCompact_closure_image_mk_support_matrixCoefficient_smoothDual_iff _ ⟨l, hl⟩ v).1 <|
      isCompact_closure_image_support_matrixCoefficient (ρ.smoothDualEval v).property _

/-- **The smooth dual of a representation that is compact modulo the centre is compact modulo the
centre** if every smooth linear form on it is the evaluation at a vector. For admissible
representations over a field this is
`Representation.HasCompactMatrixCoefficientsModCenter.smoothDual`. The analogue for compact
representations is `Representation.HasCompactMatrixCoefficients.smoothDual_of_surjective`. -/
theorem HasCompactMatrixCoefficientsModCenter.smoothDual_of_surjective
    [HasCompactMatrixCoefficientsModCenter ρ] (h : Surjective ρ.smoothDualEval) :
    HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual where
  isCompact_closure_image_support_matrixCoefficient {b} hb f := by
    obtain ⟨v, hv⟩ := h ⟨b, hb⟩
    obtain rfl : (ρ.smoothDualEval v : Dual A _) = b := congrArg Subtype.val hv
    exact (isCompact_closure_image_mk_support_matrixCoefficient_smoothDual_iff _ f v).2
      (isCompact_closure_image_support_matrixCoefficient f.property v)

end SmoothDual

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- For a representation over a field that is compact modulo the centre and an open subgroup `K`,
the classes of `ρ(g) v` in the coinvariants `V_K` are zero for `g` outside a set with relatively
compact image in `G ⧸ Z(G)`. -/
theorem HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_coinvariantsMk
    [HasCompactMatrixCoefficientsModCenter ρ] (K : OpenSubgroup G) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      support fun g ↦ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v))) :=
  K.isCompact_closure_image_mk_support_of_forall_dual (k := k)
    (fun u hu g ↦ ρ.coinvariantsMk_map_mul_apply K.toSubgroup.subtype ⟨u, hu⟩ g v) fun l ↦ by
      simpa only [funext (ρ.matrixCoefficient_apply _ v), LinearMap.comp_apply] using
        isCompact_closure_image_support_matrixCoefficient
          (ρ.comp_coinvariantsMk_mem_smoothVectors_dual K l) v

/-- For a representation over a field that is compact modulo the centre and a compact open subgroup
`K` of invertible pro-order, the support of `g ↦ e_K (ρ(g) v)` has relatively compact image in
`G ⧸ Z(G)`. -/
theorem HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_smoothAverage
    [HasCompactMatrixCoefficientsModCenter ρ] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  rw [support_smoothAverage_eq_support_coinvariantsMk]
  exact isCompact_closure_image_support_coinvariantsMk K v

/-- **Compactness modulo the centre in terms of averages.** Suppose that some compact open subgroup
of `G` has invertible pro-order in the field `k`. A smooth representation is compact modulo the
centre if and only if the support of `g ↦ e_K (ρ(g) v)` has relatively compact image in `G ⧸ Z(G)`
for every vector `v` and every such subgroup `K`. -/
theorem hasCompactMatrixCoefficientsModCenter_iff_isCompact_closure_image_support_smoothAverage
    [IsSmooth ρ] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficientsModCenter ρ ↔
      ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V),
        IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
          support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) :=
  ⟨fun _ K _ hK v ↦
    HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_smoothAverage K hK v,
    fun h ↦ .of_isCompact_closure_image_support_smoothAverage hU₀ hA h⟩

/-- **The smooth dual of an admissible representation that is compact modulo the centre is compact
modulo the centre**, over a field in which some compact open subgroup of `G` has invertible
pro-order. The analogue for compact representations is
`Representation.HasCompactMatrixCoefficients.smoothDual`. -/
theorem HasCompactMatrixCoefficientsModCenter.smoothDual
    [HasCompactMatrixCoefficientsModCenter ρ] [IsAdmissible ρ]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual :=
  .smoothDual_of_surjective (ρ.smoothDualEval_surjective hU₀ hA)

/-- An admissible representation is compact modulo the centre if and only if its smooth dual is,
over a field in which some compact open subgroup of `G` has invertible pro-order. -/
theorem hasCompactMatrixCoefficientsModCenter_smoothDual_iff
    [IsAdmissible ρ] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ↔
      HasCompactMatrixCoefficientsModCenter ρ :=
  ⟨fun _ ↦ .of_smoothDual, fun _ ↦ .smoothDual hU₀ hA⟩

end Field

end Representation
