/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.LinearAlgebra.Dual.Nonvanishing
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Representations that are compact modulo the centre, in terms of averages

Let `ρ` be a smooth representation of a topological group `G` such that the compact open subgroups
whose pro-order is invertible in the coefficients form a neighbourhood basis of `1`, and let `e_K`
be the averaging projector onto the vectors fixed by such a subgroup `K`. This file compares two
conditions: the matrix coefficients of `ρ` are supported in sets that are compact modulo the centre
(`Representation.HasCompactMatrixCoefficientsModCenter`), and so are all the functions
`g ↦ e_K (ρ(g) v)`. The second condition always implies the first, and over a field they are
equivalent. For representations that are compact, not only modulo the centre, the equivalence is
`Representation.hasCompactMatrixCoefficients_iff_hasCompactSupport_smoothAverage`.

Over a field, this file also proves that an admissible representation is compact modulo the centre
if and only if its smooth dual is.

## Main results

In the namespace `Representation`:

* `hasCompactMatrixCoefficientsModCenter_iff_isCompact_closure_image_support_smoothAverage`:
  the equivalence for smooth representations over a field.
* `HasCompactMatrixCoefficientsModCenter.of_isCompact_closure_image_support_smoothAverage`:
  the implication for all smooth representations over a commutative ring.
* `HasCompactMatrixCoefficientsModCenter.of_forall_apply_mem_coinvariantsKer`: a criterion in terms
  of the vectors `k w - w` with `k ∈ K`, without a condition on the pro-orders.
* `hasCompactMatrixCoefficientsModCenter_smoothDual_iff`: an admissible representation is compact
  modulo the centre if and only if its smooth dual is.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter II, §1.3, Theorem 11, pp. 34–37.
-/

public section

open Function Module Set
open scoped Pointwise

namespace Representation

section Average

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module A V] {ρ : Representation A G V} [IsSmooth ρ]

/-- For an open subgroup `K`, let `V(K)` be the span of the vectors `k w - w` with `k ∈ K`. If, for
every open subgroup `K` and every `v`, the vector `ρ(g) v` lies in `V(K)` for all `g` outside the
product of a compact set and the centre, then the representation is compact modulo the centre. -/
theorem HasCompactMatrixCoefficientsModCenter.of_forall_apply_mem_coinvariantsKer
    (h : ∀ (K : OpenSubgroup G) (v : V), ∃ C : Set G, IsCompact C ∧
      ∀ g ∉ C * (Subgroup.center G : Set G), ρ g v ∈ Coinvariants.ker (ρ.comp K.subtype)) :
    HasCompactMatrixCoefficientsModCenter ρ where
  isCompact_closure_image_support_matrixCoefficient {l} hl v := by
    obtain ⟨C, hC, h⟩ := h ⟨ρ.dual.stabilizer l, mem_smoothVectors_iff.1 hl⟩ v
    refine QuotientGroup.isCompact_closure_image_mk_of_subset_mul hC fun g ↦
      not_imp_comm.1 fun hg ↦ ?_
    -- `l` is fixed by its stabilizer `K`, so it vanishes on `V(K)`.
    have hker : Coinvariants.ker (ρ.comp (ρ.dual.stabilizer l).subtype) ≤ LinearMap.ker l :=
      Submodule.span_le.2 <| by
        rintro _ ⟨⟨k, w⟩, rfl⟩
        simpa [sub_eq_zero] using mem_stabilizer_dual_iff.1 k.property w
    exact (matrixCoefficient_apply ..).trans (hker (h g hg))

/-- Suppose that the compact open subgroups of `G` of invertible pro-order in `A` form a
neighbourhood basis of `1`. If, for every such subgroup `K`, the supports of all the functions
`g ↦ e_K (ρ(g) v)` of a smooth representation have relatively compact image in `G ⧸ Z(G)`, then the
representation is compact modulo the centre. -/
theorem HasCompactMatrixCoefficientsModCenter.of_isCompact_closure_image_support_smoothAverage
    (hG : TauCeti.HasCofinalUnitProOrder A G)
    (h : ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder A K) (v : V),
      IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
        support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)))) :
    HasCompactMatrixCoefficientsModCenter ρ where
  isCompact_closure_image_support_matrixCoefficient {l} hl v := by
    obtain ⟨K, hKc, hK, hKl⟩ := hG.exists_openSubgroup_subset
      ((mem_smoothVectors_iff.1 hl).mem_nhds (Subgroup.one_mem _))
    have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
    -- `l` is fixed by `K`, so it does not change when its argument is averaged over `K`.
    have hl' (g : G) : l (smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)) =
        ρ.matrixCoefficient l v g := by
      rw [matrixCoefficient_apply]
      exact map_smoothAverage_of_forall_apply_eq (ρ.comp (K : Subgroup G).subtype) hK l
        fun k ↦ mem_stabilizer_dual_iff.1 (hKl k.property) (ρ g v)
    exact (h K hK v).of_isClosed_subset isClosed_closure <| closure_mono <| image_mono <|
      support_subset_iff'.2 fun g hg ↦ by rw [← hl', notMem_support.1 hg, map_zero]

end Average

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- For a representation over a field that is compact modulo the centre and a compact open subgroup
`K` of invertible pro-order, the support of `g ↦ e_K (ρ(g) v)` has relatively compact image in
`G ⧸ Z(G)`. -/
theorem HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_smoothAverage
    [HasCompactMatrixCoefficientsModCenter ρ] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  have hKc : IsCompact (K : Set G) := isCompact_iff_compactSpace.2 ‹_›
  refine (QuotientGroup.isCompact_closure_image_mk_iff_finite K hKc).2 ?_
  -- Choose a point of the support in each double coset `K g Z(G)` that meets it. For every linear
  -- form `l`, the matrix coefficient of `l ∘ e_K` is nonzero at only finitely many of these points.
  choose g hg hgx using fun x : ↥(DoubleCoset.mk K.toSubgroup (Subgroup.center G) '' support fun g ↦
      smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v)) ↦ x.property
  refine Dual.finite_of_forall_finite_setOf_apply_ne_zero (k := k) hg fun l ↦ ?_
  have h := (QuotientGroup.isCompact_closure_image_mk_iff_finite K hKc).1
    (isCompact_closure_image_support_matrixCoefficient
      (ρ.comp_smoothAverage_mem_smoothVectors_dual K hK l) v)
  refine (h.preimage Subtype.val_injective.injOn).subset fun x hx ↦ ⟨g x, ?_, hgx x⟩
  rwa [mem_support, matrixCoefficient_apply, LinearMap.comp_apply]

/-- **Compactness modulo the centre in terms of averages.** Suppose that the compact open subgroups
of `G` of invertible pro-order in the field `k` form a neighbourhood basis of `1`. A smooth
representation is compact modulo the centre if and only if the support of `g ↦ e_K (ρ(g) v)` has
relatively compact image in `G ⧸ Z(G)` for every vector `v` and every such subgroup `K`. -/
theorem hasCompactMatrixCoefficientsModCenter_iff_isCompact_closure_image_support_smoothAverage
    [IsSmooth ρ] (hG : TauCeti.HasCofinalUnitProOrder k G) :
    HasCompactMatrixCoefficientsModCenter ρ ↔
      ∀ (K : OpenSubgroup G) [CompactSpace K] (hK : TauCeti.HasUnitProOrder k K) (v : V),
        IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
          support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) :=
  ⟨fun _ K _ hK v ↦
    HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_smoothAverage K hK v,
    fun h ↦ .of_isCompact_closure_image_support_smoothAverage hG h⟩

/-- **The smooth dual of an admissible representation that is compact modulo the centre is compact
modulo the centre**, over a field in which the compact open subgroups of `G` of invertible pro-order
form a neighbourhood basis of `1`. -/
theorem HasCompactMatrixCoefficientsModCenter.smoothDual [HasCompactMatrixCoefficientsModCenter ρ]
    [IsAdmissible ρ] (hG : TauCeti.HasCofinalUnitProOrder k G) :
    HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual where
  isCompact_closure_image_support_matrixCoefficient {b} hb f := by
    -- The smooth linear form `b` is the evaluation at a vector `v`.
    obtain ⟨v, hv⟩ := ((ρ.smoothDualEval_bijective_iff_isAdmissible hG).2 ‹_›).2 ⟨b, hb⟩
    have hb' : b = (ρ.smoothDualEval v : Dual k _) := (congrArg Subtype.val hv).symm
    have he : support (ρ.smoothDual.matrixCoefficient b f) =
        (support (ρ.matrixCoefficient (f : Dual k V) v))⁻¹ := by
      ext g
      simp [matrixCoefficient_apply, hb', Dual.transpose_apply]
    rw [he, ← QuotientGroup.coe_mk', Set.image_inv, ← inv_closure]
    exact (isCompact_closure_image_support_matrixCoefficient f.property v).inv

/-- An admissible representation is compact modulo the centre if and only if its smooth dual is,
over a field in which the compact open subgroups of `G` of invertible pro-order form a neighbourhood
basis of `1`. -/
theorem hasCompactMatrixCoefficientsModCenter_smoothDual_iff [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ↔
      HasCompactMatrixCoefficientsModCenter ρ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ .smoothDual hG⟩
  have := IsAdmissible.smoothDual (ρ := ρ) hG
  have := HasCompactMatrixCoefficientsModCenter.smoothDual
    (V := ρ.dual.smoothVectors.toSubmodule) (ρ := ρ.smoothDual) hG
  exact .of_injective (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
    (σ := ρ.smoothDual.smoothDual) hG ρ.smoothDualEval (ρ.smoothDualEval_injective hG)

end Field

end Representation
