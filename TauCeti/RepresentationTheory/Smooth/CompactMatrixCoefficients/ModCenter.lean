/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactMatrixCoefficients
import TauCeti.LinearAlgebra.Dual.Nonvanishing
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.Topology.Algebra.Group.Quotient.Compact

/-!
# Representations that are compact modulo the centre, in terms of averages

Let `ρ` be a smooth representation of a topological group `G` with a compact open subgroup whose
pro-order is invertible in the coefficients, and let `e_K` be the averaging projector onto the
vectors fixed by such a subgroup `K`. This file compares two conditions: the matrix coefficients of
`ρ` for smooth linear forms are supported in sets that are compact modulo the centre
(`Representation.HasCompactMatrixCoefficientsModCenter`), and so are all the functions
`g ↦ e_K (ρ(g) v)`. The second condition always implies the first, and over a field they are
equivalent. For representations that are compact, not only modulo the centre, the equivalence is
`Representation.hasCompactMatrixCoefficients_iff_hasCompactSupport_smoothAverage`.

The kernel of `e_K` is the span `V(K)` of the vectors `k w - w` with `k ∈ K`, so `e_K (ρ(g) v)` is
zero exactly when the class of `ρ(g) v` in the coinvariants `V_K = V / V(K)` is. There are two
statements on these classes, without a condition on pro-orders. If, for every open subgroup `K`, the
vectors `ρ(g) v` lie in `V(K)` for all `g` outside the product of a compact set and the centre, then
`ρ` is compact modulo the centre. Conversely, if `ρ` is compact modulo the centre, then over a field
and for every compact open subgroup `K`, the support of `g ↦ [ρ(g) v]` has relatively compact image
in `G ⧸ Z(G)`.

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
* `HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_coinvariantsMk`: the
  support of the classes of `ρ(g) v` in `V_K` for a compact open subgroup `K`.
* `hasCompactMatrixCoefficientsModCenter_smoothDual_iff`: an admissible representation is compact
  modulo the centre if and only if its smooth dual is.
* `HasCompactMatrixCoefficientsModCenter.of_smoothDual`: one implication holds for all smooth
  representations over a commutative semiring.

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
  {ρ : Representation A G V} [IsSmooth ρ]

/-- For an open subgroup `K`, let `V(K)` be the span of the vectors `k w - w` with `k ∈ K`. If, for
every open subgroup `K` and every `v`, the vector `ρ(g) v` lies in `V(K)` for all `g` outside the
product of a compact set and the centre, then the representation is compact modulo the centre. -/
theorem HasCompactMatrixCoefficientsModCenter.of_forall_apply_mem_coinvariantsKer
    [IsTopologicalGroup G]
    (h : ∀ (K : OpenSubgroup G) (v : V), ∃ C : Set G, IsCompact C ∧ ∀ g ∉
      C * (Subgroup.center G : Set G), ρ g v ∈ Coinvariants.ker (ρ.comp K.toSubgroup.subtype)) :
    HasCompactMatrixCoefficientsModCenter ρ where
  isCompact_closure_image_support_matrixCoefficient {l} hl v := by
    -- `l` is fixed by an open subgroup `K`, so it vanishes on `V(K)`.
    obtain ⟨K, hK⟩ :=
      (ρ.mem_smoothVectors_dual_iff_exists_openSubgroup_coinvariantsKer_le).1 hl
    obtain ⟨C, hC, h⟩ := h K v
    exact hC.closure_image_mk_of_subset_mul fun g ↦ not_imp_comm.1 fun hg ↦
      (matrixCoefficient_apply ..).trans (hK (h g hg))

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

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommMonoid V] [Module A V] {ρ : Representation A G V} [IsSmooth ρ]

/-- The coefficient of the smooth dual at the evaluation at `v` and a smooth linear form `f` is
supported in a set that is relatively compact modulo the centre exactly when the coefficient of `f`
and `v` is. -/
private theorem isCompact_closure_image_support_smoothDual_iff
    (f : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) '' support
      (ρ.smoothDual.matrixCoefficient
        (ρ.smoothDualEval v : Dual A ρ.dual.smoothVectors.toSubmodule) f))) ↔
      IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
        support (ρ.matrixCoefficient (f : Dual A V) v))) := by
  have he : support (ρ.smoothDual.matrixCoefficient
      (ρ.smoothDualEval v : Dual A ρ.dual.smoothVectors.toSubmodule) f) =
        (support (ρ.matrixCoefficient (f : Dual A V) v))⁻¹ := by
    ext g
    simp
  rw [he, ← QuotientGroup.coe_mk', Set.image_inv, ← inv_closure]
  exact ⟨fun h ↦ by simpa using h.inv, IsCompact.inv⟩

/-- A smooth representation is compact modulo the centre if its smooth dual is. -/
theorem HasCompactMatrixCoefficientsModCenter.of_smoothDual
    [HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual] :
    HasCompactMatrixCoefficientsModCenter ρ where
  isCompact_closure_image_support_matrixCoefficient {l} hl v :=
    (isCompact_closure_image_support_smoothDual_iff ⟨l, hl⟩ v).1 <|
      isCompact_closure_image_support_matrixCoefficient (ρ.smoothDualEval v).property _

end SmoothDual

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- For a representation over a field that is compact modulo the centre and a compact open subgroup
`K`, the classes of `ρ(g) v` in the coinvariants `V_K` are zero for `g` outside a set with
relatively compact image in `G ⧸ Z(G)`. The pro-order of `K` need not be invertible. -/
theorem HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_coinvariantsMk
    [HasCompactMatrixCoefficientsModCenter ρ] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      support fun g ↦ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v))) := by
  refine (K.isCompact_closure_image_mk_iff_finite hK).2 ?_
  -- Choose a point of the support in each double coset `K g Z(G)` that meets it. For every linear
  -- form `l` on `V_K`, the matrix coefficient of the `K`-invariant form that `l` induces on `V` is
  -- nonzero at only finitely many of these points.
  choose g hg hgx using fun x : ↥(DoubleCoset.mk K.toSubgroup (Subgroup.center G) '' support fun g ↦
      Coinvariants.mk (ρ.comp K.toSubgroup.subtype) (ρ g v)) ↦ x.property
  refine Dual.finite_of_forall_finite_setOf_apply_ne_zero (k := k) hg fun l ↦ ?_
  have hl : l ∘ₗ Coinvariants.mk (ρ.comp K.toSubgroup.subtype) ∈ ρ.dual.smoothVectors :=
    (ρ.mem_smoothVectors_dual_iff_exists_openSubgroup_coinvariantsKer_le).2
      ⟨K, (Coinvariants.ker_mk _).ge.trans (LinearMap.ker_le_ker_comp _ l)⟩
  have h := (K.isCompact_closure_image_mk_iff_finite hK).1
    (isCompact_closure_image_support_matrixCoefficient hl v)
  refine (h.preimage Subtype.val_injective.injOn).subset fun x hx ↦ ⟨g x, ?_, hgx x⟩
  rwa [mem_support, matrixCoefficient_apply, LinearMap.comp_apply]

/-- For a representation over a field that is compact modulo the centre and a compact open subgroup
`K` of invertible pro-order, the support of `g ↦ e_K (ρ(g) v)` has relatively compact image in
`G ⧸ Z(G)`. -/
theorem HasCompactMatrixCoefficientsModCenter.isCompact_closure_image_support_smoothAverage
    [HasCompactMatrixCoefficientsModCenter ρ] (K : OpenSubgroup G) [CompactSpace K]
    (hK : TauCeti.HasUnitProOrder k K) (v : V) :
    IsCompact (closure ((QuotientGroup.mk : G → G ⧸ Subgroup.center G) ''
      support fun g ↦ smoothAverage (ρ.comp (K : Subgroup G).subtype) hK (ρ g v))) := by
  convert isCompact_closure_image_support_coinvariantsMk (ρ := ρ) K
    (isCompact_iff_compactSpace.2 ‹_›) v using 4
  ext g
  rw [mem_support, mem_support, ne_eq, ne_eq, Coinvariants.mk_eq_zero, ← LinearMap.mem_ker,
    ker_smoothAverage]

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
theorem HasCompactMatrixCoefficientsModCenter.smoothDual [HasCompactMatrixCoefficientsModCenter ρ]
    [IsAdmissible ρ] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual where
  isCompact_closure_image_support_matrixCoefficient {b} hb f := by
    -- The smooth linear form `b` is the evaluation at a vector `v`.
    obtain ⟨v, hv⟩ := ρ.smoothDualEval_surjective hU₀ hA ⟨b, hb⟩
    obtain rfl : (ρ.smoothDualEval v : Dual k _) = b := congrArg Subtype.val hv
    exact (isCompact_closure_image_support_smoothDual_iff f v).2
      (isCompact_closure_image_support_matrixCoefficient f.property v)

/-- An admissible representation is compact modulo the centre if and only if its smooth dual is,
over a field in which some compact open subgroup of `G` has invertible pro-order. -/
theorem hasCompactMatrixCoefficientsModCenter_smoothDual_iff [IsAdmissible ρ]
    {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀) :
    HasCompactMatrixCoefficientsModCenter (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ↔
      HasCompactMatrixCoefficientsModCenter ρ :=
  ⟨fun _ ↦ .of_smoothDual, fun _ ↦ .smoothDual hU₀ hA⟩

end Field

end Representation
