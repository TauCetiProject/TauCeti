/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.RepresentationTheory.Continuous.TopRep.Subquotients
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExactCochains.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.Algebra.Module.Torsion.Snake
import TauCeti.RepresentationTheory.Continuous.TopRep.KernelCokernel
import TauCeti.RepresentationTheory.QuotSMulTop

/-!
# The short exact sequence of an open subrepresentation

Let `X` be a topological representation of a topological group `G` and `W ⊆ X` an invariant
submodule that is open in `X`. The quotient `X/W` is then discrete
(`TopRep.discreteTopology_quotient`, imported from `TopRep/Subquotients`), so every set-theoretic
section of `X → X/W` is continuous. Together with the inclusion `W → X` being an embedding, this
makes the short complex `0 → W → X → X/W → 0` (`TopRep.quotientShortComplex`) topologically short
exact as soon as `G` acts jointly continuously on `X`. When `G` is moreover a locally compact
topological group (for instance a profinite group), continuous cohomology therefore has a long
exact sequence for it (`CategoryTheory.ShortComplex.TopShortExact.delta`).

For example, let `V` be a continuous `ℚ_p`-representation, viewed as a `ℤ_p`-representation, and
`T ⊆ V` a `G`-stable open `ℤ_p`-submodule (such as a lattice). Then `V/T` is discrete and
`0 → T → V → V/T → 0` is topologically short exact.

Over a commutative ring `R`, the submodule `rX` for `r : R` is invariant. If `X` is compact and
Hausdorff and `X/rX` is finite, then `rX` is open. If moreover multiplication by `r` is injective on
`X` and `G` acts jointly continuously on `X`, then `0 → X → X → X/rX → 0`, with first map
multiplication by `r`, is topologically short exact.

## Main results

* `TopRep.topShortExact_quotientShortComplex`: for `W` open and a jointly continuous action on
  `X`, `0 → W → X → X/W → 0` is topologically short exact.
* `TopRep.topShortExact_smul_quotientπ`: `0 → X → X → X/rX → 0`, with first map multiplication by
  `r`, is topologically short exact for compact Hausdorff `X` with `X/rX` finite, multiplication by
  `r` injective on `X` and `G` acting jointly continuously on `X`.
-/

public section

open CategoryTheory Topology
open scoped Pointwise

namespace TopRep

universe u v

variable {R : Type u} [Ring R] [TopologicalSpace R] {G : Type v} [Group G]

/-- **Open subrepresentations give topologically short exact sequences.** If `W` is open in `X` and
`G` acts jointly continuously on `X`, then `0 → W → X → X/W → 0` is topologically short exact. -/
theorem topShortExact_quotientShortComplex [TopologicalSpace G] (X : TopRep.{v} R G)
    (W : Submodule R X.V) (hW : ∀ g x, x ∈ W → X.ρ g x ∈ W) (hWo : IsOpen (W : Set X))
    (hρ : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    (quotientShortComplex X W hW).TopShortExact := by
  have : DiscreteTopology (quotientShortComplex X W hW).X₃ :=
    discreteTopology_quotient X W hW hWo
  refine ⟨?_, ?_, ?_, hρ⟩
  -- `rw [quotientShortComplex_f]` would leave the terms `X₁`, `X₂` in the coercion's type and
  -- produce an ill-typed goal; restate the field with the terms unfolded instead.
  · change IsEmbedding (subrepresentationι X W hW).hom
    convert IsEmbedding.subtypeVal (p := (· ∈ W)) using 1
    ext x
    exact subrepresentationι_apply X W hW x
  · change Function.Exact (subrepresentationι X W hW).hom (quotientπ X W hW).hom
    rw [show ⇑(subrepresentationι X W hW).hom = W.subtype from
        funext (subrepresentationι_apply X W hW),
      show ⇑(quotientπ X W hW).hom = W.mkQ from funext (quotientπ_apply X W hW)]
    exact LinearMap.exact_subtype_mkQ W
  · exact ⟨Function.surjInv (quotientπ_surjective X W hW), continuous_of_discreteTopology,
      Function.surjInv_eq (quotientπ_surjective X W hW)⟩

section SMul

variable {R G : Type*} [CommRing R] [TopologicalSpace R] [Monoid G] (X : TopRep R G) (r : R)

/-- The submodule `rX` of a topological representation `X` is invariant. -/
theorem smul_top_stable (g : G) (x : X.V) (hx : x ∈ r • (⊤ : Submodule R X.V)) :
    X.ρ g x ∈ r • (⊤ : Submodule R X.V) :=
  X.ρ.toRepresentation.smul_top_le_comap_smul_top r g hx

/-- The sequence `X → X → X/rX`, with first map multiplication by `r`, is exact. -/
theorem exact_smul_quotientπ :
    Function.Exact (r • 𝟙 X : X ⟶ X).hom (quotientπ X (r • ⊤) (X.smul_top_stable r)).hom :=
  fun x ↦ by
    rw [quotientπ_apply]
    exact (TauCeti.exact_toLinearMap_mkQ r X.V x).trans
      (by simp only [Set.mem_range, smul_id_apply, DistribSMul.toLinearMap_apply])

/-- Multiplication by `r` on `X` followed by the projection to `X/rX` is zero. -/
theorem smul_comp_quotientπ :
    (r • 𝟙 X) ≫ quotientπ X (r • ⊤) (X.smul_top_stable r) = 0 := by
  ext x
  exact (X.exact_smul_quotientπ r).apply_apply_eq_zero x

end SMul

/-- **Reduction modulo `r` of a compact representation.** If `X` is compact and Hausdorff, `X/rX`
is finite, multiplication by `r` is injective on `X` and `G` acts jointly continuously, then
`0 → X → X → X/rX → 0`, with first map multiplication by `r`, is topologically short exact. -/
theorem topShortExact_smul_quotientπ {R : Type u} [CommRing R] [TopologicalSpace R]
    [TopologicalSpace G] (X : TopRep.{v} R G) {r : R} [CompactSpace X] [T2Space X]
    [Finite (QuotSMulTop r X)] (hr : Function.Injective fun x : X ↦ r • x)
    (hρ : Continuous fun p : G × X ↦ X.ρ p.1 p.2) :
    (ShortComplex.mk (r • 𝟙 X) (quotientπ X (r • ⊤) (X.smul_top_stable r))
      (X.smul_comp_quotientπ r)).TopShortExact := by
  have hcont : Continuous fun x : X ↦ r • x := continuous_const_smul r
  -- `rX` is closed, as a compact subset, and of finite index, so it is open
  have hclosed : IsClosed ((r • ⊤ : Submodule R X) : Set X) := by
    convert (isCompact_range hcont).isClosed using 1
    ext x
    exact (Submodule.mem_smul_pointwise_iff_exists x r ⊤).trans (by simp)
  have : Finite (X ⧸ (r • ⊤ : Submodule R X).toAddSubgroup) := ‹Finite (QuotSMulTop r X)›
  have := (r • ⊤ : Submodule R X).toAddSubgroup.finiteIndex_of_finite_quotient
  have : DiscreteTopology (quotient X (r • ⊤) (X.smul_top_stable r)) :=
    discreteTopology_quotient X _ _
      ((r • ⊤ : Submodule R X).toAddSubgroup.isOpen_of_isClosed_of_finiteIndex hclosed)
  refine .of_discreteTopology ?_ (X.exact_smul_quotientπ r)
    (quotientπ_surjective X _ (X.smul_top_stable r)) hρ
  convert (hcont.isClosedEmbedding hr).isEmbedding using 1
  exact funext (X.smul_id_apply r)

end TopRep
