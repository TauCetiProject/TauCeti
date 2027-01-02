/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ValuativeRel.Completion
public import Mathlib.Topology.Algebra.ValuativeRel.ValuativeTopology
public import TauCeti.RingTheory.Valuation.ValuativeRel.Extension
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent

/-!
# Continuity and compatibility of valued field homomorphisms

The algebra map of a compatible valued field extension is continuous — and in fact a topological
and uniform embedding, hence a closed embedding when the base field is complete — if nonzero
values of the base field are coinitial among the nonzero values of the extension. Algebraic
extensions satisfy this condition, with no restriction on the rank of the valuations or
completeness of the fields. Compatibility alone does not imply continuity for transcendental
extensions.

Let `K` and `L` be division rings whose topologies are induced by their valuative relations, with
archimedean value groups (that is, of rank at most one), and with the valuation of `K`
nontrivial. This file proves that every continuous ring homomorphism `f : K →+* L` preserves and
reflects the valuative relation: `f x ≤ᵥ f y ↔ x ≤ᵥ y`. Nonarchimedean local fields satisfy these
hypotheses. So a field isomorphism of nonarchimedean local fields that is a homeomorphism is
compatible with their valuations, and an algebra between such fields whose structure map is
continuous is a `ValuativeExtension`; this is what allows constructions made from the valuation of
a local field to be compared along an isomorphism that is only known to be topological.

The bridge between topology and valuation is topological nilpotence. In a valuative topology the
open unit ball `{x | v x < 1}` is a neighbourhood of `0`, so a topologically nilpotent element has
valuation `< 1` (`IsTopologicallyNilpotent.valuation_lt_one`); conversely, when the value group is
archimedean, the powers of an element of valuation `< 1` enter every ball around `0`
(`isTopologicallyNilpotent_iff_valuation_lt_one`, in
`TauCeti.RingTheory.Valuation.Continuous.TopologicallyNilpotent`). Since a continuous homomorphism
preserves topological nilpotence, `v_K x < 1` implies `v_L (f x) < 1`. For the reverse
implication, let `v_K x ≥ 1` and pick `π` with `0 < v_K π < 1`. Then `v_K (π / xⁿ) < 1` for
every `n`, so `v_L (f π) < v_L (f x) ^ n` for every `n`, which, the value group of `L` being
archimedean, forces `v_L (f x) ≥ 1`. Two valuations on a division ring with the same open unit
ball are equivalent (`Valuation.isEquiv_iff_val_lt_one`). This is the argument of Neukirch,
Chapter II, Proposition (3.3), for absolute values.

## Main results

* `IsValuativeTopology.isInducing_of_vle_iff_of_coinitial`: a ring homomorphism that preserves and
  reflects the valuative relations is inducing for the valuative topologies if the nonzero values
  of its source are coinitial among those of its target.
* `IsValuativeTopology.isInducing_of_vle_iff`: in particular, a surjective ring homomorphism that
  preserves and reflects the valuative relations is inducing.
* `IsValuativeTopology.completeSpace_congr_of_vle_iff`: the source of such a surjective
  homomorphism is complete if and only if the target is.
* `TauCeti.continuous_algebraMap_of_coinitial`, `TauCeti.isEmbedding_algebraMap_of_coinitial`,
  `TauCeti.isUniformEmbedding_algebraMap_of_coinitial`, and
  `TauCeti.isClosedEmbedding_algebraMap_of_coinitial`: coinitiality of nonzero base-field values
  implies that the algebra map of a compatible extension is continuous, a topological and uniform
  embedding, and a closed embedding when the base field is complete.
* `TauCeti.continuous_algebraMap_of_valuativeExtension`,
  `TauCeti.isEmbedding_algebraMap_of_valuativeExtension`, and
  `TauCeti.isClosedEmbedding_algebraMap_of_valuativeExtension`: the specializations to algebraic
  compatible extensions.
* `TauCeti.continuous_algebraMap_integerRing`: continuity of the restriction to the rings of
  integers.
* `RingHom.isEquiv_comap_valuation_of_continuous`: the pullback of the valuation of `L` along a
  continuous `f : K →+* L` is equivalent to the valuation of `K`.
* `RingHom.map_vle_map_iff_of_continuous`: a continuous `f : K →+* L` satisfies
  `f x ≤ᵥ f y ↔ x ≤ᵥ y`.
* `ValuativeExtension.of_continuous_algebraMap`: an algebra whose structure map is continuous is a
  valuative extension.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition (3.3).
-/

public section

open Filter Topology ValuativeRel

namespace TauCeti

section Ring

variable {R S F : Type*} [Ring R] [ValuativeRel R] [Ring S] [ValuativeRel S] [FunLike F R S]
  [RingHomClass F R S] {f : F}

/-- A ring homomorphism that preserves and reflects the valuative relations is inducing for the
valuative topologies if the nonzero values of its source are coinitial among those of its target.
It need not be injective: the quotient by the support of the valuative relation is an example. -/
theorem _root_.IsValuativeTopology.isInducing_of_vle_iff_of_coinitial [TopologicalSpace R]
    [IsValuativeTopology R] [TopologicalSpace S] [IsValuativeTopology S]
    (hv : ∀ x y, f x ≤ᵥ f y ↔ x ≤ᵥ y)
    (h : ∀ γ : (ValueGroupWithZero S)ˣ, ∃ a b : R, 0 <ᵥ a ∧ 0 <ᵥ b ∧
      valuation S (f a) / valuation S (f b) ≤ γ) : IsInducing f := by
  have hvlt (x y : R) : f x <ᵥ f y ↔ x <ᵥ y := by simp [← not_vle, hv]
  have hpos (x : R) : 0 <ᵥ f x ↔ 0 <ᵥ x := by simpa using hvlt 0 x
  -- `f` identifies the ball of radius `v a / v b` with the pullback of that of `v (f a) / v (f b)`.
  have hball {a b : R} (hb : 0 <ᵥ b) (x : R) :
      valuation S (f x) < valuation S (f a) / valuation S (f b) ↔
        valuation R x < valuation R a / valuation R b := by
    rw [Valuation.lt_div_iff_mul_vlt _ ((hpos b).2 hb), Valuation.lt_div_iff_mul_vlt _ hb,
      ← map_mul, hvlt]
  have hne {a b : R} (ha : 0 <ᵥ a) (hb : 0 <ᵥ b) : valuation R a / valuation R b ≠ 0 :=
    div_ne_zero (valuation_posSubmonoid_ne_zero ⟨a, ha⟩) (valuation_posSubmonoid_ne_zero ⟨b, hb⟩)
  have hne' {a b : R} (ha : 0 <ᵥ a) (hb : 0 <ᵥ b) :
      valuation S (f a) / valuation S (f b) ≠ 0 :=
    div_ne_zero (valuation_posSubmonoid_ne_zero ⟨f a, (hpos a).2 ha⟩)
      (valuation_posSubmonoid_ne_zero ⟨f b, (hpos b).2 hb⟩)
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine (IsValuativeTopology.hasBasis_nhds_zero R).ext
    ((IsValuativeTopology.hasBasis_nhds_zero S).comap f) (fun γ _ ↦ ?_) fun γ _ ↦ ?_
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ :=
      exists_valuation_posSubmonoid_div_valuation_posSubmonoid_eq γ
    exact ⟨.mk0 _ (hne' ha hb), trivial, fun x hx ↦ ((hball hb x).1 hx).trans_eq hab⟩
  · obtain ⟨a, b, ha, hb, hab⟩ := h γ
    exact ⟨.mk0 _ (hne ha hb), trivial, fun x hx ↦ ((hball hb x).2 hx).trans_le hab⟩

/-- A surjective ring homomorphism that preserves and reflects the valuative relations is inducing
for the valuative topologies. -/
theorem _root_.IsValuativeTopology.isInducing_of_vle_iff [TopologicalSpace R]
    [IsValuativeTopology R] [TopologicalSpace S] [IsValuativeTopology S]
    (hsurj : Function.Surjective f) (hv : ∀ x y, f x ≤ᵥ f y ↔ x ≤ᵥ y) : IsInducing f := by
  have hpos (x : R) : 0 <ᵥ f x ↔ 0 <ᵥ x := by simpa [← not_vle] using (hv x 0).not
  refine IsValuativeTopology.isInducing_of_vle_iff_of_coinitial hv fun γ ↦ ?_
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := exists_valuation_posSubmonoid_div_valuation_posSubmonoid_eq γ
  obtain ⟨a, rfl⟩ := hsurj a
  obtain ⟨b, rfl⟩ := hsurj b
  exact ⟨a, b, (hpos a).1 ha, (hpos b).1 hb, hab.le⟩

/-- If a surjective ring homomorphism preserves and reflects the valuative relations, then its
source is complete for the uniform structure of its valuation if and only if its target is. -/
theorem _root_.IsValuativeTopology.completeSpace_congr_of_vle_iff [UniformSpace R]
    [IsUniformAddGroup R] [IsValuativeTopology R] [UniformSpace S] [IsUniformAddGroup S]
    [IsValuativeTopology S] (hsurj : Function.Surjective f)
    (hv : ∀ x y, f x ≤ᵥ f y ↔ x ≤ᵥ y) : CompleteSpace R ↔ CompleteSpace S :=
  (AddMonoidHom.isUniformInducing_of_isInducing
    (IsValuativeTopology.isInducing_of_vle_iff hsurj hv)).completeSpace_congr hsurj

end Ring

section TopologicalSpace

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsValuativeTopology K] [DivisionRing L] [ValuativeRel L] [TopologicalSpace L]
  [IsValuativeTopology L] [Algebra K L] [ValuativeExtension K L]

/-- The algebra map of a compatible extension is inducing if the nonzero base-field values are
coinitial among the nonzero target values. -/
theorem isInducing_algebraMap_of_coinitial
    (h : ∀ y : L, y ≠ 0 → ∃ x : K, x ≠ 0 ∧ algebraMap K L x ≤ᵥ y) :
    IsInducing (algebraMap K L) := by
  refine IsValuativeTopology.isInducing_of_vle_iff_of_coinitial
    (fun _ _ ↦ ValuativeExtension.vle_iff_vle) fun γ ↦ ?_
  obtain ⟨y, hy⟩ := valuation_surjective γ.val
  obtain ⟨x, hx0, hxy⟩ := h y fun h0 ↦ γ.ne_zero (by simpa [h0] using hy.symm)
  refine ⟨x, 1, by simpa [(valuation K).vlt_iff_lt, pos_iff_ne_zero] using hx0, zero_vlt_one, ?_⟩
  simpa [← hy] using (valuation L).vle_iff_le.mp hxy

/-- The algebra map of a compatible extension is continuous if the nonzero base-field values
are coinitial among the nonzero target values. -/
theorem continuous_algebraMap_of_coinitial
    (h : ∀ y : L, y ≠ 0 → ∃ x : K, x ≠ 0 ∧ algebraMap K L x ≤ᵥ y) :
    Continuous (algebraMap K L) :=
  (isInducing_algebraMap_of_coinitial K L h).continuous

/-- The algebra map of a compatible extension is a topological embedding if the nonzero base-field
values are coinitial among the nonzero target values. -/
theorem isEmbedding_algebraMap_of_coinitial
    (h : ∀ y : L, y ≠ 0 → ∃ x : K, x ≠ 0 ∧ algebraMap K L x ≤ᵥ y) :
    IsEmbedding (algebraMap K L) :=
  ⟨isInducing_algebraMap_of_coinitial K L h, (algebraMap K L).injective⟩

end TopologicalSpace

section UniformSpace

variable (K L : Type*) [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K]
  [IsValuativeTopology K] [DivisionRing L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsValuativeTopology L] [Algebra K L] [ValuativeExtension K L]

/-- The algebra map of a compatible extension of uniform valued fields is a uniform embedding if
the nonzero base-field values are coinitial among the nonzero target values. -/
theorem isUniformEmbedding_algebraMap_of_coinitial
    (h : ∀ y : L, y ≠ 0 → ∃ x : K, x ≠ 0 ∧ algebraMap K L x ≤ᵥ y) :
    IsUniformEmbedding (algebraMap K L) :=
  AddMonoidHom.isUniformEmbedding_of_isEmbedding (f := (algebraMap K L).toAddMonoidHom)
    (isEmbedding_algebraMap_of_coinitial K L h)

/-- When the base field `K` is complete, the algebra map of a compatible extension with coinitial
nonzero base-field values is a closed embedding. -/
theorem isClosedEmbedding_algebraMap_of_coinitial [CompleteSpace K]
    (h : ∀ y : L, y ≠ 0 → ∃ x : K, x ≠ 0 ∧ algebraMap K L x ≤ᵥ y) :
    IsClosedEmbedding (algebraMap K L) :=
  (isUniformEmbedding_algebraMap_of_coinitial K L h).isClosedEmbedding

end UniformSpace

end TauCeti

/-- The algebra map of an algebraic compatible extension is continuous for the valuative
topologies. -/
theorem TauCeti.continuous_algebraMap_of_valuativeExtension (K L : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsValuativeTopology L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L] :
    Continuous (algebraMap K L) :=
  continuous_algebraMap_of_coinitial K L fun y hy ↦
    (Algebra.IsAlgebraic.isAlgebraic y).exists_ne_zero_vle hy

/-- The algebra map of an algebraic compatible extension is a topological embedding for the
valuative topologies. -/
theorem TauCeti.isEmbedding_algebraMap_of_valuativeExtension (K L : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsValuativeTopology L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L] :
    IsEmbedding (algebraMap K L) :=
  isEmbedding_algebraMap_of_coinitial K L fun y hy ↦
    (Algebra.IsAlgebraic.isAlgebraic y).exists_ne_zero_vle hy

/-- The algebra map of an algebraic compatible extension of a complete valued field is a closed
embedding. -/
theorem TauCeti.isClosedEmbedding_algebraMap_of_valuativeExtension (K L : Type*)
    [Field K] [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]
    [CompleteSpace K] [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
    [IsValuativeTopology L] [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L] :
    IsClosedEmbedding (algebraMap K L) :=
  isClosedEmbedding_algebraMap_of_coinitial K L fun y hy ↦
    (Algebra.IsAlgebraic.isAlgebraic y).exists_ne_zero_vle hy

/-- The structure map of the rings of integers of an algebraic compatible extension is continuous
for the subspace topologies. -/
theorem TauCeti.continuous_algebraMap_integerRing (K L : Type*)
    [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsValuativeTopology L]
    [Algebra K L] [ValuativeExtension K L] [Algebra.IsAlgebraic K L] :
    Continuous
      (algebraMap (Valuation.integer (valuation K)) (Valuation.integer (valuation L))) := by
  refine continuous_induced_rng.2 ?_
  have : ((↑) : Valuation.integer (valuation L) → L) ∘ algebraMap _ _ =
      algebraMap K L ∘ ((↑) : Valuation.integer (valuation K) → K) :=
    funext Valuation.HasExtension.val_algebraMap
  rw [this]
  exact (continuous_algebraMap_of_valuativeExtension K L).comp continuous_subtypeVal

section RingHom

variable {K L : Type*} [DivisionRing K] [ValuativeRel K] [TopologicalSpace K]
  [IsValuativeTopology K] [IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]
  [DivisionRing L] [ValuativeRel L] [TopologicalSpace L] [IsValuativeTopology L]
  [MulArchimedean (ValueGroupWithZero L)]

namespace RingHom

/-- **A continuous ring homomorphism preserves the valuation up to equivalence**: the pullback of
the valuation of `L` along a continuous `f : K →+* L` is equivalent to the valuation of `K`. -/
theorem isEquiv_comap_valuation_of_continuous (f : K →+* L) (hf : Continuous f) :
    ((valuation L).comap f).IsEquiv (valuation K) := by
  refine Valuation.isEquiv_iff_val_lt_one.mpr fun {x} ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  swap
  · -- Continuity carries topological nilpotence from `x` to `f x`.
    exact ((TauCeti.isTopologicallyNilpotent_of_valuation_lt_one hx).map hf).valuation_lt_one
  -- Otherwise `1 ≤ v_K x`. With `0 < v_K a < 1`, `v_K (a / xⁿ) < 1`, hence
  -- `v_L (f a) < v_L (f x) ^ n` for every `n`, contradicting `v_L (f x) < 1` as the value group
  -- of `L` is archimedean.
  rw [Valuation.comap_apply] at hx
  by_contra hx1
  rw [not_lt] at hx1
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx1
  obtain ⟨γ, hγ0, hπ⟩ := IsNontrivial.exists_lt_one (R := K)
  obtain ⟨a, rfl⟩ := valuation_surjective γ
  have ha : a ≠ 0 := by rintro rfl; simp at hγ0
  have hfa : valuation L (f a) ≠ 0 := by simpa using f.injective.ne ha
  obtain ⟨n, hn⟩ := exists_pow_lt₀ hx (Units.mk0 _ hfa)
  have hlt : valuation K (a / x ^ n) < 1 := by
    rw [map_div₀, map_pow, div_lt_one₀ (pow_pos (pos_iff_ne_zero.mpr (by simpa using hx0)) n)]
    exact hπ.trans_le (one_le_pow₀ hx1)
  have hlt' := ((TauCeti.isTopologicallyNilpotent_of_valuation_lt_one hlt).map hf).valuation_lt_one
  rw [map_div₀, map_pow, map_div₀, map_pow,
    div_lt_one₀ (pow_pos (pos_iff_ne_zero.mpr (by simpa using f.injective.ne hx0)) n)] at hlt'
  exact hn.not_gt hlt'

/-- **A continuous ring homomorphism preserves and reflects the valuative relation.** -/
@[simp]
theorem map_vle_map_iff_of_continuous (f : K →+* L) (hf : Continuous f) (x y : K) :
    f x ≤ᵥ f y ↔ x ≤ᵥ y := by
  rw [(valuation L).vle_iff_le, (valuation K).vle_iff_le]
  exact f.isEquiv_comap_valuation_of_continuous hf x y

end RingHom

end RingHom

section Algebra

variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsValuativeTopology K]
  [IsNontrivial K] [MulArchimedean (ValueGroupWithZero K)]
  [DivisionRing L] [ValuativeRel L] [TopologicalSpace L] [IsValuativeTopology L]
  [MulArchimedean (ValueGroupWithZero L)]

/-- **An algebra whose structure map is continuous is a valuative extension**: the valuative
relation of `L` restricts to that of `K`. -/
theorem ValuativeExtension.of_continuous_algebraMap [Algebra K L]
    (hf : Continuous (algebraMap K L)) : ValuativeExtension K L :=
  ⟨fun {a b} ↦ (algebraMap K L).map_vle_map_iff_of_continuous hf a b⟩

end Algebra
