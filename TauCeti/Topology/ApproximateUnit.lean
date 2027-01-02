/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ApproximateUnit
public import Mathlib.Topology.Algebra.Module.Basic
import TauCeti.Topology.Algebra.Module.Span

/-!
# Approximate units: images and products

An approximate unit is a proper filter along which the left and the right multiplications by
each element converge to it; `Filter.IsApproximateUnit.iff_neBot_and_tendsto_prod` packages the
two convergences as a single one in the product `α × α`.

The image of an approximate unit under a continuous surjective multiplicative map is again an
approximate unit, `Filter.IsApproximateUnit.map`. Surjectivity is what lets every element of the
target be written as an image, so that its products with the image filter converge. This is the
input for transferring approximate units, and quantities computed as their limits, from a
C⋆-algebra to its quotients.

In a Hausdorff space, a one-sided approximate unit forces the corresponding annihilator to
vanish: `TauCeti.faithfulSMul_of_tendsto_mul_left` (if `x * c = y * c` for every `c`, then
`x = y`) and `TauCeti.faithfulSMul_mulOpposite_of_tendsto_mul_right` (if `c * x = c * y` for
every `c`, then `x = y`). This nondegeneracy is what makes double centralizers of an algebra with
an approximate unit behave like multipliers.

Pushing a filter forward along `MulOpposite.op` exchanges right and left multiplication, so it
exchanges left and right approximate units: `TauCeti.tendsto_mul_right_map_op_iff` and
`TauCeti.tendsto_mul_left_map_op_iff`.

In a semitopological ring with an approximate unit, membership in a closed submodule is detected
by two-sided products with factors from sets of dense span:
`IsClosed.mem_of_forall_mem_mul_mul_mem_of_isApproximateUnit`.
-/

public section

open Filter Topology

namespace Filter.IsApproximateUnit

variable {α β F : Type*} [TopologicalSpace α] [Mul α] [TopologicalSpace β] [Mul β]
  [FunLike F α β] [MulHomClass F α β]

/-- A filter is an approximate unit iff it is proper and, for every `a`, the pair of products
`(e * a, a * e)` tends to `(a, a)` along it. -/
theorem iff_neBot_and_tendsto_prod {l : Filter α} :
    l.IsApproximateUnit ↔ l.NeBot ∧ ∀ a, Tendsto (fun e ↦ (e * a, a * e)) l (𝓝 (a, a)) := by
  simp only [nhds_prod_eq, tendsto_prod_iff']
  exact ⟨fun h ↦ ⟨h.neBot, fun a ↦ ⟨h.tendsto_mul_right a, h.tendsto_mul_left a⟩⟩,
    fun ⟨_, h⟩ ↦ ⟨fun a ↦ (h a).2, fun a ↦ (h a).1⟩⟩

/-- The image of an approximate unit under a continuous surjective multiplicative map is an
approximate unit. -/
theorem map {l : Filter α} (hl : l.IsApproximateUnit) (f : F) (hf : Continuous f)
    (hf' : Function.Surjective f) : (l.map f).IsApproximateUnit where
  tendsto_mul_left m := by
    obtain ⟨a, rfl⟩ := hf' m
    simpa [tendsto_map'_iff, Function.comp_def, ← map_mul] using
      (hf.tendsto a).comp (hl.tendsto_mul_left a)
  tendsto_mul_right m := by
    obtain ⟨a, rfl⟩ := hf' m
    simpa [tendsto_map'_iff, Function.comp_def, ← map_mul] using
      (hf.tendsto a).comp (hl.tendsto_mul_right a)
  neBot := hl.neBot.map f

end Filter.IsApproximateUnit

namespace TauCeti

section Mul

variable {α : Type*} [TopologicalSpace α] [Mul α] {l : Filter α}

section Faithful

variable [T2Space α] [l.NeBot]

/-- If `a * e → a` along a proper filter for every `a`, in a Hausdorff space, an element is
determined by its products on the right: the action of `α` on itself by left multiplication is
faithful. This applies to every approximate unit, via
`Filter.IsApproximateUnit.tendsto_mul_left`. -/
theorem faithfulSMul_of_tendsto_mul_left (hl : ∀ a, Tendsto (a * ·) l (𝓝 a)) :
    FaithfulSMul α α where
  eq_of_smul_eq_smul {x y} h := by
    have hxy : (x * ·) = (y * ·) := funext fun c => by simpa only [smul_eq_mul] using h c
    exact tendsto_nhds_unique (hl x) (hxy ▸ hl y)

/-- If `e * a → a` along a proper filter for every `a`, in a Hausdorff space, an element is
determined by its products on the left: the action of `αᵐᵒᵖ` on `α` by right multiplication is
faithful. This applies to every approximate unit, via
`Filter.IsApproximateUnit.tendsto_mul_right`. -/
theorem faithfulSMul_mulOpposite_of_tendsto_mul_right (hl : ∀ a, Tendsto (· * a) l (𝓝 a)) :
    FaithfulSMul αᵐᵒᵖ α where
  eq_of_smul_eq_smul {x y} h := by
    have hxy : (· * x.unop) = (· * y.unop) := funext fun c => by
      simpa only [MulOpposite.smul_eq_mul_unop] using h c
    exact MulOpposite.unop_injective <| tendsto_nhds_unique (hl x.unop) (hxy ▸ hl y.unop)

end Faithful

/-- Right multiplication by `a` tends to `b` along `l.map MulOpposite.op` if and only if
left multiplication by `a.unop` tends to `b.unop` along `l`. In particular, a right
approximate identity on `α` pushes forward along `MulOpposite.op` to a left approximate
identity on `αᵐᵒᵖ`. -/
theorem tendsto_mul_right_map_op_iff {a b : αᵐᵒᵖ} :
    Tendsto (· * a) (l.map MulOpposite.op) (𝓝 b) ↔ Tendsto (a.unop * ·) l (𝓝 b.unop) := by
  rw [tendsto_map'_iff, MulOpposite.opHomeomorph.symm.isInducing.tendsto_nhds_iff]
  simp [Function.comp_def]

/-- Left multiplication by `a` tends to `b` along `l.map MulOpposite.op` if and only if
right multiplication by `a.unop` tends to `b.unop` along `l`. In particular, a left
approximate identity on `α` pushes forward along `MulOpposite.op` to a right approximate
identity on `αᵐᵒᵖ`. -/
theorem tendsto_mul_left_map_op_iff {a b : αᵐᵒᵖ} :
    Tendsto (a * ·) (l.map MulOpposite.op) (𝓝 b) ↔ Tendsto (· * a.unop) l (𝓝 b.unop) := by
  rw [tendsto_map'_iff, MulOpposite.opHomeomorph.symm.isInducing.tendsto_nhds_iff]
  simp [Function.comp_def]

end Mul

end TauCeti

namespace IsClosed

/-- If a ring admits an approximate unit, testing two-sided products on sets of dense
linear span suffices to detect membership in a closed submodule. -/
theorem mem_of_forall_mem_mul_mul_mem_of_isApproximateUnit {R A : Type*} [Semiring R]
    [NonUnitalSemiring A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    [TopologicalSpace A] [SeparatelyContinuousMul A] {K : Submodule R A}
    (hK : IsClosed (K : Set A)) {l : Filter A} (hl : l.IsApproximateUnit) {s t : Set A}
    (hs : Dense (Submodule.span R s : Set A)) (ht : Dense (Submodule.span R t : Set A)) {a : A}
    (h : ∀ c ∈ s, ∀ d ∈ t, c * a * d ∈ K) : a ∈ K := by
  have := hl.neBot
  have hall (c d : A) : c * a * d ∈ K := by
    have hL : Continuous (LinearMap.mulLeft R (c * a)) :=
      (continuous_const_mul (c * a)).congr fun y ↦ (LinearMap.mulLeft_apply (R := R) _ _).symm
    rw [← LinearMap.mulLeft_apply (R := R)]
    refine hL.apply_mem_of_dense_span ht hK (fun y hy ↦ ?_) d
    have hR : Continuous (LinearMap.mulRight R (a * y)) :=
      (continuous_mul_const (a * y)).congr fun x ↦ (LinearMap.mulRight_apply (R := R) _ _).symm
    rw [LinearMap.mulLeft_apply, mul_assoc, ← LinearMap.mulRight_apply (R := R)]
    refine hR.apply_mem_of_dense_span hs hK (fun x hx ↦ ?_) c
    rw [LinearMap.mulRight_apply, ← mul_assoc]
    exact h x hx y hy
  exact hK.mem_of_tendsto (hl.tendsto_mul_right a) (Filter.Eventually.of_forall fun c ↦
    hK.mem_of_tendsto (hl.tendsto_mul_left (c * a)) (Filter.Eventually.of_forall (hall c)))

end IsClosed
