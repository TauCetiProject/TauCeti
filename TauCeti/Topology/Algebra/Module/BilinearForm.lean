/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.LocallyConvex.Bounded
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import TauCeti.Analysis.Matrix.PosDef
-- Private: `ContinuousLinearMap.dual_finrank_eq` is used only inside proofs.
import TauCeti.Topology.Algebra.Module.FiniteDimension
-- Private: `TauCeti.ModuleTopology.t2Space` is used only inside a proof.
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Semicontinuity.Basic

/-!
# Nondegeneracy of the bilinear form of a continuous linear map into the dual

A continuous linear map `L : E →L[𝕜] E →L[𝕜] 𝕜` carries a bilinear form
`ContinuousLinearMap.toBilinForm L`, and that form is left-separating exactly when `L` is
injective: both say that no nonzero vector is annihilated by `L`. Reading nondegeneracy of the
form off injectivity of the map is the step that connects the two ways a Hessian is presented —
as a map into the dual space and as a bilinear form — and it has nothing to do with the analysis
that produces the Hessian, so it is recorded here, next to `ContinuousLinearMap.toBilinForm`
itself, rather than with any of its users.

The file also records that the continuous bilinear forms which are symmetric, positive definite
and have a von Neumann bounded unit set form a convex set. These are the fibrewise conditions of a
Riemannian metric, and convexity is what lets local metrics be glued by partitions of unity; the
statement itself involves no manifolds, so it is recorded here with the other facts about
continuous bilinear forms. In finite dimensions, strict diagonal positivity is open, by
transporting `TauCeti.isOpen_setOfPred_re_dotProduct_pos` from matrices through a basis, and
strict diagonal positivity along a compact family is uniform: one constant bounds the whole family
below by a multiple of the squared norm. This gives the uniform coercivity constants of tamed
almost complex structures over compact windows that energy estimates for pseudoholomorphic maps
use.

## Main results

* `Module.Basis.tendsto_bilinForm_apply`: convergence on pairs of basis vectors
  gives convergence on any pair of vectors.
* `LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap`: making a finite-dimensional
  bilinear form continuous and then forgetting continuity returns the original form.
* `ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective`: the bilinear form of a
  continuous linear map into the dual is left-separating if and only if the map is injective.
* `ContinuousLinearMap.isSymm_toBilinForm_iff`: the bilinear form of a continuous linear map into
  the dual is symmetric if and only if the map takes symmetric values.
* `ContinuousLinearMap.apply_inverse_self_eq`: a functional `s` takes at `w = B⁻¹ s` the value
  `B w w`, for any continuous linear map `B` into the dual.
* `ContinuousLinearMap.ker_toBilinForm`: the kernel of the bilinear form of a continuous linear
  map into the dual is the kernel of the map.
* `ContinuousLinearMap.apply_eq_zero_of_ker_eq_span_singleton`: a vector spanning the kernel of a
  continuous linear map is killed by it; and
  `ContinuousLinearMap.eq_zero_of_forall_apply_eq_zero_of_ker_eq_span_singleton`: a symmetric form
  with kernel `𝕜 ∙ v` is nondegenerate on the kernel of a functional `ℓ` with `ℓ v = 1`.
* `ContinuousLinearMap.exists_apply_self_eq_sum_mul_sq`: a weighted sum of squares of finitely
  many continuous linear functionals is the diagonal `x ↦ Q x x` of a continuous bilinear form.
* `ContinuousLinearMap.isInvertible_of_injective`: in finite dimensions, over any normed field, an
  injective map into the dual is already invertible, the inverse being built from a dual basis.
* `ContinuousLinearMap.isInvertible_of_surjective`: on a finite-dimensional Hausdorff space over a
  complete nontrivially normed field the same holds for a surjective map, the dual having the same
  dimension as the space (`ContinuousLinearMap.dual_finrank_eq`).
* `ContinuousLinearMap.isInvertible_of_separatingLeft`: in finite dimensions, a map into the dual
  with left-separating bilinear form is invertible.
* `TauCeti.isOpen_setOf_nondegenerate`: nondegeneracy is open for a family of bilinear forms
  on a finite free module over a `T₁` topological domain with continuous scalar evaluations.
* `ContinuousLinearMap.isOpen_setOf_nondegenerate_toBilinForm`: in finite dimensions,
  the continuous bilinear forms with nondegenerate bilinear form are an open set.
* `ContinuousAt.eventually_toBilinForm_nondegenerate`: in finite dimensions, nondegeneracy of a
  continuous family of bilinear forms at a point holds on a neighbourhood of the point.
* `ContinuousLinearMap.isInvertible_of_pos`: in finite dimensions, a map into the dual that is
  positive on nonzero diagonal vectors is invertible.
* `ContinuousLinearMap.apply_self_nonneg_of_pos`: such a map is nonnegative on the whole
  diagonal.
* `ContinuousLinearMap.surjective_of_pullback_pos`: a continuous linear map between real
  spaces of equal finite dimension is surjective if the pulled-back form has strictly positive
  diagonal values on all nonzero vectors.
* `ContinuousLinearMap.exists_pos_forall_le_neg_mul_sq`: a continuous bilinear form negative on
  the nonzero vectors of a finite-dimensional subspace is bounded there by a negative multiple of
  the squared norm.
* `TauCeti.isInvertible_toContinuousBilinearMap_iff_separatingLeft`:
  contraction with a bilinear form is invertible exactly when it is left-separating in
  finite dimensions, identifying covectors with vectors for local contraction equations.
* `LinearMap.SeparatingLeft.isClosedEmbedding`: in finite dimensions, a left-separating form is a
  closed embedding into the algebraic dual with its module topology.
* `ContinuousLinearMap.isInvertible_iff_separatingLeft` and
  `ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm`: in finite dimensions, a map
  into the dual is invertible exactly when its bilinear form is left-separating, respectively
  nondegenerate.
* `ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos`: in finite dimensions, positivity on
  nonzero diagonal vectors already implies the bounded-unit-set condition.
* `TauCeti.isOpen_setOf_forall_bilinear_apply_self_pos`: strict diagonal positivity is open
  among all continuous bilinear forms in finite dimensions, without imposing symmetry.
* `TauCeti.isOpen_setOf_forall_bilinear_apply_endomorphism_pos`: the pairs `(B, A)` of a
  continuous bilinear form and an endomorphism with `B(u, A u) > 0` for `u ≠ 0` form an open set;
  `TauCeti.isOpen_setOf_forall_endomorphism_pos` is its case of a fixed form, the openness of
  taming in the endomorphism.
* `IsCompact.exists_forall_le_mul_norm_sq`: a family of continuous bilinear forms continuous on a
  compact set is bounded by a uniform multiple of `‖v‖²`.
* `ContinuousLinearMap.apply_self_eq_norm_sq_mul_apply_inv_norm_smul`: the diagonal of a
  continuous bilinear form at `v` is `‖v‖²` times its value at the unit vector `‖v‖⁻¹ • v`.
* `TauCeti.mul_norm_sq_le_of_forall_mem_sphere`: a lower bound `c` for the diagonal of a
  continuous bilinear form on the unit sphere gives `c ‖v‖² ≤ b v v` for every `v`;
  `LinearMap.BilinForm.mul_norm_sq_le_of_forall_mem_sphere` is the same for a bilinear form on a
  finite-dimensional space.
* `IsCompact.exists_pos_forall_mul_norm_sq_le`: in finite dimensions, a family of continuous
  bilinear forms, continuous on a compact set and positive on nonzero diagonal vectors, is bounded
  below on the diagonal by one positive multiple of the squared norm.
* `IsCompact.eventually_forall_mul_norm_sq_le`: coercivity of such a family at a point persists,
  with any smaller constant, on a neighbourhood of the point, uniformly over a compact family.
* `IsCompact.exists_pos_cthickening_subset_forall_mul_norm_sq_le`: over a proper metric space, a
  family continuous on an open set and positive on nonzero diagonal vectors at the points of a
  compact subset is bounded below by one positive multiple of the squared norm on a closed
  thickening of that subset.
* `TauCeti.exists_eventually_forall_pos_and_le_mul`: the same persistence for two families of
  functions on `ι → ℝ` that are homogeneous of degree two and jointly continuous in the parameter:
  if the first is positive away from `0` at `x₀`, then near `x₀` it stays positive and bounds the
  second, nonnegative one, up to one constant factor.
* `IsCompact.exists_pos_forall_mul_norm_sq_le_compRight`: the same for the forms `b(·, B ·)` with
  `B` in a compact set of endomorphisms, which gives uniform tameness constants.
* `IsCompact.eventually_exists_pos_forall_mul_norm_sq_le_mul_add`: the case of Finsler's
  lemma where the first form is positive semidefinite, over a compact family. If the diagonal of
  `a x` is nonnegative and that of `b x` is positive at the nonzero zeros of the diagonal of
  `a x`, then `t a x + b x` is uniformly coercive for every large `t`.
* `TauCeti.convex_setOfPred_symm_pos`: the symmetric, positive definite continuous bilinear forms
  on a real topological vector space form a convex set.
* `TauCeti.convex_setOfPred_symm_pos_isVonNBounded`: the continuous bilinear forms on a real
  topological vector space that are symmetric, positive definite and have a von Neumann bounded
  unit set form a convex set; these are the fibrewise conditions of a Riemannian metric.
* `ContinuousLinearEquiv.mem_setOfPred_symm_pos_isVonNBounded_of_inner`: a form reading as an inner
  product through a continuous linear equivalence satisfies these conditions; this supplies the
  local metrics that are glued.
* `ContinuousLinearEquiv.mem_setOfPred_symm_pos_isVonNBounded_of_apply`: pulling a form back
  along a continuous linear equivalence keeps these conditions.
* `LinearMap.continuous_apply_self`: the diagonal `v ↦ B v v` of a bilinear map on a
  finite-dimensional Hausdorff topological vector space over a complete field is continuous.
* `ContinuousLinearMap.map_nsmul_nsmul`: scaling both arguments of a continuous bilinear map by
  natural numbers `m` and `n` multiplies its value by `m * n`.
-/

public section

open scoped Matrix

namespace TauCeti

open Filter in
open scoped Topology in
/-- If bilinear forms converge on every pair of vectors in a basis, they converge
on every pair of vectors. -/
theorem _root_.Module.Basis.tendsto_bilinForm_apply
    {R V A ι : Type*} [CommSemiring R] [TopologicalSpace R] [ContinuousAdd R]
    [SeparatelyContinuousMul R]
    [AddCommMonoid V] [Module R V] (b : Module.Basis ι R V)
    {l : Filter A} {F : A → LinearMap.BilinForm R V} {F₀ : LinearMap.BilinForm R V}
    (h : ∀ i j, Tendsto (fun t ↦ F t (b i) (b j)) l (𝓝 (F₀ (b i) (b j)))) (u v : V) :
    Tendsto (fun t ↦ F t u v) l (𝓝 (F₀ u v)) := by
  simp_rw [← LinearMap.BilinForm.sum_repr_mul_repr_mul (B := _) b u v, Finsupp.sum, smul_eq_mul]
  exact tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
    ((h i j).const_mul _).const_mul _

/-- Making a bilinear form on a finite-dimensional topological vector space continuous and
then forgetting continuity returns the original form. -/
@[simp]
theorem _root_.LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap
    {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V] [T2Space V]
    (B : LinearMap.BilinForm 𝕜 V) : B.toContinuousBilinearMap.toBilinForm = B :=
  rfl

/-- Forgetting continuity from the continuous bilinear map recovers the original form. -/
@[simp]
theorem _root_.LinearMap.BilinForm.toLinearMap₁₂_toContinuousBilinearMap
    {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul 𝕜 V] [FiniteDimensional 𝕜 V] [T2Space V]
    (B : LinearMap.BilinForm 𝕜 V) : B.toContinuousBilinearMap.toLinearMap₁₂ = B :=
  (rfl)

section

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The kernel of the bilinear form of a continuous linear map into the dual space is the kernel of
the map. -/
theorem _root_.ContinuousLinearMap.ker_toBilinForm (L : E →L[𝕜] E →L[𝕜] 𝕜) :
    LinearMap.ker L.toBilinForm = L.ker := by
  ext x
  simp [LinearMap.ext_iff, ContinuousLinearMap.ext_iff]

/-- The bilinear form of a continuous linear map into the dual space is left-separating exactly
when the map is injective. -/
theorem _root_.ContinuousLinearMap.separatingLeft_toBilinForm_iff_injective
    (L : E →L[𝕜] E →L[𝕜] 𝕜) :
    L.toBilinForm.SeparatingLeft ↔ Function.Injective L := by
  rw [LinearMap.separatingLeft_iff_ker_eq_bot, L.ker_toBilinForm]
  exact LinearMap.ker_eq_bot

/-- In finite dimensions, the bilinear form of a continuous linear map into the dual is
nondegenerate exactly when the map is injective. -/
theorem _root_.ContinuousLinearMap.nondegenerate_toBilinForm_iff_injective
    [FiniteDimensional 𝕜 E]
    (L : E →L[𝕜] E →L[𝕜] 𝕜) : L.toBilinForm.Nondegenerate ↔ Function.Injective L :=
  ⟨fun h ↦ L.separatingLeft_toBilinForm_iff_injective.1 h.1, fun h ↦
    .ofSeparatingLeft (L.separatingLeft_toBilinForm_iff_injective.2 h)⟩

/-- The bilinear form of a continuous linear map into the dual space is symmetric exactly when
the map takes symmetric values. -/
theorem _root_.ContinuousLinearMap.isSymm_toBilinForm_iff {L : E →L[𝕜] E →L[𝕜] 𝕜} :
    L.toBilinForm.IsSymm ↔ ∀ v w, L v w = L w v :=
  LinearMap.BilinForm.isSymm_def

/-- For a continuous linear map `B` into the dual space and a functional `s`, the value of `s` at
`w = B⁻¹ s` is `B w w`, with `B⁻¹` given by `ContinuousLinearMap.inverse`. If `B` is not invertible,
both sides are `0`, the inverse being `0` by convention. -/
theorem _root_.ContinuousLinearMap.apply_inverse_self_eq (B : E →L[𝕜] E →L[𝕜] 𝕜)
    (s : E →L[𝕜] 𝕜) : s (B.inverse s) = B (B.inverse s) (B.inverse s) := by
  by_cases hB : B.IsInvertible
  · rw [hB.self_apply_inverse]
  · simp [ContinuousLinearMap.inverse_of_not_isInvertible hB]

/-- A vector spanning the kernel of a continuous linear map is killed by it. -/
theorem _root_.ContinuousLinearMap.apply_eq_zero_of_ker_eq_span_singleton {F : Type*}
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] {H : E →L[𝕜] F} {v : E}
    (hker : H.ker = 𝕜 ∙ v) : H v = 0 :=
  LinearMap.mem_ker.1 (hker.ge (Submodule.mem_span_singleton_self v))

/-- A symmetric continuous bilinear form `H` whose kernel is the line `𝕜 ∙ v` is nondegenerate on
the kernel of a functional `ℓ` with `ℓ v = 1`: a vector `w` with `ℓ w = 0` that is `H`-orthogonal
to the kernel of `ℓ` is `0`. -/
theorem _root_.ContinuousLinearMap.eq_zero_of_forall_apply_eq_zero_of_ker_eq_span_singleton
    {H : E →L[𝕜] E →L[𝕜] 𝕜} {v : E} {ℓ : E →L[𝕜] 𝕜} (hsymm : ∀ u w, H u w = H w u)
    (hker : H.ker = 𝕜 ∙ v) (hℓ : ℓ v = 1) {w : E} (hw : ℓ w = 0)
    (hH : ∀ u, ℓ u = 0 → H w u = 0) : w = 0 := by
  have hv : H v = 0 := H.apply_eq_zero_of_ker_eq_span_singleton hker
  have hHw : H w = 0 := by
    ext y
    have hy : y = ℓ y • v + (y - ℓ y • v) := by abel
    rw [hy, map_add, map_smul, hsymm w v, hv, hH _ (by simp [hℓ])]
    simp
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (hker.le (LinearMap.mem_ker.2 hHw))
  rw [map_smul, hℓ, smul_eq_mul, mul_one] at hw
  simp [hw]

/-- A weighted sum of squares `∑ⱼ c j (ℓ j x)²` of finitely many continuous linear functionals
`ℓ j` is the diagonal `x ↦ Q x x` of a continuous bilinear form `Q`, namely
`Q x y = ∑ⱼ c j * ℓ j x * ℓ j y`. -/
theorem _root_.ContinuousLinearMap.exists_apply_self_eq_sum_mul_sq {ι : Type*} [Fintype ι]
    (ℓ : ι → E →L[𝕜] 𝕜) (c : ι → 𝕜) :
    ∃ Q : E →L[𝕜] E →L[𝕜] 𝕜, ∀ x, Q x x = ∑ j, c j * ℓ j x ^ 2 :=
  ⟨∑ j, c j • (ℓ j).smulRight (ℓ j), fun x ↦ by simp [sq]⟩

end

section FiniteDimensional

variable {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [TopologicalSpace E]
  [ContinuousAdd E] [Module 𝕜 E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
  {L : E →L[𝕜] E →L[𝕜] 𝕜}

/-- In finite dimensions an injective continuous linear map into the dual is invertible, over any
normed field: if `d` is the dual basis of a basis `b` for the bilinear form of `L`, the
inverse is `f ↦ ∑ i, f (b i) • d i`, a finite sum of evaluations and hence continuous. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_injective
    (hinj : Function.Injective L) : L.IsInvertible := by
  classical
  have hnd := L.nondegenerate_toBilinForm_iff_injective.2 hinj
  let b := Module.finBasis 𝕜 E
  let d := L.toBilinForm.dualBasis hnd b
  let g : (E →L[𝕜] 𝕜) →L[𝕜] E :=
    ∑ i, (ContinuousLinearMap.applyₗ 𝕜 (RingHom.id 𝕜) (b i)).smulRight (d i)
  have hLg (f : E →L[𝕜] 𝕜) : L (g f) = f := by
    refine ContinuousLinearMap.coe_injective (b.ext fun j ↦ ?_)
    have hd (i) : L (d i) (b j) = if j = i then 1 else 0 := by
      simpa only [ContinuousLinearMap.toBilinForm_apply] using
        LinearMap.BilinForm.apply_dualBasis_left hnd b i j
    simp [g, hd]
  refine .of_inverse (g := g) ?_ ?_
  · ext f v
    simp [hLg]
  · ext v
    exact hinj (by simp [hLg])

/-- In finite dimensions, a continuous linear map into the dual whose bilinear form is
left-separating is invertible. This is the musical isomorphism of a nondegenerate metric. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_separatingLeft
    (hsep : L.toBilinForm.SeparatingLeft) : L.IsInvertible :=
  ContinuousLinearMap.isInvertible_of_injective
    ((L.separatingLeft_toBilinForm_iff_injective).1 hsep)

/-- In finite dimensions, a continuous linear map into the dual is invertible exactly when its
bilinear form is left-separating. -/
theorem _root_.ContinuousLinearMap.isInvertible_iff_separatingLeft :
    L.IsInvertible ↔ L.toBilinForm.SeparatingLeft :=
  ⟨fun h ↦ L.separatingLeft_toBilinForm_iff_injective.2 h.injective,
    ContinuousLinearMap.isInvertible_of_separatingLeft⟩

/-- In finite dimensions, a continuous linear map into the dual is invertible exactly when its
bilinear form is nondegenerate. -/
theorem _root_.ContinuousLinearMap.isInvertible_iff_nondegenerate_toBilinForm :
    L.IsInvertible ↔ L.toBilinForm.Nondegenerate :=
  L.isInvertible_iff_separatingLeft.trans ⟨.ofSeparatingLeft, And.left⟩

end FiniteDimensional

section Complete

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [Module 𝕜 E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E] {L : E →L[𝕜] E →L[𝕜] 𝕜}

/-- On a finite-dimensional Hausdorff space over a complete nontrivially normed field, a surjective
continuous linear map into the dual is invertible: the dual has the same finite dimension as the
space, so surjectivity forces injectivity. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_surjective
    (hsurj : Function.Surjective L) : L.IsInvertible :=
  ContinuousLinearMap.isInvertible_of_injective
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (V₂ := E →L[𝕜] 𝕜)
      ContinuousLinearMap.dual_finrank_eq.symm (f := (L : E →ₗ[𝕜] E →L[𝕜] 𝕜))).2 hsurj)

/-- Contraction with a bilinear form on a finite-dimensional space is an invertible
continuous linear map to the continuous dual exactly when the form is left-separating. -/
@[simp low]
theorem isInvertible_toContinuousBilinearMap_iff_separatingLeft
    {b : LinearMap.BilinForm 𝕜 E} :
    b.toContinuousBilinearMap.IsInvertible ↔ b.SeparatingLeft := by
  rw [ContinuousLinearMap.isInvertible_iff_separatingLeft,
    LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap]

/-- **A left-separating form is a closed embedding into the dual.** For a form `B` with trivial
left radical on a finite-dimensional Hausdorff topological vector space over a complete field, the
covector map `E → Dual 𝕜 E`, `v ↦ B v`, is a closed embedding for the module topology on the
algebraic dual: it is an injective linear map out of a finite-dimensional space. Composing with
the inclusion of a subspace, which is closed, gives the same for the restriction to a subspace. -/
theorem _root_.LinearMap.SeparatingLeft.isClosedEmbedding [TopologicalSpace (Module.Dual 𝕜 E)]
    [IsModuleTopology 𝕜 (Module.Dual 𝕜 E)] {B : LinearMap.BilinForm 𝕜 E}
    (hsep : B.SeparatingLeft) : Topology.IsClosedEmbedding B :=
  have := IsModuleTopology.isTopologicalAddGroup 𝕜 (Module.Dual 𝕜 E)
  have := ModuleTopology.t2Space (Module.finBasis 𝕜 (Module.Dual 𝕜 E))
  LinearMap.isClosedEmbedding_of_injective (LinearMap.separatingLeft_iff_ker_eq_bot.mp hsep)

end Complete

/-- Nondegeneracy is open for a family of bilinear forms on a finite free module over a `T₁`
topological domain. Only continuity of each scalar evaluation is required. -/
theorem isOpen_setOf_nondegenerate
    {𝕜 V X : Type*} [CommRing 𝕜] [IsDomain 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜]
    [T1Space 𝕜] [AddCommGroup V] [Module 𝕜 V] [Module.Free 𝕜 V] [Module.Finite 𝕜 V]
    [TopologicalSpace X]
    {B : X → LinearMap.BilinForm 𝕜 V}
    (hB : ∀ v w, Continuous fun x ↦ B x v w) :
    IsOpen {x | (B x).Nondegenerate} := by
  let b := Module.finBasis 𝕜 V
  have hc : Continuous fun x ↦ ((B x).toMatrix b).det := by
    refine Continuous.matrix_det (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    simpa only [LinearMap.BilinForm.toMatrix_apply] using hB (b i) (b j)
  have hset : {x | (B x).Nondegenerate} =
      (fun x ↦ ((B x).toMatrix b).det) ⁻¹' {0}ᶜ := by
    ext x
    exact LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b
  rw [hset]
  exact isOpen_compl_singleton.preimage hc

/-- In finite dimensions, the continuous bilinear forms whose bilinear form is nondegenerate form
an open set. -/
theorem _root_.ContinuousLinearMap.isOpen_setOf_nondegenerate_toBilinForm
    {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E] :
    IsOpen {B : E →L[𝕜] E →L[𝕜] 𝕜 | B.toBilinForm.Nondegenerate} :=
  isOpen_setOf_nondegenerate fun v w ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply, Function.comp_def] using
      (continuous_eval_const (F := E →L[𝕜] 𝕜) w).comp (continuous_eval_const v)

/-- In finite dimensions, nondegeneracy of the bilinear form of a continuous family of continuous
bilinear forms at a point persists on a neighbourhood of the point. -/
theorem _root_.ContinuousAt.eventually_toBilinForm_nondegenerate
    {X 𝕜 E : Type*} [TopologicalSpace X] [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
    {g : X → E →L[𝕜] E →L[𝕜] 𝕜} {x : X}
    (hg : ContinuousAt g x) (hnd : (g x).toBilinForm.Nondegenerate) :
    ∀ᶠ y in nhds x, (g y).toBilinForm.Nondegenerate :=
  hg.eventually (ContinuousLinearMap.isOpen_setOf_nondegenerate_toBilinForm.mem_nhds hnd)

/-- In finite dimensions, a continuous linear map into the dual that is positive on nonzero
diagonal vectors is invertible. This is the musical isomorphism of a Riemannian metric. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_pos
    {𝕜 E : Type*} [NormedField 𝕜] [Preorder 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [ContinuousAdd E] [Module 𝕜 E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E]
    {L : E →L[𝕜] E →L[𝕜] 𝕜} (hpos : ∀ v, v ≠ 0 → 0 < L v v) : L.IsInvertible :=
  ContinuousLinearMap.isInvertible_of_separatingLeft fun v hv ↦ by
    by_contra hv0
    exact (hpos v hv0).ne' (hv v)

/-- A continuous linear map into the dual that is positive on nonzero diagonal vectors is
nonnegative on the whole diagonal. -/
theorem _root_.ContinuousLinearMap.apply_self_nonneg_of_pos
    {𝕜 E : Type*} [NormedField 𝕜] [Preorder 𝕜] [AddCommGroup E] [TopologicalSpace E]
    [Module 𝕜 E] {L : E →L[𝕜] E →L[𝕜] 𝕜} (hpos : ∀ v, v ≠ 0 → 0 < L v v) (v : E) :
    0 ≤ L v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · exact (hpos v hv).le

/-- A positive quadratic lower bound makes a continuous bilinear form invertible
as a map into the dual of a finite-dimensional real normed space. -/
theorem _root_.ContinuousLinearMap.isInvertible_of_mul_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a)
    (hB : ∀ v, a * ‖v‖ ^ 2 ≤ B v v) : B.IsInvertible :=
  ContinuousLinearMap.isInvertible_of_pos fun v hv ↦
    (mul_pos ha (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))).trans_le (hB v)

/-- A positive quadratic lower bound controls the norm of the inverse map from the dual. -/
theorem _root_.ContinuousLinearMap.norm_inverse_le_of_mul_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B : E →L[ℝ] E →L[ℝ] ℝ} {a : ℝ} (ha : 0 < a)
    (hB : ∀ v, a * ‖v‖ ^ 2 ≤ B v v) : ‖B.inverse‖ ≤ a⁻¹ := by
  have hInv := ContinuousLinearMap.isInvertible_of_mul_norm_sq_le ha hB
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
  intro ξ
  let r := ‖B.inverse ξ‖
  have hr : 0 ≤ r := norm_nonneg _
  have h := hB (B.inverse ξ)
  rw [hInv.self_apply_inverse] at h
  have hle : a * r ^ 2 ≤ ‖ξ‖ * r := h.trans ((le_abs_self _).trans (ξ.le_opNorm (B.inverse ξ)))
  rw [inv_mul_eq_div]
  apply (le_div_iff₀ ha).2
  by_cases hz : ‖B.inverse ξ‖ = 0
  · rw [hz, zero_mul]
    exact norm_nonneg _
  have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
  have hmul : (r * a) * r ≤ ‖ξ‖ * r := by nlinarith only [hle]
  exact le_of_mul_le_mul_right hmul hp

/-- Pullback of a bilinear form to a positive form makes the map surjective in equal dimension. -/
theorem _root_.ContinuousLinearMap.surjective_of_pullback_pos
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [FiniteDimensional ℝ F]
    (D : E →L[ℝ] F)
    {A : E →L[ℝ] E →L[ℝ] ℝ} {B : F →L[ℝ] F →L[ℝ] ℝ}
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (hpos : ∀ v, v ≠ 0 → 0 < A v v) (hmetric : ∀ v, B (D v) (D v) = A v v) :
    Function.Surjective D := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := D.toLinearMap)).mp
  refine (injective_iff_map_eq_zero D).2 fun v hv ↦ ?_
  by_contra hne
  have ha := hpos v hne
  rw [← hmetric, hv, map_zero] at ha
  simp at ha

section Convex

open Bornology Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousConstSMul ℝ V]

/-- If `c • g ≤ h` on the diagonal for some `c > 0`, then the unit set `{v | h v v < 1}` of `h` is
von Neumann bounded as soon as the unit set of `g` is. -/
theorem isVonNBounded_setOfPred_lt_one_of_le {g h : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ v, c * g v v ≤ h v v) (hg : IsVonNBounded ℝ {v | g v v < 1}) :
    IsVonNBounded ℝ {v | h v v < 1} := by
  -- The unit set of `h` lies in the image of the unit set of `g` under scaling by `(√c)⁻¹`.
  set r := Real.sqrt c
  have hr : 0 < r := Real.sqrt_pos.mpr hc
  refine (hg.image (r⁻¹ • ContinuousLinearMap.id ℝ V)).subset ?_
  intro v hv
  refine ⟨r • v, ?_, by simp [smul_smul, mul_inv_cancel₀ hr.ne']⟩
  simp only [mem_ofPred_eq, map_smul, _root_.smul_apply, smul_eq_mul] at hv ⊢
  calc r * (r * g v v) = c * g v v := by rw [← mul_assoc, Real.mul_self_sqrt hc.le]
    _ ≤ h v v := hle v
    _ < 1 := hv

omit [ContinuousConstSMul ℝ V] in
/-- The symmetric, positive definite continuous bilinear forms on a real topological vector space
are closed under convex combinations. -/
theorem convex_setOfPred_symm_pos :
    Convex ℝ {g : V →L[ℝ] V →L[ℝ] ℝ | (∀ v w, g v w = g w v) ∧ ∀ v, v ≠ 0 → 0 < g v v} := by
  rintro g ⟨hgs, hgp⟩ g' ⟨hgs', hgp'⟩ a b ha hb hab
  refine ⟨fun v w ↦ by simp [hgs v w, hgs' v w], fun v hv ↦ ?_⟩
  have hab' : (a • g + b • g') v v = a * g v v + b * g' v v := by simp
  rw [hab']
  -- One of the two coefficients is positive.
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hgp' v hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hgp v hv)) (mul_nonneg hb (hgp' v hv).le)

/-- The fibrewise conditions of a Riemannian metric cut out a convex set: the continuous bilinear
forms on a real topological vector space that are symmetric, positive definite and have a
von Neumann bounded unit set are closed under convex combinations. -/
theorem convex_setOfPred_symm_pos_isVonNBounded :
    Convex ℝ {g : V →L[ℝ] V →L[ℝ] ℝ | (∀ v w, g v w = g w v) ∧ (∀ v, v ≠ 0 → 0 < g v v) ∧
      IsVonNBounded ℝ {v | g v v < 1}} := by
  -- A positive definite form is nonnegative on the diagonal.
  have nonneg {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : ∀ v, v ≠ 0 → 0 < g v v) (v : V) : 0 ≤ g v v := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hg v hv).le
  rw [convex_iff_forall_pos]
  rintro g ⟨hgs, hgp, hgb⟩ g' ⟨hgs', hgp', -⟩ a b ha hb hab
  have hab' (v : V) : (a • g + b • g') v v = a * g v v + b * g' v v := by simp
  obtain ⟨hs, hp⟩ := convex_setOfPred_symm_pos ⟨hgs, hgp⟩ ⟨hgs', hgp'⟩ ha.le hb.le hab
  exact ⟨hs, hp, isVonNBounded_setOfPred_lt_one_of_le ha (fun v ↦ by
    rw [hab']; exact le_add_of_nonneg_right (mul_nonneg hb.le (nonneg hgp' v))) hgb⟩

omit [ContinuousConstSMul ℝ V] in
/-- A continuous bilinear form that reads as a form `q` pulled back along a continuous linear
equivalence `L`, `g v w = q (L v) (L w)`, inherits from `q` the fibrewise conditions on a
Riemannian metric: symmetry, positive definiteness and a von Neumann bounded unit set. -/
theorem _root_.ContinuousLinearEquiv.mem_setOfPred_symm_pos_isVonNBounded_of_apply
    {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] (L : V ≃L[ℝ] W)
    {q : W →L[ℝ] W →L[ℝ] ℝ}
    (hq : q ∈ {q : W →L[ℝ] W →L[ℝ] ℝ | (∀ v w, q v w = q w v) ∧ (∀ v, v ≠ 0 → 0 < q v v) ∧
      IsVonNBounded ℝ {v | q v v < 1}})
    {g : V →L[ℝ] V →L[ℝ] ℝ} (hg : ∀ v w, g v w = q (L v) (L w)) :
    g ∈ {g : V →L[ℝ] V →L[ℝ] ℝ | (∀ v w, g v w = g w v) ∧ (∀ v, v ≠ 0 → 0 < g v v) ∧
      IsVonNBounded ℝ {v | g v v < 1}} := by
  obtain ⟨hqs, hqp, hqb⟩ := hq
  refine ⟨fun v w ↦ by rw [hg, hg, hqs], fun v hv ↦ ?_, ?_⟩
  · rw [hg]
    exact hqp _ (by simpa using hv)
  -- The unit set is the image of the unit set of `q` under `L⁻¹`.
  refine (hqb.image (L.symm : W →L[ℝ] V)).subset ?_
  intro v hv
  refine ⟨L v, ?_, by simp⟩
  rw [mem_ofPred_eq, hg] at hv
  exact hv

omit [ContinuousConstSMul ℝ V] in
/-- A continuous bilinear form that reads as the inner product of a real inner product space
through a continuous linear equivalence `L` is symmetric and positive definite, with von Neumann
bounded unit set: these are the fibrewise conditions on a Riemannian metric. -/
theorem _root_.ContinuousLinearEquiv.mem_setOfPred_symm_pos_isVonNBounded_of_inner
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (L : V ≃L[ℝ] G)
    {g : V →L[ℝ] V →L[ℝ] ℝ}
    (hg : ∀ v w, g v w = inner ℝ (L v) (L w)) :
    g ∈ {g : V →L[ℝ] V →L[ℝ] ℝ | (∀ v w, g v w = g w v) ∧ (∀ v, v ≠ 0 → 0 < g v v) ∧
      IsVonNBounded ℝ {v | g v v < 1}} := by
  -- The inner product of `G` is itself symmetric, positive definite and bounded on its unit set.
  refine L.mem_setOfPred_symm_pos_isVonNBounded_of_apply (q := innerSL ℝ)
    ⟨fun v w ↦ real_inner_comm .., fun v hv ↦ real_inner_self_pos.2 hv,
      (NormedSpace.isVonNBounded_ball ℝ G 1).subset fun v hv ↦ ?_⟩
    fun v w ↦ by rw [hg, innerSL_apply_apply]
  rw [mem_ofPred_eq, innerSL_apply_apply, real_inner_self_eq_norm_sq] at hv
  simpa using (sq_lt_one_iff₀ (norm_nonneg _)).mp hv

end Convex

/-- Strict positivity on nonzero diagonal vectors is open in the space of continuous real
bilinear forms on a finite-dimensional space. Symmetry is not imposed. -/
theorem isOpen_setOf_forall_bilinear_apply_self_pos
    {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousSMul ℝ E] [Module.Finite ℝ E] :
    IsOpen {b : E →L[ℝ] E →L[ℝ] ℝ | ∀ v, v ≠ 0 → 0 < b v v} := by
  let e := Module.finBasis ℝ E
  let A := fun b : E →L[ℝ] E →L[ℝ] ℝ ↦ b.toBilinForm.toMatrix e
  have hA : Continuous A := by
    apply continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    simpa only [A, LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
      id_eq] using
      ((continuous_id : Continuous (id : (E →L[ℝ] E →L[ℝ] ℝ) → _)).eval_const
        (e i)).eval_const (e j)
  have heq : {b : E →L[ℝ] E →L[ℝ] ℝ | ∀ v, v ≠ 0 → 0 < b v v} =
      A ⁻¹' {a | ∀ v, v ≠ 0 → 0 < v ⬝ᵥ a *ᵥ v} := by
    ext b
    constructor
    · intro hb v hv
      rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
      exact hb _ (e.equivFun.symm.map_ne_zero_iff.mpr hv)
    · intro hb v hv
      have h := hb (e.equivFun v) (by simpa using hv)
      simpa only [A, LinearMap.BilinForm.dotProduct_toMatrix_mulVec,
        LinearEquiv.symm_apply_apply, ContinuousLinearMap.toBilinForm_apply] using h
  rw [heq]
  simpa only [star_trivial, RCLike.re_to_real] using
    (isOpen_setOfPred_re_dotProduct_pos (𝕜 := ℝ)).preimage hA

/-- The pairs `(B, A)` of a continuous bilinear form and a continuous linear endomorphism of a
finite-dimensional space with `B(u, A u) > 0` for every `u ≠ 0` form an open set. -/
theorem isOpen_setOf_forall_bilinear_apply_endomorphism_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsOpen {p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) | ∀ u, u ≠ 0 → 0 < p.1 u (p.2 u)} := by
  -- `(B, A) ↦ B(·, A ·)` is continuous, and positive definite forms form an open set.
  have hc : Continuous fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E) ↦
      ((ContinuousLinearMap.compL ℝ E E ℝ).flip p.2).comp p.1 := by fun_prop
  exact isOpen_setOf_forall_bilinear_apply_self_pos.preimage hc

/-- The continuous linear endomorphisms `A` of a finite-dimensional space tamed by a fixed
continuous bilinear form `B`, that is with `B(u, A u) > 0` for every `u ≠ 0`, form an open set. -/
theorem isOpen_setOf_forall_endomorphism_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) :
    IsOpen {A : E →L[ℝ] E | ∀ u, u ≠ 0 → 0 < B u (A u)} :=
  isOpen_setOf_forall_bilinear_apply_endomorphism_pos.preimage
    (continuous_const.prodMk continuous_id)

/-- The diagonal of a continuous bilinear form at `v` is `‖v‖²` times its value at the unit
vector `‖v‖⁻¹ • v` (both sides vanish at `v = 0`). -/
theorem _root_.ContinuousLinearMap.apply_self_eq_norm_sq_mul_apply_inv_norm_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (b : E →L[ℝ] E →L[ℝ] ℝ) (v : E) :
    b v v = ‖v‖ ^ 2 * b (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  field_simp [norm_ne_zero_iff.2 hv]

/-- On a real normed space, a continuous bilinear form `b` with `c ≤ b u u` on the unit sphere
satisfies `c ‖v‖² ≤ b v v` for every `v`. -/
theorem mul_norm_sq_le_of_forall_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b : E →L[ℝ] E →L[ℝ] ℝ} {c : ℝ}
    (h : ∀ u ∈ Metric.sphere (0 : E) 1, c ≤ b u u) (v : E) : c * ‖v‖ ^ 2 ≤ b v v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rw [ContinuousLinearMap.apply_self_eq_norm_sq_mul_apply_inv_norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (h _ (by simp [norm_smul, hv])) (by positivity)

/-- On a finite-dimensional real normed space, a bilinear form `B` with `c ≤ B u u` on the unit
sphere satisfies `c ‖v‖² ≤ B v v` for every `v`. -/
theorem _root_.LinearMap.BilinForm.mul_norm_sq_le_of_forall_mem_sphere {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (B : LinearMap.BilinForm ℝ E) {c : ℝ} (h : ∀ u ∈ Metric.sphere (0 : E) 1, c ≤ B u u)
    (v : E) : c * ‖v‖ ^ 2 ≤ B v v := by
  simpa using TauCeti.mul_norm_sq_le_of_forall_mem_sphere (b := B.toContinuousBilinearMap)
    (fun u hu ↦ by simpa using h u hu) v

/-- **Uniform coercivity over a compact family.** On a finite-dimensional real normed space, let
`b x` be a family of continuous bilinear forms, continuous on a compact set `K`, such that
`b x v v` is positive for every `x ∈ K` and every nonzero `v`. Then one positive constant `c`
gives `c ‖v‖² ≤ b x v v` for every `x ∈ K` and every `v`. Symmetry of the forms is not needed. -/
theorem _root_.IsCompact.exists_pos_forall_mul_norm_sq_le
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set X} (hK : IsCompact K) {b : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ContinuousOn b K) (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < b x v v) :
    ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ b x v v := by
  -- The minimum over the compact set `K × S`, with `S` the unit sphere, is the constant.
  have hcont : ContinuousOn (fun p : X × E ↦ b p.1 p.2 p.2) (K ×ˢ Metric.sphere (0 : E) 1) :=
    ((hb.comp continuousOn_fst fun _ (hp : _ ∈ K ×ˢ _) ↦ hp.1).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  obtain ⟨c, hc, hle⟩ := (hK.prod (isCompact_sphere 0 1)).exists_forall_le' hcont
    fun p hp ↦ hpos p.1 hp.1 p.2 (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)
  exact ⟨c, hc, fun x hx ↦ mul_norm_sq_le_of_forall_mem_sphere fun u hu ↦ hle (x, u) ⟨hx, hu⟩⟩

/-- **Uniform coercivity on a thickening of a compact set.** On a finite-dimensional real normed
space, let `b x` be a family of continuous bilinear forms, continuous on an open subset `U` of a
proper metric space, such that `b x v v` is positive for every nonzero `v` at every point `x` of a
compact set `K ⊆ U`. Then some closed thickening of `K` lies in `U`, and on it one positive constant
`c` gives `c ‖v‖² ≤ b x v v`. -/
theorem _root_.IsCompact.exists_pos_cthickening_subset_forall_mul_norm_sq_le
    {X E : Type*} [PseudoMetricSpace X] [ProperSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {b : X → E →L[ℝ] E →L[ℝ] ℝ} (hb : ContinuousOn b U)
    (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < b x v v) :
    ∃ δ > 0, Metric.cthickening δ K ⊆ U ∧
      ∃ c > 0, ∀ x ∈ Metric.cthickening δ K, ∀ v, c * ‖v‖ ^ 2 ≤ b x v v := by
  -- Positivity holds on an open neighbourhood of `K`, which contains a closed thickening of `K`.
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open
    (hb.isOpen_inter_preimage hU isOpen_setOf_forall_bilinear_apply_self_pos)
    fun x hx ↦ ⟨hKU hx, hpos x hx⟩
  obtain ⟨c, hc, hle⟩ := (hK.cthickening (r := δ)).exists_pos_forall_mul_norm_sq_le
    (hb.mono fun x hx ↦ (hsub hx).1) fun x hx ↦ (hsub hx).2
  exact ⟨δ, hδ, fun x hx ↦ (hsub hx).1, c, hc, hle⟩

/-- **Coercivity persists near a point, uniformly over a compact family.** On a finite-dimensional
real normed space, let `b (x, y)` be continuous bilinear forms, continuous on `D × L` for a compact
set `D`, and let `y₀ ∈ L` with `c ‖v‖² ≤ b (x, y₀) v v` for every `x ∈ D`. Then for every `c' < c`,
every `y ∈ L` near `y₀` satisfies `c' ‖v‖² ≤ b (x, y) v v` for every `x ∈ D`. -/
theorem _root_.IsCompact.eventually_forall_mul_norm_sq_le
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {D : Set X} {L : Set Y} (hD : IsCompact D)
    {b : X × Y → E →L[ℝ] E →L[ℝ] ℝ} (hb : ContinuousOn b (D ×ˢ L)) {y₀ : Y} (hy₀ : y₀ ∈ L)
    {c c' : ℝ} (hc' : c' < c) (hcb : ∀ x ∈ D, ∀ v, c * ‖v‖ ^ 2 ≤ b (x, y₀) v v) :
    ∀ᶠ y in nhdsWithin y₀ L, ∀ x ∈ D, ∀ v, c' * ‖v‖ ^ 2 ≤ b (x, y) v v := by
  -- By the tube lemma, the diagonal on unit vectors stays above `c'` near `y₀`, over all of `D`.
  set S := D ×ˢ Metric.sphere (0 : E) 1
  have hψ : ContinuousOn (fun p : Y × X × E ↦ b (p.2.1, p.1) p.2.2 p.2.2) (L ×ˢ S) :=
    ((hb.comp (continuous_snd.fst.prodMk continuous_fst).continuousOn
      fun _ (hp : _ ∈ L ×ˢ S) ↦ ⟨hp.2.1, hp.1⟩).clm_apply continuous_snd.snd.continuousOn).clm_apply
      continuous_snd.snd.continuousOn
  have hunit : ∀ᶠ y in nhds y₀, ∀ q ∈ S, (y, q) ∈ L ×ˢ S → c' < b (q.1, y) q.2 q.2 :=
    (hD.prod (isCompact_sphere 0 1)).eventually_forall_of_forall_eventually fun q hq ↦ by
      have h₀ := hcb q.1 hq.1 q.2
      rw [mem_sphere_zero_iff_norm.1 hq.2, one_pow, mul_one] at h₀
      exact (eventually_nhdsWithin_iff.1 ((hψ _ ⟨hy₀, hq⟩).eventually
        (lt_mem_nhds (hc'.trans_le h₀)))).mono fun _ hp ↦ hp
  exact eventually_nhdsWithin_iff.2 (hunit.mono fun y hy hyL x hx ↦
    mul_norm_sq_le_of_forall_mem_sphere fun u hu ↦ (hy (x, u) ⟨hx, hu⟩ ⟨hyL, hx, hu⟩).le)

/-- **Comparison of two quadratic forms with continuous coefficients.** Let `g x` and `h x` be
homogeneous of degree two in `c`, jointly continuous in `(x, c)`, with `h ≥ 0` and `g x₀` positive
away from `0`. Then near `x₀`, `g x` stays positive away from `0` and `h x ≤ C g x` for one
constant `C`. -/
theorem exists_eventually_forall_pos_and_le_mul {X ι : Type*} [TopologicalSpace X] [Finite ι]
    {g h : X → (ι → ℝ) → ℝ} (hg : Continuous (Function.uncurry g))
    (hh : Continuous (Function.uncurry h))
    (hgs : ∀ x (r : ℝ) c, g x (r • c) = r ^ 2 * g x c)
    (hhs : ∀ x (r : ℝ) c, h x (r • c) = r ^ 2 * h x c) (hh0 : ∀ x c, 0 ≤ h x c) {x₀ : X}
    (hpos : ∀ c, c ≠ 0 → 0 < g x₀ c) :
    ∃ C, ∀ᶠ x in nhds x₀, ∀ c, c ≠ 0 → 0 < g x c ∧ h x c ≤ C * g x c := by
  have := Fintype.ofFinite ι
  -- Bounds on the unit sphere of coefficients at `x₀`, which persist near `x₀` by compactness.
  set S := Metric.sphere (0 : ι → ℝ) 1
  have hS : IsCompact S := isCompact_sphere 0 1
  obtain ⟨ε, hε, hεS⟩ : ∃ ε > 0, ∀ c ∈ S, ε < g x₀ c := by
    rcases S.eq_empty_or_nonempty with hSe | hSn
    · exact ⟨1, one_pos, by simp [hSe]⟩
    obtain ⟨c₀, hc₀, hmin⟩ :=
      hS.exists_isMinOn hSn (hg.comp (Continuous.prodMk_right x₀)).continuousOn
    have hc₀0 : c₀ ≠ 0 := by rintro rfl; simp [S] at hc₀
    refine ⟨g x₀ c₀ / 2, half_pos (hpos c₀ hc₀0), fun c hc ↦ ?_⟩
    have h₁ : g x₀ c₀ ≤ g x₀ c := hmin hc
    linarith [hpos c₀ hc₀0]
  obtain ⟨B, hBS⟩ : ∃ B, ∀ c ∈ S, h x₀ c < B := by
    obtain ⟨B, hB⟩ :=
      hS.exists_bound_of_continuousOn (hh.comp (Continuous.prodMk_right x₀)).continuousOn
    refine ⟨B + 1, fun c hc ↦ ?_⟩
    have := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hB c hc)
    simp only [Function.comp_apply, Function.uncurry_apply_pair] at this
    linarith
  have hev : ∀ᶠ x in nhds x₀, ∀ c ∈ S, ε < g x c ∧ h x c < B :=
    hS.eventually_forall_of_forall_eventually fun c hc ↦ by
      have h₁ : ∀ᶠ z in nhds (x₀, c), ε < Function.uncurry g z :=
        hg.continuousAt.eventually (lt_mem_nhds (hεS c hc))
      have hB' : Function.uncurry h (x₀, c) < B := hBS c hc
      have h₂ : ∀ᶠ z in nhds (x₀, c), Function.uncurry h z < B :=
        hh.continuousAt.eventually (gt_mem_nhds hB')
      filter_upwards [h₁, h₂] with z hz₁ hz₂ using ⟨hz₁, hz₂⟩
  refine ⟨B / ε, hev.mono fun x hx c hc ↦ ?_⟩
  -- Rescale `c` to the unit sphere; both sides are homogeneous of degree two.
  set r := ‖c‖
  have hr : 0 < r := norm_pos_iff.2 hc
  have hc' : r⁻¹ • c ∈ S := by simp [S, norm_smul, r, inv_mul_cancel₀ hr.ne']
  have hcr : c = r • (r⁻¹ • c) := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  obtain ⟨hgε, hhB⟩ := hx _ hc'
  rw [hcr, hgs, hhs]
  have hB : 0 < B := (hh0 _ _).trans_lt hhB
  refine ⟨mul_pos (pow_pos hr 2) (hε.trans hgε), ?_⟩
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc h x (r⁻¹ • c) ≤ B := hhB.le
    _ = B / ε * ε := by field_simp
    _ ≤ B / ε * g x (r⁻¹ • c) := mul_le_mul_of_nonneg_left hgε.le (by positivity)

/-- A continuous bilinear form that is negative on the nonzero vectors of a finite-dimensional
subspace is uniformly negative there: it is bounded by a negative multiple of the squared norm. -/
theorem _root_.ContinuousLinearMap.exists_pos_forall_le_neg_mul_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E →L[ℝ] ℝ) (N : Submodule ℝ E) [FiniteDimensional ℝ N]
    (hN : ∀ x ∈ N, x ≠ 0 → L x x < 0) :
    ∃ c > 0, ∀ x ∈ N, L x x ≤ -(c * ‖x‖ ^ 2) := by
  obtain ⟨c, hc, h⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le (E := N)
    (b := fun _ ↦ -(L.bilinearComp N.subtypeL N.subtypeL)) continuousOn_const
    fun _ _ v hv ↦ by simpa using hN v v.property (by simpa using hv)
  exact ⟨c, hc, fun x hx ↦ by have := h () rfl ⟨x, hx⟩; simp at this; linarith⟩

/-- **Uniform bound over a compact family.** On a real normed space, let `b x` be a family of
continuous bilinear forms, continuous on a compact set `K`. Then one constant `C` gives
`b x v v ≤ C ‖v‖²` for every `x ∈ K` and every `v`. -/
theorem _root_.IsCompact.exists_forall_le_mul_norm_sq
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set X} (hK : IsCompact K) {b : X → E →L[ℝ] E →L[ℝ] ℝ}
    (hb : ContinuousOn b K) : ∃ C, ∀ x ∈ K, ∀ v, b x v v ≤ C * ‖v‖ ^ 2 := by
  -- `hb` is stated for the topology of `→L[ℝ]`, which is the operator-norm topology only up to
  -- unfolding instances, so it is passed by `exact`.
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := b) (by exact hb)
  refine ⟨C, fun x hx v ↦ ?_⟩
  calc b x v v ≤ ‖b x‖ * ‖v‖ * ‖v‖ := (Real.le_norm_self _).trans ((b x).le_opNorm₂ v v)
    _ = ‖b x‖ * ‖v‖ ^ 2 := by ring
    _ ≤ C * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right (hC x hx) (sq_nonneg _)

/-- **Uniform coercivity over a compact set of operators.** On a finite-dimensional real normed
space, let `b` be a continuous bilinear form and `T` a compact set of continuous endomorphisms
such that `b v (B v)` is positive for every `B ∈ T` and every nonzero `v`. Then one positive
constant `c` gives `c ‖v‖² ≤ b v (B v)` for every `B ∈ T` and every `v`. For a symplectic form
`b`, these are uniform tameness constants over a compact set of tamed structures. -/
theorem _root_.IsCompact.exists_pos_forall_mul_norm_sq_le_compRight
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set (E →L[ℝ] E)} (hT : IsCompact T) (b : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ B ∈ T, ∀ v, v ≠ 0 → 0 < b v (B v)) :
    ∃ c > 0, ∀ B ∈ T, ∀ v, c * ‖v‖ ^ 2 ≤ b v (B v) :=
  -- The forms `b(·, B ·)` depend continuously on `B`.
  hT.exists_pos_forall_mul_norm_sq_le
    (b := fun B ↦ ((ContinuousLinearMap.compL ℝ E E ℝ).flip B).comp b)
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.clm_comp continuous_const).continuousOn
    hpos

/-- **Finsler's lemma for a positive semidefinite form, over a compact family.** On a
finite-dimensional real normed space, let `a x` and `b x` be families of continuous bilinear
forms, continuous on a compact set `K`. Suppose that for every `x ∈ K` the diagonal of `a x` is
nonnegative, and the diagonal of `b x` is positive at every nonzero vector where that of `a x`
vanishes. Then for every sufficiently large `t` one positive constant `c` gives
`c ‖v‖² ≤ t a x v v + b x v v` for every `x ∈ K` and every `v`. Symmetry of the forms is not
needed. For a single pair of forms this is the case of Finsler's lemma where `a` is positive
semidefinite (P. Finsler, Comment. Math. Helv. 9 (1937)). -/
theorem _root_.IsCompact.eventually_exists_pos_forall_mul_norm_sq_le_mul_add
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set X} (hK : IsCompact K) {a b : X → E →L[ℝ] E →L[ℝ] ℝ}
    (ha : ContinuousOn a K) (hb : ContinuousOn b K) (ha₀ : ∀ x ∈ K, ∀ v, 0 ≤ a x v v)
    (hpos : ∀ x ∈ K, ∀ v, v ≠ 0 → a x v v = 0 → 0 < b x v v) :
    ∀ᶠ t in Filter.atTop, ∃ c > 0, ∀ x ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ t * a x v v + b x v v := by
  set S := K ×ˢ Metric.sphere (0 : E) 1
  have hdiag {f : X → E →L[ℝ] E →L[ℝ] ℝ} (hf : ContinuousOn f K) :
      ContinuousOn (fun p : X × E ↦ f p.1 p.2 p.2) S :=
    ((hf.comp continuousOn_fst fun _ (hp : _ ∈ S) ↦ hp.1).clm_apply
      continuousOn_snd).clm_apply continuousOn_snd
  -- For large `t` the diagonal of `t a x + b x` is positive on the unit sphere, uniformly in
  -- `x ∈ K`; rescaling gives positivity at every nonzero vector, and the uniform coercivity of
  -- the compact family `t a + b` gives the constant.
  filter_upwards [(hK.prod (isCompact_sphere (0 : E) 1)).eventually_forall_mul_add_pos
    (hdiag ha).lowerSemicontinuousOn (hdiag hb).lowerSemicontinuousOn (fun p hp ↦ ha₀ p.1 hp.1 p.2)
      fun p hp ↦
      hpos p.1 hp.1 p.2 (ne_zero_of_mem_sphere one_ne_zero ⟨p.2, hp.2⟩)] with t ht
  -- Instance search for `ContinuousAdd` on continuous bilinear maps exceeds its budget, so the
  -- instance is supplied from the topological additive group structure.
  have : ContinuousAdd (E →L[ℝ] E →L[ℝ] ℝ) :=
    @IsTopologicalAddGroup.toContinuousAdd _ _ _ ContinuousLinearMap.isTopologicalAddGroup
  obtain ⟨c, hc, hle⟩ := hK.exists_pos_forall_mul_norm_sq_le (b := fun x ↦ t • a x + b x)
    ((ha.const_smul t).add hb) fun x hx v hv ↦ by
      rw [ContinuousLinearMap.apply_self_eq_norm_sq_mul_apply_inv_norm_smul]
      exact mul_pos (by positivity) (by
        simpa only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
          using ht (x, ‖v‖⁻¹ • v) ⟨hx, by simp [norm_smul, hv]⟩)
  exact ⟨c, hc, fun x hx v ↦ by simpa using hle x hx v⟩

/-- On a finite-dimensional real normed space, a continuous bilinear form positive on
nonzero diagonal vectors has a bounded unit sublevel set. Symmetry is not needed. -/
theorem _root_.ContinuousLinearMap.isVonNBounded_setOf_lt_one_of_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (b : E →L[ℝ] E →L[ℝ] ℝ) (hb : ∀ v, v ≠ 0 → 0 < b v v) :
    Bornology.IsVonNBounded ℝ {v : E | b v v < 1} := by
  obtain ⟨c, hc, hbound⟩ := (isCompact_singleton (x := ())).exists_pos_forall_mul_norm_sq_le
    (b := fun _ ↦ b) continuousOn_const fun _ _ ↦ hb
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨Real.sqrt c⁻¹, fun v hv ↦ Real.le_sqrt_of_sq_le ?_⟩
  rw [inv_eq_one_div, le_div_iff₀ hc]
  linarith [hbound () rfl v, show b v v < 1 from hv]

/-- On a finite-dimensional Hausdorff topological vector space over a complete nontrivially normed
field `𝕜`, the diagonal `v ↦ B v v` of a bilinear map `B : E →ₗ[𝕜] E →ₗ[𝕜] F` is continuous. -/
theorem _root_.LinearMap.continuous_apply_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [FiniteDimensional 𝕜 E] [T2Space E]
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] (B : E →ₗ[𝕜] E →ₗ[𝕜] F) :
    Continuous fun v : E ↦ B v v := by
  -- Expand the first argument in a basis: `B v v = ∑ i, b.equivFun v i • B (b i) v`.
  let b := Module.finBasis 𝕜 E
  have hB (v : E) : B v v = ∑ i, b.equivFun v i • B (b i) v := by
    calc B v v = B (∑ i, b.equivFun v i • b i) v := by rw [b.sum_equivFun]
      _ = ∑ i, b.equivFun v i • B (b i) v := by
        simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [hB]
  exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
    (continuous_equivFun_basis b)).smul (B (b i)).continuous_of_finiteDimensional

/-- Scaling the two arguments of a continuous bilinear map `B : M →L[R] N →L[S] P` by natural
numbers `m` and `n` multiplies its value by `m * n`. -/
theorem _root_.ContinuousLinearMap.map_nsmul_nsmul {R S M N P : Type*}
    [Semiring R] [Semiring S] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    [Module R M] [Module S N] [Module R P] [Module S P] [SMulCommClass S R P]
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]
    [ContinuousConstSMul R P] [ContinuousAdd P] [TopologicalSpace (N →L[S] P)]
    (m n : ℕ) (B : M →L[R] N →L[S] P) (u : M) (v : N) :
    B (m • u) (n • v) = (m * n) • B u v := by
  rw [map_nsmul B, _root_.smul_apply, map_nsmul (B u), mul_nsmul']

end TauCeti

end
