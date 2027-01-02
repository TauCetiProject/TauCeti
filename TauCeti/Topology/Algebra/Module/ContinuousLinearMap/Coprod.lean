/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import TauCeti.LinearAlgebra.Prod

/-!
# Coproducts of continuous linear maps and their surjectivity

For continuous linear maps `f₁ : M₁ →L[R] M` and `f₂ : M₂ →L[R] M`, the coproduct
`f₁.coprod f₂ : M₁ × M₂ →L[R] M`, `(x, y) ↦ f₁ x + f₂ y`, is surjective if and only if the ranges
of `f₁` and `f₂` span `M` (`f₁.range ⊔ f₂.range = ⊤`). Over a ring, when `M₂` is an additive
commutative group and `M` is a topological additive group, the same subspace-sum condition
characterizes surjectivity of `f₁.coprod (-f₂)`, `(x, y) ↦ f₁ x - f₂ y`, which is the linear
transversality condition for two maps with a common target. Extending a map by the zero map on a
second factor only sees the first component (`ContinuousLinearMap.coprod_zero_right`), so a right
inverse `g` of `f` pads to the right inverse `x ↦ (g x, 0)` of the extended map
(`ContinuousLinearMap.coprod_zero_comp_prod_zero`), and conversely the first component of a
right inverse of the extended map is a right inverse of `f`
(`ContinuousLinearMap.coprod_zero_comp`). Since the first projection is surjective, the
extended map vanishes only when `f` does (`ContinuousLinearMap.comp_fst_eq_zero_iff`). Like
addition (Mathlib's `ContinuousLinearMap.coprod_add`), subtraction of coproducts is componentwise
(`ContinuousLinearMap.coprod_sub`).

If the range of `f₂` lies in that of `f₁`, a continuous projection `P` of `M₁` onto the kernel of
`f₁` gives a complement of the kernel of `f₁.coprod f₂`, namely the kernel of `(x, y) ↦ (P x, y)`
(`ContinuousLinearMap.isCompl_ker_coprod_ker_prodMap`).

## Main results

* `ContinuousLinearMap.surjective_coprod_iff`: `Function.Surjective (f₁.coprod f₂)` is equivalent
  to `f₁.range ⊔ f₂.range = ⊤`.
* `ContinuousLinearMap.surjective_coprod_neg_iff`: `Function.Surjective (f₁.coprod (-f₂))` is
  equivalent to `f₁.range ⊔ f₂.range = ⊤`.
* `ContinuousLinearMap.coprod_zero_right`: `f.coprod 0 = f.comp (fst R M₁ M₂)`.
* `ContinuousLinearMap.coprod_zero_comp`: `(f.coprod 0).comp Q = f.comp ((fst R M₁ M₂).comp Q)`.
* `ContinuousLinearMap.coprod_zero_comp_prod_zero`: `(f.coprod 0).comp (g.prod 0) = f.comp g`.
* `ContinuousLinearMap.mem_ker_coprod_zero_iff`: `(x, y)` lies in the kernel of `f.coprod 0`
  exactly when `x` lies in the kernel of `f`.
* `ContinuousLinearMap.ker_coprod_zero_eq_bot`: `f.coprod 0` is injective when `f` is and the
  second factor is trivial.
* `ContinuousLinearMap.prod_comp_fst_comp_eq_id_of_coprod_zero`,
  `ContinuousLinearMap.fst_comp_comp_prod_eq_id_of_coprod_zero`: the first component of a right
  (left) inverse of `(f.coprod 0).prod (l.comp (fst R M₁ M₂))` is a right (left) inverse of
  `f.prod l`.
* `ContinuousLinearMap.comp_fst_eq_zero_iff`: a map vanishes once its pullback along the first
  projection does, `f.comp (fst R M₁ M₂) = 0 ↔ f = 0`.
* `ContinuousLinearMap.coprod_sub`: `(f₁ - g₁).coprod (f₂ - g₂) = f₁.coprod f₂ - g₁.coprod g₂`.
* `ContinuousLinearMap.isCompl_ker_coprod_ker_prodMap`: the kernels of `f₁.coprod f₂` and of
  `P.prodMap (id R M₂)` are complementary.
-/

public section

namespace ContinuousLinearMap

section Semiring

variable {R M M₁ M₂ : Type*} [Semiring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommMonoid M] [Module R M] [ContinuousAdd M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- The coproduct `(x, y) ↦ f₁ x + f₂ y` of two continuous linear maps is surjective if and only
if their ranges together span the codomain. -/
theorem surjective_coprod_iff (f₁ : M₁ →L[R] M) (f₂ : M₂ →L[R] M) :
    Function.Surjective (f₁.coprod f₂) ↔ f₁.range ⊔ f₂.range = ⊤ := by
  rw [← coe_coe, coe_coprod]
  exact LinearMap.surjective_coprod_iff _ _

/-- The coproduct of `f` with the zero map on a second factor is `f` composed with the first
projection. -/
theorem coprod_zero_right (f : M₁ →L[R] M) :
    f.coprod (0 : M₂ →L[R] M) = f.comp (fst R M₁ M₂) := by
  ext <;> simp

/-- Precomposing the coproduct of `f` with the zero map by `Q` gives `f` precomposed by the first
component of `Q`. In particular a right inverse `Q` of `f.coprod 0` gives the right inverse
`x ↦ (Q x).1` of `f`. -/
theorem coprod_zero_comp {N : Type*} [TopologicalSpace N] [AddCommMonoid N] [Module R N]
    (f : M₁ →L[R] M) (Q : N →L[R] M₁ × M₂) :
    (f.coprod (0 : M₂ →L[R] M)).comp Q = f.comp ((fst R M₁ M₂).comp Q) := by
  rw [coprod_zero_right, comp_assoc]

/-- Precomposing the coproduct of `f` with the zero map by `x ↦ (g x, 0)` gives `f ∘ g`. In
particular a right inverse `g` of `f` gives the right inverse `x ↦ (g x, 0)` of `f.coprod 0`. -/
theorem coprod_zero_comp_prod_zero {N : Type*} [TopologicalSpace N] [AddCommMonoid N]
    [Module R N] (f : M₁ →L[R] M) (g : N →L[R] M₁) :
    (f.coprod (0 : M₂ →L[R] M)).comp (g.prod 0) = f.comp g := by
  rw [coprod_zero_comp, fst_comp_prod]

/-- A pair `(x, y)` lies in the kernel of the coproduct of `f` with the zero map on a second factor
exactly when `x` lies in the kernel of `f`. -/
theorem mem_ker_coprod_zero_iff {f : M₁ →L[R] M} {x : M₁} {y : M₂} :
    (x, y) ∈ (f.coprod (0 : M₂ →L[R] M)).ker ↔ x ∈ f.ker := by
  simp [coprod_zero_right]

/-- The kernel of the coproduct of an injective map `f` with the zero map on a trivial second
factor is trivial. -/
theorem ker_coprod_zero_eq_bot [Subsingleton M₂] {f : M₁ →L[R] M} (hf : f.ker = ⊥) :
    (f.coprod (0 : M₂ →L[R] M)).ker = ⊥ :=
  LinearMap.ker_eq_bot'.2 fun x hx ↦ Prod.ext
    (LinearMap.ker_eq_bot'.1 hf x.1 ((mem_ker_coprod_zero_iff (y := x.2)).1 hx))
    (Subsingleton.elim _ _)

/-- If `I` is a right inverse of `(x, y) ↦ (f x, l x)` extended by the zero map on a second
factor, then its first component `fst ∘ I` is a right inverse of `x ↦ (f x, l x)`. -/
theorem prod_comp_fst_comp_eq_id_of_coprod_zero {Z : Type*} [TopologicalSpace Z]
    [AddCommMonoid Z] [Module R Z] {f : M₁ →L[R] M} {l : M₁ →L[R] Z} {I : M × Z →L[R] M₁ × M₂}
    (h : ((f.coprod (0 : M₂ →L[R] M)).prod (l.comp (fst R M₁ M₂))).comp I =
      ContinuousLinearMap.id R (M × Z)) :
    (f.prod l).comp ((fst R M₁ M₂).comp I) = ContinuousLinearMap.id R (M × Z) := by
  rw [← h]
  ext x <;> simp

/-- If `I` is a left inverse of `(x, y) ↦ (f x, l x)` extended by the zero map on a second
factor, then its first component `fst ∘ I` is a left inverse of `x ↦ (f x, l x)`. -/
theorem fst_comp_comp_prod_eq_id_of_coprod_zero {Z : Type*} [TopologicalSpace Z]
    [AddCommMonoid Z] [Module R Z] {f : M₁ →L[R] M} {l : M₁ →L[R] Z} {I : M × Z →L[R] M₁ × M₂}
    (h : I.comp ((f.coprod (0 : M₂ →L[R] M)).prod (l.comp (fst R M₁ M₂))) =
      ContinuousLinearMap.id R (M₁ × M₂)) :
    ((fst R M₁ M₂).comp I).comp (f.prod l) = ContinuousLinearMap.id R M₁ := by
  ext x
  simpa using congrArg Prod.fst (DFunLike.congr_fun h (x, 0))

/-- The kernel of the composite stabilized by `(g ∘L D₁).coprod D₂` consists of triples
`(x, (l₁, l₂))` for which `(f x + D₁ l₁, l₂)` lies in the kernel of `g.coprod D₂`. -/
theorem mem_ker_coprod_comp_iff {F Λ : Type*}
    [TopologicalSpace F] [AddCommMonoid F] [Module R F]
    [TopologicalSpace Λ] [AddCommMonoid Λ] [Module R Λ]
    {f : M₁ →L[R] F} {g : F →L[R] M} {D₁ : Λ →L[R] F} {D₂ : M₂ →L[R] M}
    {x : M₁} {l₁ : Λ} {l₂ : M₂} :
    (x, (l₁, l₂)) ∈ ((g ∘L f).coprod ((g ∘L D₁).coprod D₂)).ker ↔
      g (f x + D₁ l₁) + D₂ l₂ = 0 := by
  simp [map_add, add_assoc]

end Semiring

section Fst

variable {R M M₁ M₂ : Type*} [Semiring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- A continuous linear map vanishes exactly when its pullback along the first projection
`M₁ × M₂ → M₁` does. -/
@[simp]
theorem comp_fst_eq_zero_iff {f : M₁ →L[R] M} : f.comp (fst R M₁ M₂) = 0 ↔ f = 0 := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ by rw [hf, zero_comp]⟩
  rw [← f.comp_id, ← fst_comp_inl (R := R) (M₂ := M₂), ← comp_assoc, hf, zero_comp]

end Fst

section Ring

variable {R M M₁ M₂ : Type*} [Ring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [AddCommMonoid M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The difference coproduct `(x, y) ↦ f₁ x - f₂ y` of two continuous linear maps is surjective if
and only if their ranges together span the codomain. -/
theorem surjective_coprod_neg_iff (f₁ : M₁ →L[R] M) (f₂ : M₂ →L[R] M) :
    Function.Surjective (f₁.coprod (-f₂)) ↔ f₁.range ⊔ f₂.range = ⊤ := by
  rw [← coe_coe, coe_coprod, toLinearMap_neg]
  exact LinearMap.surjective_coprod_neg_iff _ _

end Ring

section Sub

variable {R M M₁ M₂ : Type*} [Ring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommGroup M] [Module R M] [IsTopologicalAddGroup M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The coproduct of differences is the difference of the coproducts. -/
@[simp]
theorem coprod_sub (f₁ g₁ : M₁ →L[R] M) (f₂ g₂ : M₂ →L[R] M) :
    (f₁ - g₁).coprod (f₂ - g₂) = f₁.coprod f₂ - g₁.coprod g₂ := by
  ext <;> simp

end Sub

section IsCompl

variable {R M M₁ M₂ : Type*} [Ring R]
  [TopologicalSpace M] [TopologicalSpace M₁] [TopologicalSpace M₂]
  [AddCommGroup M] [Module R M] [ContinuousAdd M]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- **A complement of the kernel of a coproduct.** Let the range of `f₂` lie in that of `f₁`, for
instance because `f₁` is surjective, and let `P` be a projection onto the kernel of `f₁`. Then the
kernel of `(x, y) ↦ (P x, y)` is complementary to that of `(x, y) ↦ f₁ x + f₂ y`. -/
theorem isCompl_ker_coprod_ker_prodMap {f₁ : M₁ →L[R] M} {f₂ : M₂ →L[R] M}
    (h : f₂.range ≤ f₁.range) (P : M₁ →L[R] f₁.ker) (hP : ∀ y : f₁.ker, P y = y) :
    IsCompl (f₁.coprod f₂).ker (P.prodMap (ContinuousLinearMap.id R M₂)).ker := by
  refine ⟨Submodule.disjoint_def.2 ?_, Submodule.codisjoint_iff_exists_add_eq.2 ?_⟩
  · rintro ⟨x, y⟩ h₁ h₂
    obtain ⟨hx, rfl⟩ : P x = 0 ∧ y = 0 := by simpa using h₂
    have hf : x ∈ f₁.ker := by simpa using h₁
    have h := hP ⟨x, hf⟩
    rw [hx] at h
    simpa using (congrArg Subtype.val h).symm
  · rintro ⟨x, y⟩
    obtain ⟨v, hv⟩ := LinearMap.mem_range.1 (h (LinearMap.mem_range_self _ y))
    simp only [ContinuousLinearMap.coe_coe] at hv
    -- Move `x + v` in the kernel of `f₁` so that it is killed by `P`.
    refine ⟨(x - (x + v - P (x + v)), y), (x + v - P (x + v), 0), ?_, ?_, by simp⟩
    · simp [hv]
    · simp [hP]

end IsCompl

end ContinuousLinearMap
