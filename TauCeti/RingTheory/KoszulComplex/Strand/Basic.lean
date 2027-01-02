/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.RingTheory.KoszulComplex.BaseChange
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.LinearAlgebra.TensorProduct.Decomposition

/-!
# Strands of a graded Koszul complex

Let `A` be a commutative graded `R`-algebra with pieces `𝒜 i`, and let `ℓ : V → A` be an `R`-linear
map with values in `𝒜 e`. If `e` is right-regular, that is, if `i + e` determines `i`, the Koszul
complex `A ⊗ ⋀ V` of `ℓ` is the direct sum of the strands

`⋯ → 𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 (i + e) ⊗ ⋀ᵃ V → 𝒜 (i + 2e) ⊗ ⋀ᵃ⁻¹ V → ⋯`.

The differential `𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 j ⊗ ⋀ᵃ V` is the component of the differential of the whole
complex from degree `i` to degree `j`. This definition and its naturality only need a decomposition
of `A` as a direct sum of submodules `𝒜 i`, and no condition on `ℓ`. The other results assume that
`A` is a graded algebra, with degrees in any additive monoid. If `ℓ` has values in `𝒜 e`, the
component is the restriction of the differential of the whole complex for `i + e = j`, and zero
otherwise. If moreover `e` is right-regular, the projection onto each strand commutes with the
differential, so exactness passes to the strands.

## Main definitions

* `LinearMap.strandKoszulDifferential 𝒜 ℓ i j a`: the component
  `𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 j ⊗ ⋀ᵃ V` of the Koszul differential.

## Main results

Except for naturality, `A` is a graded algebra and `ℓ` has values in `𝒜 e`.

* `LinearMap.rTensor_subtype_strandKoszulDifferential`: if `i + e = j`, the inclusions of the pieces
  commute with the differentials.
* `LinearMap.strandKoszulDifferential_eq_zero`: the component to a degree `j ≠ i + e` is zero.
* `LinearMap.strandKoszulDifferential_comp_strandKoszulDifferential`: consecutive components
  compose to zero, for all degrees, so a strand is a complex.
* `LinearMap.strandKoszulDifferential_map`: naturality in the algebra and the module, for
  algebra maps that preserve the pieces of two decompositions, and all pairs of degrees.
* `LinearMap.rTensor_homogeneousProj_baseChangeKoszulDifferential_eq_zero`: if no degree `i`
  satisfies `i + e = j`, no boundary has a component in degree `j`.
* `LinearMap.mem_range_strandKoszulDifferential_iff`: if `e` is right-regular and `i + e = j`, an
  element of `𝒜 j ⊗ ⋀ᵃ V` is a boundary in the strand exactly when it is one in the Koszul complex.
* `LinearMap.exact_strandKoszulDifferential`: if `e` is right-regular, `i + e = j` and `j + e = l`,
  exactness of the Koszul complex in degree `a + 1` gives exactness of the strand at
  `𝒜 j ⊗ ⋀ᵃ⁺¹ V`.
* `LinearMap.strandKoszulDifferential_injective`: if `i + e = j` and no degree `i'` satisfies
  `i' + e = i`, exactness of the Koszul complex in degree `a + 1` gives injectivity of the component
  `𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 j ⊗ ⋀ᵃ V`.

The construction and the statements on exactness generalize those for the symmetric algebra in
`TauCeti.RingTheory.KoszulComplex.SymmetricPower`, where they are applied to `V → Sym V`.
-/

public section

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LinearMap

variable {R V A ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [CommRing A] [Algebra R A]
  [DecidableEq ι]

section Decomposition

variable (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜]

/-- The component `𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 j ⊗ ⋀ᵃ V` of the Koszul differential of `ℓ : V → A`, for a
decomposition of `A` as a direct sum of submodules `𝒜 i`. If `A` is a graded algebra, `ℓ` has values
in `𝒜 e` and `i + e = j`, it is the restriction of the differential, by
`LinearMap.rTensor_subtype_strandKoszulDifferential`. -/
def strandKoszulDifferential (ℓ : V →ₗ[R] A) (i j : ι) (a : ℕ) :
    𝒜 i ⊗[R] ⋀[R]^(a + 1) V →ₗ[R] 𝒜 j ⊗[R] ⋀[R]^a V :=
  (homogeneousProj 𝒜 j).rTensor _ ∘ₗ (ℓ.baseChangeKoszulDifferential a).restrictScalars R ∘ₗ
    (𝒜 i).subtype.rTensor _

/-- For all indices `i` and `j`, the component of the Koszul differential from `𝒜 i` to `𝒜 j` is the
inclusion of `𝒜 i`, followed by the Koszul differential and the projection to `𝒜 j`. -/
theorem strandKoszulDifferential_def (ℓ : V →ₗ[R] A) (i j : ι) (a : ℕ) :
    strandKoszulDifferential 𝒜 ℓ i j a = (homogeneousProj 𝒜 j).rTensor _ ∘ₗ
      (ℓ.baseChangeKoszulDifferential a).restrictScalars R ∘ₗ (𝒜 i).subtype.rTensor _ :=
  (rfl)

variable {𝒜} in
/-- **Naturality of the strands.** Let `𝒜 i` and `ℬ i` be decompositions of `A` and `B` into
submodules. Let `α : A → B` be an algebra map with `α (𝒜 i) ⊆ ℬ i` for all `i`, and `g : V → W` a
linear map with `α ∘ ℓ = ℓ' ∘ g`. The maps `α ⊗ ⋀ g` commute with the components of the
differentials of `ℓ` and `ℓ'`, for all indices `i` and `j`. -/
theorem strandKoszulDifferential_map {W B : Type*} [AddCommGroup W] [Module R W] [CommRing B]
    [Algebra R B] {ℬ : ι → Submodule R B} [DirectSum.Decomposition ℬ] {ℓ : V →ₗ[R] A}
    {ℓ' : W →ₗ[R] B} {α : A →ₐ[R] B} (hα : ∀ i, ∀ x ∈ 𝒜 i, α.toLinearMap x ∈ ℬ i) {g : V →ₗ[R] W}
    (h : α.toLinearMap ∘ₗ ℓ = ℓ' ∘ₗ g) (i j : ι) (a : ℕ) (x : 𝒜 i ⊗[R] ⋀[R]^(a + 1) V) :
    strandKoszulDifferential ℬ ℓ' i j a
        (TensorProduct.map (α.toLinearMap.restrict (hα i)) (exteriorPower.map (a + 1) g) x) =
      TensorProduct.map (α.toLinearMap.restrict (hα j)) (exteriorPower.map a g)
        (strandKoszulDifferential 𝒜 ℓ i j a x) := by
  have hp : homogeneousProj ℬ j ∘ₗ α.toLinearMap =
      α.toLinearMap.restrict (hα j) ∘ₗ homogeneousProj 𝒜 j :=
    LinearMap.ext fun x ↦ Subtype.ext <| by
      simp [TauCeti.DirectSum.map_decompose_restrict ℬ 𝒜 α.toLinearMap hα]
  simp only [strandKoszulDifferential_def, comp_apply, restrictScalars_apply]
  rw [rTensor_map, subtype_comp_restrict, domRestrict, ← map_rTensor,
    baseChangeKoszulDifferential_map h, rTensor_map, hp, map_rTensor]

end Decomposition

section GradedAlgebra

variable [AddMonoid ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜] (ℓ : V →ₗ[R] A) {e : ι}

/-- If `ℓ` has values in `𝒜 e` and `i + e = j`, the differential of a strand on
`s ⊗ v₀ ∧ ⋯ ∧ vₐ` is `∑ₜ (-1) ^ t s ℓ(vₜ) ⊗ v₀ ∧ ⋯ ∧ v̂ₜ ∧ ⋯ ∧ vₐ`. -/
theorem strandKoszulDifferential_tmul_ιMulti (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j : ι} (hij : i + e = j)
    (a : ℕ) (s : 𝒜 i) (v : Fin (a + 1) → V) :
    strandKoszulDifferential 𝒜 ℓ i j a (s ⊗ₜ exteriorPower.ιMulti R (a + 1) v) =
      ∑ t : Fin (a + 1), (-1 : ℤ) ^ (t : ℕ) •
        (⟨s * ℓ (v t), hij ▸ SetLike.mul_mem_graded s.property (hℓ (v t))⟩ : 𝒜 j) ⊗ₜ
          exteriorPower.ιMulti R a (t.removeNth v) := by
  have h (t : Fin (a + 1)) : (s * ℓ (v t) : A) ∈ 𝒜 j :=
    hij ▸ SetLike.mul_mem_graded s.property (hℓ (v t))
  simp [strandKoszulDifferential_def, baseChangeKoszulDifferential_tmul_ιMulti,
    homogeneousProj_apply_of_mem 𝒜 (h _), -homogeneousProj_apply]

/-- If `ℓ` has values in `𝒜 e` and `i + e = j`, the inclusions of `𝒜 i` and `𝒜 j` in `A` commute
with the differentials of the strand and of the Koszul complex. -/
theorem rTensor_subtype_strandKoszulDifferential (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j : ι}
    (hij : i + e = j) (a : ℕ) (x : 𝒜 i ⊗[R] ⋀[R]^(a + 1) V) :
    (𝒜 j).subtype.rTensor _ (strandKoszulDifferential 𝒜 ℓ i j a x) =
      ℓ.baseChangeKoszulDifferential a ((𝒜 i).subtype.rTensor _ x) := by
  induction x using TensorProduct.inductionOn_tmul_ιMulti with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s v =>
    simp [ℓ.strandKoszulDifferential_tmul_ιMulti hℓ hij, baseChangeKoszulDifferential_tmul_ιMulti]

/-- If `ℓ` has values in `𝒜 e`, the component of the Koszul differential from degree `i` to a degree
`j ≠ i + e` is zero. -/
theorem strandKoszulDifferential_eq_zero (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j : ι} (hij : i + e ≠ j)
    (a : ℕ) : strandKoszulDifferential 𝒜 ℓ i j a = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn_tmul_ιMulti with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul s v =>
    have h (t : Fin (a + 1)) : homogeneousProj 𝒜 j (s * ℓ (v t)) = 0 :=
      homogeneousProj_apply_of_mem_ne 𝒜 (SetLike.mul_mem_graded s.property (hℓ (v t))) hij
    simp [strandKoszulDifferential_def, baseChangeKoszulDifferential_tmul_ιMulti, h,
      -homogeneousProj_apply]

/-- If `ℓ` has values in one degree, the components of the Koszul differential from degree `i` to
degree `j` and from degree `j` to degree `l` compose to zero. -/
theorem strandKoszulDifferential_comp_strandKoszulDifferential (hℓ : ∀ v, ℓ v ∈ 𝒜 e) (i j l : ι)
    (a : ℕ) :
    strandKoszulDifferential 𝒜 ℓ j l a ∘ₗ strandKoszulDifferential 𝒜 ℓ i j (a + 1) = 0 := by
  by_cases hij : i + e = j
  swap
  · rw [ℓ.strandKoszulDifferential_eq_zero hℓ hij, comp_zero]
  by_cases hjl : j + e = l
  swap
  · rw [ℓ.strandKoszulDifferential_eq_zero hℓ hjl, zero_comp]
  refine LinearMap.ext fun x ↦ DirectSum.subtype_rTensor_injective 𝒜 _ l ?_
  rw [comp_apply, ℓ.rTensor_subtype_strandKoszulDifferential hℓ hjl,
    ℓ.rTensor_subtype_strandKoszulDifferential hℓ hij,
    baseChangeKoszulDifferential_baseChangeKoszulDifferential, LinearMap.zero_apply, map_zero]

/-- If `ℓ` has values in `𝒜 e` and no degree `i` satisfies `i + e = j`, then no boundary of the
Koszul complex has a component in degree `j`. -/
theorem rTensor_homogeneousProj_baseChangeKoszulDifferential_eq_zero (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {j : ι}
    (hj : ∀ i, i + e ≠ j) (a : ℕ) (x : A ⊗[R] ⋀[R]^(a + 1) V) :
    (homogeneousProj 𝒜 j).rTensor _ (ℓ.baseChangeKoszulDifferential a x) = 0 := by
  refine DirectSum.subtype_rTensor_injective 𝒜 _ j ?_
  rw [DirectSum.rTensor_subtype_rTensor_homogeneousProj 𝒜 (GradedAlgebra.proj_apply 𝒜 j),
    ℓ.rTensor_proj_baseChangeKoszulDifferential_eq_zero hℓ hj, map_zero]

/-- If `ℓ` has values in `𝒜 e` for a right-regular degree `e` and `i + e = j`, the projections of
`A` to `𝒜 i` and `𝒜 j` commute with the differentials of the Koszul complex and of the strand. -/
theorem strandKoszulDifferential_rTensor_homogeneousProj (hℓ : ∀ v, ℓ v ∈ 𝒜 e)
    (he : IsAddRightRegular e) {i j : ι} (hij : i + e = j) (a : ℕ) (x : A ⊗[R] ⋀[R]^(a + 1) V) :
    strandKoszulDifferential 𝒜 ℓ i j a ((homogeneousProj 𝒜 i).rTensor _ x) =
      (homogeneousProj 𝒜 j).rTensor _ (ℓ.baseChangeKoszulDifferential a x) := by
  refine DirectSum.subtype_rTensor_injective 𝒜 _ j ?_
  rw [ℓ.rTensor_subtype_strandKoszulDifferential hℓ hij,
    DirectSum.rTensor_subtype_rTensor_homogeneousProj 𝒜 (GradedAlgebra.proj_apply 𝒜 i),
    DirectSum.rTensor_subtype_rTensor_homogeneousProj 𝒜 (GradedAlgebra.proj_apply 𝒜 j), ← hij,
    ℓ.rTensor_proj_baseChangeKoszulDifferential hℓ he]

/-- If `ℓ` has values in `𝒜 e` for a right-regular degree `e` and `i + e = j`, an element of
`𝒜 j ⊗ ⋀ᵃ V` is a boundary of the strand if and only if it is a boundary of the whole Koszul
complex. -/
theorem mem_range_strandKoszulDifferential_iff (hℓ : ∀ v, ℓ v ∈ 𝒜 e) (he : IsAddRightRegular e)
    {i j : ι} (hij : i + e = j) {a : ℕ} {x : 𝒜 j ⊗[R] ⋀[R]^a V} :
    x ∈ range (strandKoszulDifferential 𝒜 ℓ i j a) ↔
      (𝒜 j).subtype.rTensor _ x ∈ range (ℓ.baseChangeKoszulDifferential a) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (ℓ.rTensor_subtype_strandKoszulDifferential hℓ hij a y).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨(homogeneousProj 𝒜 i).rTensor _ y, ?_⟩
    rw [ℓ.strandKoszulDifferential_rTensor_homogeneousProj hℓ he hij, hy,
      DirectSum.rTensor_homogeneousProj_rTensor_subtype]

/-- **Exactness of the strands.** If `ℓ` has values in `𝒜 e` for a right-regular degree `e`,
`i + e = j` and `j + e = l`, exactness of the Koszul complex of `ℓ` in degree `a + 1` implies
exactness of the strand `𝒜 i ⊗ ⋀ᵃ⁺² V → 𝒜 j ⊗ ⋀ᵃ⁺¹ V → 𝒜 l ⊗ ⋀ᵃ V` in that degree. -/
theorem exact_strandKoszulDifferential (hℓ : ∀ v, ℓ v ∈ 𝒜 e) (he : IsAddRightRegular e)
    {i j l : ι} (hij : i + e = j) (hjl : j + e = l) {a : ℕ}
    (hex : Function.Exact (ℓ.baseChangeKoszulDifferential (a + 1))
      (ℓ.baseChangeKoszulDifferential a)) :
    Function.Exact (strandKoszulDifferential 𝒜 ℓ i j (a + 1))
      (strandKoszulDifferential 𝒜 ℓ j l a) := by
  refine exact_iff.2 (Submodule.ext fun x ↦ ?_)
  rw [ℓ.mem_range_strandKoszulDifferential_iff hℓ he hij, ← exact_iff.1 hex, mem_ker, mem_ker,
    ← ℓ.rTensor_subtype_strandKoszulDifferential hℓ hjl,
    map_eq_zero_iff _ (DirectSum.subtype_rTensor_injective 𝒜 _ l)]

/-- **Injectivity at the start of a strand.** Suppose that `ℓ` has values in `𝒜 e`, that
`i + e = j`, and that no degree `i'` satisfies `i' + e = i`, so that the strand starts with `𝒜 i`.
If the Koszul complex of `ℓ` is exact in degree `a + 1`, the first differential
`𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 j ⊗ ⋀ᵃ V` of the strand is injective. -/
theorem strandKoszulDifferential_injective (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j : ι} (hij : i + e = j)
    (hi : ∀ i', i' + e ≠ i) {a : ℕ} (hex : Function.Exact (ℓ.baseChangeKoszulDifferential (a + 1))
      (ℓ.baseChangeKoszulDifferential a)) :
    Function.Injective (strandKoszulDifferential 𝒜 ℓ i j a) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  obtain ⟨x, hx⟩ := (hex _).1 <| by
    rw [← ℓ.rTensor_subtype_strandKoszulDifferential hℓ hij, hy, map_zero]
  have h := ℓ.rTensor_homogeneousProj_baseChangeKoszulDifferential_eq_zero hℓ hi (a + 1) x
  rwa [hx, DirectSum.rTensor_homogeneousProj_rTensor_subtype] at h

end GradedAlgebra

end LinearMap
