/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.RingTheory.GradedAlgebra.AlgHom
public import TauCeti.RingTheory.KoszulComplex.Strand.Basic
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The strands of a graded Koszul complex as chain complexes

Let `A` be a commutative graded `R`-algebra with pieces `𝒜 i`, and let `ℓ : V → A` be an `R`-linear
map with values in `𝒜 e`. Let `i₀, i₁, …` be degrees with `iₐ₊₁ + e = iₐ`. The corresponding strand
of the Koszul complex `A ⊗ ⋀ V` is the chain complex

`⋯ → 𝒜 i₂ ⊗ ⋀² V → 𝒜 i₁ ⊗ ⋀¹ V → 𝒜 i₀ ⊗ ⋀⁰ V`.

The complex is defined for every sequence of degrees. Assume that `e` is right-regular, that is,
`i + e` determines `i`, and that the Koszul complex of `ℓ` is exact in homological degree `a + 1`.
Then the strand is exact in homological degree `a + 1` if its degrees satisfy the two relations
`iₐ₊₂ + e = iₐ₊₁` and `iₐ₊₁ + e = iₐ`.

If the degrees form a group, the strand of degree `d` has `iₐ = d - a • e`. The sequence of degrees
is a parameter, so that the terms can be written in the form that is convenient for a given grading,
such as `𝒜 (d - a) ⊗ ⋀ᵃ V` for a `ℤ`-grading and `e = 1`. An `ℕ`-grading is first extended by zero
to `ℤ`, and an `ℕˢ`-grading to `ℤˢ`, because for `e ≠ 0` no sequence in `ℕˢ` has `iₐ₊₁ + e = iₐ` for
all `a`.

## Main definitions

* `LinearMap.strandKoszulComplex ℓ hℓ i`: the strand with the degrees `i a`.
* `LinearMap.strandKoszulComplex.map`: the chain map between strands with the same degrees that is
  induced by a graded algebra map `A → B` and a linear map `V → W`, if they are compatible with
  `V → A` and `W → B`.

## Main results

* `LinearMap.strandKoszulComplex.exactAt_succ_iff`: exactness in positive homological degrees in
  terms of the components of the Koszul differential, for every sequence of degrees.
* `LinearMap.exactAt_strandKoszulComplex_succ`: if the degree `e` is right-regular, exactness in
  homological degree `a + 1` passes from the Koszul complex to a strand with `iₐ₊₂ + e = iₐ₊₁` and
  `iₐ₊₁ + e = iₐ`.

## Implementation notes

The interface follows that of the Koszul complex of a linear functional,
`TauCeti.koszulComplex`, in `TauCeti.RingTheory.KoszulComplex.Basic`: the chain complex with its
lemmas on terms and differentials, the criterion `TauCeti.koszulComplex.exactAt_succ_iff`, and the
chain map `TauCeti.koszulComplex.map` with its component, identity and composition lemmas. That
interface follows Mathlib pull requests by Nailin Guan, which are cited there.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u v w

namespace LinearMap

variable {R : Type u} {V : Type v} {A : Type w} {ι : Type*} [CommRing R] [AddCommGroup V]
  [Module R V] [CommRing A] [Algebra R A] [DecidableEq ι] (ℓ : V →ₗ[R] A) {e : ι}

section AddMonoid

variable [AddMonoid ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜] (hℓ : ∀ v, ℓ v ∈ 𝒜 e) (i : ℕ → ι)

/-- The strand `⋯ → 𝒜 i₂ ⊗ ⋀² V → 𝒜 i₁ ⊗ ⋀¹ V → 𝒜 i₀ ⊗ ⋀⁰ V` of the Koszul complex of a linear map
`ℓ : V → A` with values in `𝒜 e`. The differentials are the components of the Koszul differential,
and are restrictions of it if `iₐ₊₁ + e = iₐ`. The component from `iₐ₊₁` to a degree other
than `iₐ₊₁ + e` is zero. -/
-- The body is exposed so that the components of chain maps can be stated as linear maps between
-- these tensor products.
@[expose]
def strandKoszulComplex : ChainComplex (ModuleCat.{max u v w} R) ℕ :=
  ChainComplex.of (fun a ↦ ModuleCat.of R (𝒜 (i a) ⊗[R] ⋀[R]^a V))
    (fun a ↦ ModuleCat.ofHom (strandKoszulDifferential 𝒜 ℓ (i (a + 1)) (i a) a))
    fun a ↦ by
      rw [← ModuleCat.ofHom_comp,
        ℓ.strandKoszulDifferential_comp_strandKoszulDifferential hℓ, ModuleCat.ofHom_zero]

/-- The term in homological degree `a` is `𝒜 iₐ ⊗ ⋀ᵃ V`. -/
@[simp]
theorem strandKoszulComplex_X (a : ℕ) :
    (ℓ.strandKoszulComplex hℓ i).X a = ModuleCat.of R (𝒜 (i a) ⊗[R] ⋀[R]^a V) :=
  (rfl)

/-- The differentials of a strand are the components of the Koszul differential. -/
theorem strandKoszulComplex_d (a : ℕ) :
    (ℓ.strandKoszulComplex hℓ i).d (a + 1) a =
      ModuleCat.ofHom (strandKoszulDifferential 𝒜 ℓ (i (a + 1)) (i a) a) := by
  simp [strandKoszulComplex]

/-- The differentials of a strand are the components of the Koszul differential, elementwise. -/
@[simp]
theorem strandKoszulComplex_d_apply (a : ℕ) (x : 𝒜 (i (a + 1)) ⊗[R] ⋀[R]^(a + 1) V) :
    ((ℓ.strandKoszulComplex hℓ i).d (a + 1) a).hom x =
      strandKoszulDifferential 𝒜 ℓ (i (a + 1)) (i a) a x :=
  -- The linear map of `ModuleCat.ofHom f` is `f`, by `ModuleCat.hom_ofHom`, which holds by
  -- definition.
  congr($(ℓ.strandKoszulComplex_d hℓ i a).hom x)

/-- A strand is exact in homological degree `a + 1` exactly when the components
`𝒜 iₐ₊₂ ⊗ ⋀ᵃ⁺² V → 𝒜 iₐ₊₁ ⊗ ⋀ᵃ⁺¹ V → 𝒜 iₐ ⊗ ⋀ᵃ V` of the Koszul differential are exact. This
holds for every sequence of degrees. -/
theorem strandKoszulComplex.exactAt_succ_iff (a : ℕ) :
    (ℓ.strandKoszulComplex hℓ i).ExactAt (a + 1) ↔
      Function.Exact (strandKoszulDifferential 𝒜 ℓ (i (a + 2)) (i (a + 1)) (a + 1))
        (strandKoszulDifferential 𝒜 ℓ (i (a + 1)) (i a) a) := by
  rw [HomologicalComplex.exactAt_iff_range_eq_ker _ (i := a + 2) (k := a) (by simp) (by simp),
    strandKoszulComplex_d, strandKoszulComplex_d, exact_iff, eq_comm]
  -- The linear map of `ModuleCat.ofHom f` is `f`, by `ModuleCat.hom_ofHom`, and the terms are
  -- `ModuleCat.of` of tensor products, by `strandKoszulComplex_X`. Both hold by definition, and
  -- so does `a + 1 + 1 = a + 2`.
  rfl

namespace strandKoszulComplex

variable {V₁ V₂ : Type v} {A₁ A₂ : Type w} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂]
  [Module R V₂] [CommRing A₁] [Algebra R A₁] [CommRing A₂] [Algebra R A₂]
  {𝒜₁ : ι → Submodule R A₁} {𝒜₂ : ι → Submodule R A₂} [GradedAlgebra 𝒜₁] [GradedAlgebra 𝒜₂]
  {ℓ₁ : V₁ →ₗ[R] A₁} {ℓ₂ : V₂ →ₗ[R] A₂} {ℓ}

/-- The chain map between strands with the same degrees that is induced by a graded algebra map `α`
and a linear map `g` with `α ∘ ℓ = ℓ₁ ∘ g`. -/
def map (hℓ₁ : ∀ v, ℓ₁ v ∈ 𝒜₁ e) (α : 𝒜 →ₐᵍ[R] 𝒜₁) (g : V →ₗ[R] V₁)
    (h : α.toLinearMap ∘ₗ ℓ = ℓ₁ ∘ₗ g) :
    ℓ.strandKoszulComplex hℓ i ⟶ ℓ₁.strandKoszulComplex hℓ₁ i :=
  ChainComplex.ofHom (fun a ↦ ModuleCat.ofHom
    (TensorProduct.map (α.isHomogeneous_toLinearMap.restrict (i a)) (exteriorPower.map a g)))
    fun a ↦ by
      have hα : ∀ j, ∀ x ∈ 𝒜 j, α.toLinearMap x ∈ 𝒜₁ j :=
        fun _ _ hx ↦ by simpa using α.map_mem hx
      have hr (j : ι) :
          α.isHomogeneous_toLinearMap.restrict j = α.toLinearMap.restrict (hα j) := by
        ext; simp
      rw [strandKoszulComplex_d, strandKoszulComplex_d, hr, hr]
      -- The terms are `ModuleCat.of` of tensor products, by `strandKoszulComplex_X`, and the
      -- linear map of a composite is the composite, by `ModuleCat.hom_comp`. Both hold by
      -- definition.
      exact ModuleCat.hom_ext (LinearMap.ext (strandKoszulDifferential_map hα h _ _ a))

/-- In homological degree `a` the chain map is `α ⊗ ⋀ᵃ g`. -/
@[simp]
theorem map_f (hℓ₁ : ∀ v, ℓ₁ v ∈ 𝒜₁ e) (α : 𝒜 →ₐᵍ[R] 𝒜₁) (g : V →ₗ[R] V₁)
    (h : α.toLinearMap ∘ₗ ℓ = ℓ₁ ∘ₗ g) (a : ℕ) :
    (map hℓ i hℓ₁ α g h).f a =
      ModuleCat.ofHom (TensorProduct.map (α.isHomogeneous_toLinearMap.restrict (i a))
        (exteriorPower.map a g)) :=
  (rfl)

/-- In homological degree `a` the chain map is `α ⊗ ⋀ᵃ g`, elementwise. -/
theorem map_f_hom_apply (hℓ₁ : ∀ v, ℓ₁ v ∈ 𝒜₁ e) (α : 𝒜 →ₐᵍ[R] 𝒜₁) (g : V →ₗ[R] V₁)
    (h : α.toLinearMap ∘ₗ ℓ = ℓ₁ ∘ₗ g) (a : ℕ) (x : 𝒜 (i a) ⊗[R] ⋀[R]^a V) :
    ((map hℓ i hℓ₁ α g h).f a).hom x =
      TensorProduct.map (α.isHomogeneous_toLinearMap.restrict (i a)) (exteriorPower.map a g) x :=
  -- The linear map of `ModuleCat.ofHom f` is `f`, by `ModuleCat.hom_ofHom`, which holds by
  -- definition.
  congr($(map_f hℓ i hℓ₁ α g h a).hom x)

/-- The identity maps of `A` and `V` induce the identity of the strand. -/
@[simp]
theorem map_id : map hℓ i hℓ (GradedAlgHom.id R 𝒜) LinearMap.id (by simp) =
    𝟙 (ℓ.strandKoszulComplex hℓ i) := by
  ext a : 1
  have h : (GradedAlgHom.id R 𝒜).isHomogeneous_toLinearMap.restrict (i a) = LinearMap.id := by
    ext; simp
  rw [map_f, h, exteriorPower.map_id, HomologicalComplex.id_f,
    TensorProduct.map_id]
  -- By `strandKoszulComplex_X`, which holds by definition, the term in degree `a` is
  -- `ModuleCat.of R (𝒜 (i a) ⊗[R] ⋀[R]^a V)`.
  exact ModuleCat.ofHom_id

/-- Composites of graded algebra maps and linear maps induce the composite chain map. -/
@[reassoc]
theorem map_comp (hℓ₁ : ∀ v, ℓ₁ v ∈ 𝒜₁ e) (hℓ₂ : ∀ v, ℓ₂ v ∈ 𝒜₂ e) (α : 𝒜 →ₐᵍ[R] 𝒜₁)
    (g : V →ₗ[R] V₁) (h : α.toLinearMap ∘ₗ ℓ = ℓ₁ ∘ₗ g) (β : 𝒜₁ →ₐᵍ[R] 𝒜₂) (g' : V₁ →ₗ[R] V₂)
    (h' : β.toLinearMap ∘ₗ ℓ₁ = ℓ₂ ∘ₗ g') :
    map hℓ i hℓ₂ (β.comp α) (g' ∘ₗ g)
        (by rw [GradedAlgHom.comp_toAlgHom, AlgHom.comp_toLinearMap, LinearMap.comp_assoc, h,
          ← LinearMap.comp_assoc, h', LinearMap.comp_assoc]) =
      map hℓ i hℓ₁ α g h ≫ map hℓ₁ i hℓ₂ β g' h' := by
  ext a : 1
  have hαβ : (β.comp α).isHomogeneous_toLinearMap.restrict (i a) =
      β.isHomogeneous_toLinearMap.restrict (i a) ∘ₗ α.isHomogeneous_toLinearMap.restrict (i a) := by
    ext; simp
  rw [HomologicalComplex.comp_f, map_f, map_f, map_f, hαβ,
    exteriorPower.map_comp, TensorProduct.map_comp]
  -- The terms are `ModuleCat.of` of tensor products, by `strandKoszulComplex_X`, which holds by
  -- definition.
  exact ModuleCat.ofHom_comp (R := R) (M := 𝒜 (i a) ⊗[R] ⋀[R]^a V) (N := 𝒜₁ (i a) ⊗[R] ⋀[R]^a V₁)
    (O := 𝒜₂ (i a) ⊗[R] ⋀[R]^a V₂) _ _

end strandKoszulComplex

end AddMonoid

/-- **Exactness in positive homological degrees passes to the strands.** Suppose that `ℓ` has values
in `𝒜 e` for a right-regular degree `e`, and that the Koszul complex of `ℓ` is exact in homological
degree `a + 1`. Then a strand whose degrees satisfy `iₐ₊₂ + e = iₐ₊₁` and `iₐ₊₁ + e = iₐ` is exact
in homological degree `a + 1`. -/
theorem exactAt_strandKoszulComplex_succ [AddMonoid ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜]
    (hℓ : ∀ v, ℓ v ∈ 𝒜 e) (he : IsAddRightRegular e) (i : ℕ → ι) {a : ℕ}
    (h₁ : i (a + 2) + e = i (a + 1)) (h₀ : i (a + 1) + e = i a)
    (h : Function.Exact (ℓ.baseChangeKoszulDifferential (a + 1))
      (ℓ.baseChangeKoszulDifferential a)) :
    (ℓ.strandKoszulComplex hℓ i).ExactAt (a + 1) :=
  (strandKoszulComplex.exactAt_succ_iff ℓ hℓ i a).2
    (ℓ.exact_strandKoszulDifferential hℓ he h₁ h₀ h)

end LinearMap
