/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.TensorKer
public import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

import TauCeti.LinearAlgebra.Exact

/-!
# Cohomology and base change from the closed fibres

Let `R` be a commutative ring and `f : M →ₗ[R] N` a linear map from a finite module to a projective
module. For a maximal ideal `m` with residue field `κ(m)`, the base change map on kernels is
Mathlib's `LinearMap.tensorKer`, `κ(m) ⊗[R] ker f → ker (κ(m) ⊗ f)`. This file proves the theorem
on cohomology and base change over the whole spectrum, from the closed fibres:

* if the base change map is surjective at every maximal ideal, then it is bijective after tensoring
  with every module `P`, over every `R`-algebra;
* the base change map is surjective at every maximal ideal exactly when the cokernel `N ⧸ range f`
  is projective, and then the image `range f` is a direct summand of `N`;
* in that case `M` is projective exactly when `ker f` is.

Over a local ring these are `LinearMap.bijective_tensorKer_of_surjective_tensorKer_residueField`
and its companions in `TauCeti.RingTheory.LocalRing.KernelBaseChange`, where the cokernel is free.
Over an arbitrary ring the surjectivity at `κ(m)` says that `κ(m) ⊗ range f → κ(m) ⊗ N` is injective
(`LinearMap.surjective_tensorKer_iff`), and the fibrewise splitting criterion
`LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField` turns injectivity at every
closed point into a global retraction `N → range f`.

Applied to a complex `K₀ → K₁ → K₂ → K₃` with `K₁` finite, `K₂` finite projective and `K₃`
projective, with `f` the map `K₂ ⧸ range d₁ → K₃` induced by `d₂`, `ker f` is the homology at
`K₂` and `tensorKer` is the base change map on homology (`LinearMap.map_ker_lTensor_liftQ`).
The results then read as Hartshorne's Theorem III.12.11 over an affine base for the homology of a
complex of finite projective modules, such as Mumford's complex computing the cohomology of a
proper flat family, with the fibres at the closed points:

* if `Hⁱ ⊗ κ(m) → Hⁱ(K ⊗ κ(m))` is surjective for every maximal ideal `m`, then
  `Hⁱ ⊗ P → Hⁱ(K ⊗ P)` is bijective for every `P`;
* if this holds, the base change maps `Hⁱ⁻¹ ⊗ κ(m) → Hⁱ⁻¹(K ⊗ κ(m))` are all surjective exactly
  when `Hⁱ` is projective.

## Main results

* `LinearMap.projective_quotient_range_of_forall_surjective_tensorKer_residueField` and
  `LinearMap.projective_range_of_forall_surjective_tensorKer_residueField`: surjectivity at every
  closed fibre makes the cokernel and the image projective.
* `LinearMap.forall_surjective_tensorKer_residueField_iff_projective_quotient_range`: surjectivity
  at every closed fibre is projectivity of the cokernel.
* `LinearMap.bijective_tensorKer_of_forall_surjective_tensorKer_residueField`: surjectivity at every
  closed fibre gives bijectivity for every `P`.
* `LinearMap.projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField`: then `M`
  is projective exactly when `ker f` is.
* `LinearMap.forall_surjective_tensorKer_residueField_liftQ_iff_projective_ker_liftQ`: the second
  half of the theorem for a complex.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Theorem III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

open TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module.Finite R M] [Module.Projective R N] (f : M →ₗ[R] N)

/-- **A global retraction onto the image from the closed fibres.** For a linear map `f : M → N`
from a finite module to a projective module, if the base change map
`κ(m) ⊗[R] ker f → ker (κ(m) ⊗ f)` is surjective at every maximal ideal `m`, then the inclusion of
`range f` into `N` has a left inverse. -/
theorem exists_leftInverse_subtype_range_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    ∃ r : N →ₗ[R] range f, r ∘ₗ (range f).subtype = .id :=
  (exists_leftInverse_iff_forall_injective_lTensor_residueField (range f).subtype).mpr
    fun I _ ↦ (surjective_tensorKer_iff I.ResidueField I.ResidueField f).mp (h I)

/-- **The image is projective when the closed-fibre base change maps are surjective.** For a linear
map `f : M → N` from a finite module to a projective module, if
`κ(m) ⊗[R] ker f → ker (κ(m) ⊗ f)` is surjective at every maximal ideal `m`, then `range f` is a
direct summand of `N`, hence projective. -/
theorem projective_range_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    Module.Projective R (range f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_subtype_range_of_forall_surjective_tensorKer_residueField f h
  exact .of_split _ r hr

/-- **The cokernel is projective when the closed-fibre base change maps are surjective.** For a
linear map `f : M → N` from a finite module to a projective module, if
`κ(m) ⊗[R] ker f → ker (κ(m) ⊗ f)` is surjective at every maximal ideal `m`, then
`N ⧸ range f` is a direct summand of `N`, hence projective. -/
theorem projective_quotient_range_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    Module.Projective R (N ⧸ range f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_subtype_range_of_forall_surjective_tensorKer_residueField f h
  obtain ⟨e, -, he⟩ : ∃ e : N ≃ₗ[R] range f × (N ⧸ range f),
      (range f).subtype = e.symm.toLinearMap ∘ₗ inl R _ _ ∧
        (range f).mkQ = snd R _ _ ∘ₗ e.toLinearMap :=
    ⟨_, ((exact_subtype_mkQ (range f)).splitInjectiveEquiv (range f).mkQ_surjective
      ⟨r, hr⟩).property⟩
  refine .of_split (e.symm.toLinearMap ∘ₗ inr R _ _) (range f).mkQ ?_
  rw [he]
  ext x
  simp

/-- **Surjectivity at the closed fibres is projectivity of the cokernel.** For a linear map
`f : M → N` from a finite module to a projective module, the base change map
`κ(m) ⊗[R] ker f → ker (κ(m) ⊗ f)` is surjective at every maximal ideal `m` if and only if the
cokernel `N ⧸ range f` is projective. -/
theorem forall_surjective_tensorKer_residueField_iff_projective_quotient_range :
    (∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) ↔
      Module.Projective R (N ⧸ range f) :=
  ⟨projective_quotient_range_of_forall_surjective_tensorKer_residueField f,
    fun _ _ _ ↦ surjective_tensorKer_of_flat _ _ f⟩

/-- **Cohomology and base change from the closed fibres.** Let `f : M → N` be a linear map from a
finite module to a projective module. If the base change map `κ(m) ⊗[R] ker f → ker (κ(m) ⊗ f)` is
surjective at every maximal ideal `m`, then `P ⊗[R] ker f → ker (P ⊗ f)` is bijective for every
module `P` over every `R`-algebra `S`. -/
theorem bijective_tensorKer_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField))
    (S P : Type*) [CommRing S] [Algebra R S] [AddCommGroup P] [Module R P] [Module S P]
    [IsScalarTower R S P] :
    Function.Bijective (f.tensorKer S P) := by
  have := projective_quotient_range_of_forall_surjective_tensorKer_residueField f h
  have := projective_range_of_forall_surjective_tensorKer_residueField f h
  exact bijective_tensorKer_of_flat S P f

/-- **Projectivity of the kernel.** Let `f : M → N` be a linear map from a finite module to a
projective module such that the base change map `κ(m) ⊗[R] ker f → ker (κ(m) ⊗ f)` is surjective
at every maximal ideal `m`. Then `M` is projective if and only if `ker f` is: the image of `f` is
projective, so `M ≅ ker f × range f`. -/
theorem projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField
    (h : ∀ (I : Ideal R) [I.IsMaximal],
      Function.Surjective (f.tensorKer I.ResidueField I.ResidueField)) :
    Module.Projective R M ↔ Module.Projective R (ker f) := by
  have := projective_range_of_forall_surjective_tensorKer_residueField f h
  -- The surjection `M → range f` onto a projective module splits, so `M ≅ ker f × range f`.
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict LinearMap.id
    f.surjective_rangeRestrict
  let e : M ≃ₗ[R] ker f × range f :=
    ((exact_subtype_rangeRestrict f).splitSurjectiveEquiv (ker f).injective_subtype ⟨s, hs⟩).val
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · exact .of_split (e.symm.toLinearMap ∘ₗ inl R _ _) (fst R _ _ ∘ₗ e.toLinearMap)
      (by ext; simp)
  · exact .of_equiv e.symm

variable {K₀ K₁ K₂ K₃ : Type*} [AddCommGroup K₀] [Module R K₀] [AddCommGroup K₁] [Module R K₁]
  [AddCommGroup K₂] [Module R K₂] [AddCommGroup K₃] [Module R K₃] [Module.Finite R K₁]
  [Module.Finite R K₂] [Module.Projective R K₂] [Module.Projective R K₃]
  (d₀ : K₀ →ₗ[R] K₁) (d₁ : K₁ →ₗ[R] K₂) (d₂ : K₂ →ₗ[R] K₃)

/-- **Cohomology and base change for a complex, from the closed fibres: the previous degree.** Let
`K₀ → K₁ → K₂ → K₃` be a complex with differentials `d₀`, `d₁`, `d₂`, with `K₁` finite, `K₂`
finite projective and `K₃` projective. The homology at `K₂` is the kernel of the map
`K₂ ⧸ range d₁ → K₃` induced by `d₂`, and that at `K₁` the kernel of the map
`K₁ ⧸ range d₀ → K₂` induced by `d₁`; for each, `LinearMap.tensorKer` is the base change map on
homology. If the base change maps `κ(m) ⊗ H(K₂) → H(κ(m) ⊗ K₂)` are surjective at every maximal
ideal `m`, then the base change maps `κ(m) ⊗ H(K₁) → H(κ(m) ⊗ K₁)` are all surjective if and only
if the homology `H(K₂)` is projective. -/
theorem forall_surjective_tensorKer_residueField_liftQ_iff_projective_ker_liftQ
    (h₀₁ : range d₀ ≤ ker d₁) (h₁₂ : range d₁ ≤ ker d₂)
    (h : ∀ (I : Ideal R) [I.IsMaximal], Function.Surjective
      (((range d₁).liftQ d₂ h₁₂).tensorKer I.ResidueField I.ResidueField)) :
    (∀ (I : Ideal R) [I.IsMaximal], Function.Surjective
        (((range d₀).liftQ d₁ h₀₁).tensorKer I.ResidueField I.ResidueField)) ↔
      Module.Projective R (ker ((range d₁).liftQ d₂ h₁₂)) := by
  rw [forall_surjective_tensorKer_residueField_iff_projective_quotient_range,
    Submodule.range_liftQ,
    projective_iff_projective_ker_of_forall_surjective_tensorKer_residueField _ h]

end LinearMap
