/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Equalizers under flat base change, for base change maps

Let `S` be a flat `R`-algebra. Mathlib's `Module.Flat.eqLocus_lTensor_eq` says that the equalizer
of two `R`-linear maps `f g : M → N` commutes with base change to `S`: the equalizer of
`S ⊗ f` and `S ⊗ g` is spanned by `1 ⊗ m` for `m` in the equalizer of `f` and `g`. This file
records the same statement for maps that are only known to be base changes, in the sense of
`IsBaseChange`: if `i : M → M'` and `j : N → N'` are base changes along `R → S` and the
`S`-linear maps `f' g' : M' → N'` restrict along `i` to `j ∘ f` and `j ∘ g`, then the equalizer of
`f'` and `g'` is the `S`-span of the image under `i` of the equalizer of `f` and `g`
(`IsBaseChange.eqLocus_eq_span_image_of_flat`).

This is the form in which faithfully flat descent produces invariant elements: an element of `M'`
equalised by `f'` and `g'` is an `S`-linear combination of images of elements of `M` equalised by
`f` and `g`.
-/

public section

open TensorProduct

variable {R : Type*} [CommRing R] {S : Type*} [CommRing S] [Algebra R S]
  {M N M' N' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  [AddCommGroup N'] [Module R N'] [Module S N'] [IsScalarTower R S N']
  {i : M →ₗ[R] M'} {j : N →ₗ[R] N'}

/-- A linear map `f' : M' → N'` between base changes, restricting along the base change map
`i : M → M'` to `j ∘ f` for a base change map `j : N → N'`, is the base change of `f`. -/
private theorem IsBaseChange.comp_equiv_eq_equiv_comp_baseChange (hi : IsBaseChange S i)
    (hj : IsBaseChange S j) {f : M →ₗ[R] N} {f' : M' →ₗ[S] N'} (hf : ∀ m, f' (i m) = j (f m)) :
    f' ∘ₗ hi.equiv.toLinearMap = hj.equiv.toLinearMap ∘ₗ f.baseChange S := by
  refine TensorProduct.AlgebraTensorModule.ext fun s m ↦ ?_
  simp [hf]

/-- **Equalizers commute with flat base change.** Let `S` be a flat `R`-algebra, `i : M → M'` and
`j : N → N'` base changes along `R → S`, and `f g : M → N` and `f' g' : M' → N'` linear maps with
`f' ∘ i = j ∘ f` and `g' ∘ i = j ∘ g`. Then the equalizer of `f'` and `g'` is the `S`-span of the
image under `i` of the equalizer of `f` and `g`. -/
theorem IsBaseChange.eqLocus_eq_span_image_of_flat [Module.Flat R S] (hi : IsBaseChange S i)
    (hj : IsBaseChange S j) {f g : M →ₗ[R] N} {f' g' : M' →ₗ[S] N'}
    (hf : ∀ m, f' (i m) = j (f m)) (hg : ∀ m, g' (i m) = j (g m)) :
    LinearMap.eqLocus f' g' = Submodule.span S (i '' LinearMap.eqLocus f g) := by
  have h : (f' - g') ∘ₗ hi.equiv.toLinearMap = hj.equiv.toLinearMap ∘ₗ (f - g).baseChange S := by
    rw [LinearMap.sub_comp, comp_equiv_eq_equiv_comp_baseChange hi hj hf,
      comp_equiv_eq_equiv_comp_baseChange hi hj hg, LinearMap.baseChange_sub, LinearMap.comp_sub]
  rw [hi.span_image_eq_map_baseChange, LinearMap.eqLocus_eq_ker_sub, LinearMap.eqLocus_eq_ker_sub,
    ← LinearMap.ker_baseChange, Submodule.map_equiv_eq_comap_symm, ← LinearMap.ker_comp,
    ← LinearEquiv.ker_comp hj.equiv ((f - g).baseChange S ∘ₗ hi.equiv.symm.toLinearMap),
    ← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc]
  refine congrArg LinearMap.ker (LinearMap.ext fun x ↦ ?_)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
