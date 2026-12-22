/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Image

import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.LocalCriterion
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-!
# Homology vanishing on every fibre

Let `R` be a commutative ring, with no reducedness or Noetherian hypothesis, and let
`M₁ --f--> M₂ --g--> M₃` be a complex of `R`-modules with `M₂` finite and `M₃` flat.
Suppose that the homology of the fibre complex
`κ(m) ⊗ M₁ → κ(m) ⊗ M₂ → κ(m) ⊗ M₃` vanishes at every maximal ideal `m` of `R`. Then:

* the map `M₂ ⧸ range f → M₃` induced by `g` is injective
  (`LinearMap.injective_liftQ_of_forall_subsingleton_fiber_homology`), so the homology
  `H(M₁ → M₂ → M₃)` vanishes
  (`LinearMap.subsingleton_homology_of_forall_subsingleton_fiber_homology`), and so does the
  homology of `S ⊗ M₁ → S ⊗ M₂ → S ⊗ M₃` for every `R`-algebra `S`
  (`LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology`);
* both cokernels `M₂ ⧸ range f` and `M₃ ⧸ range g` are flat
  (`LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology`,
  `LinearMap.flat_quotient_range_right_of_forall_subsingleton_fiber_homology`). For a longer
  complex `M₀ → M₁ → M₂ → M₃` with `M₂` flat, `LinearMap.homologyBaseChange_bijective` then shows
  that the homology at `M₁` commutes with every base change;
* the homology at `M₃` of a complex `M₂ → M₃ → M₄` continuing it is torsion-free, and so is the
  image in it of a map on homology, since both lie in the flat module `M₃ ⧸ range g`
  (`LinearMap.isTorsionFree_homology_right_of_forall_subsingleton_fiber_homology`,
  `LinearMap.isTorsionFree_homologyImage_right_of_forall_subsingleton_fiber_homology`);
* the image of a map on homology at `M₁`, into the homology of any other complex, maps onto the
  corresponding image after every base change
  (`LinearMap.homologyImageBaseChange_surjective_of_forall_subsingleton_fiber_homology`).

If `M₃` is projective, the map `M₂ ⧸ range f → M₃` induced by `g` has a left inverse
(`LinearMap.exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology`), and both cokernels
are projective (`LinearMap.projective_quotient_range_of_forall_subsingleton_fiber_homology`,
`LinearMap.projective_quotient_range_right_of_forall_subsingleton_fiber_homology`).

This is the vanishing case of the theorem on cohomology and base change, without the reducedness
that Grauert's theorem (`TauCeti.RingTheory.Spectrum.Prime.Grauert`) needs: when a bounded complex
of finite projective modules computes the cohomology of a proper flat family and of all its base
changes, vanishing of `Hⁱ` on every fibre makes `Hⁱ` vanish after every base change, and makes the
formation of `Hⁱ⁻¹` commute with every base change. If the fibres have no cohomology below degree
`ℓ`, then `Hⁱ` vanishes for `i < ℓ`, and `Hˡ` is torsion-free.

The key steps are `LinearMap.injective_of_forall_lTensor_residueField_injective` and
`LinearMap.flat_quotient_range_of_forall_lTensor_residueField_injective`: a linear map from a
finite module to a flat module that stays injective after tensoring with every residue field is
injective with flat cokernel. They are applied to the map `M₂ ⧸ range f → M₃` induced by `g`, whose
kernel is the homology and which stays injective on every fibre
(`LinearMap.injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology`). For a projective
target, such a map even has a left inverse
(`LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField`).

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
* G. Boxer, V. Pilloni, *Higher Coleman theory*, Proposition 6.9.5.
-/

public section

open TensorProduct Module

namespace LinearMap

section Homology

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂]
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

variable (h : ∀ (I : Ideal R) [I.IsMaximal], Subsingleton
  ((ker (g.baseChange I.ResidueField)).map (range (f.baseChange I.ResidueField)).mkQ))

include h

omit [Module.Finite R M₂] in
/-- If the fibre homology vanishes at the maximal ideal `m`, the map `M₂ ⧸ range f → M₃` induced by
`g` stays injective after tensoring with `κ(m)`: its kernel there is the fibre homology. -/
theorem injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    (I : Ideal R) [I.IsMaximal] :
    Function.Injective (((range f).liftQ g (range_le_ker_iff.2 hfg)).lTensor I.ResidueField) :=
  (injective_baseChange_liftQ_iff _ hfg).2 (h I)

section Flat

variable [Module.Flat R M₃]

/-- **Fibre vanishing: the induced map is injective.** For a complex `M₁ → M₂ → M₃` with `M₂`
finite and `M₃` flat whose fibre homology vanishes at every maximal ideal, the map
`M₂ ⧸ range f → M₃` induced by `g` is injective. -/
theorem injective_liftQ_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Function.Injective ((range f).liftQ g (range_le_ker_iff.2 hfg)) :=
  injective_of_forall_lTensor_residueField_injective _
    (injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology h hfg)

/-- **Fibre vanishing: homology vanishes.** For a complex `M₁ → M₂ → M₃` with `M₂` finite and `M₃`
flat whose fibre homology `H(κ(m) ⊗ M₁ → κ(m) ⊗ M₂ → κ(m) ⊗ M₃)` vanishes at every maximal ideal
`m`, the homology `H(M₁ → M₂ → M₃)` vanishes. -/
theorem subsingleton_homology_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Subsingleton ((ker g).map (range f).mkQ) := by
  rw [Submodule.subsingleton_iff_eq_bot, ← Submodule.ker_liftQ _ _ (range_le_ker_iff.2 hfg),
    ker_eq_bot]
  exact injective_liftQ_of_forall_subsingleton_fiber_homology h hfg

/-- **Fibre vanishing: the outgoing cokernel is flat.** For a complex `M₁ → M₂ → M₃` with `M₂`
finite and `M₃` flat whose fibre homology vanishes at every maximal ideal, the cokernel
`M₃ ⧸ range g` is flat. -/
theorem flat_quotient_range_right_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Flat R (M₃ ⧸ range g) := by
  rw [← Submodule.range_liftQ (range f) g (range_le_ker_iff.2 hfg)]
  exact flat_quotient_range_of_forall_lTensor_residueField_injective _
    (injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology h hfg)

/-- **Fibre vanishing: the incoming cokernel is flat.** For a complex `M₁ → M₂ → M₃` with `M₂`
finite and `M₃` flat whose fibre homology vanishes at every maximal ideal, the cokernel
`M₂ ⧸ range f` is flat: the map to `M₃` induced by `g` identifies it with `range g`, a submodule
of `M₃` with flat quotient. -/
theorem flat_quotient_range_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Flat R (M₂ ⧸ range f) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  have : Module.Flat R (range g) := (range g).flat_of_flat_quotient
  refine .of_linearEquiv (LinearEquiv.ofBijective (quotientRangeToRange hfg)
    ⟨ker_eq_bot.1 ?_, quotientRangeToRange_surjective hfg⟩)
  rw [ker_quotientRangeToRange, ← Submodule.subsingleton_iff_eq_bot]
  exact subsingleton_homology_of_forall_subsingleton_fiber_homology h hfg

/-- **Fibre vanishing: homology vanishes after every base change.** For a complex
`M₁ → M₂ → M₃` with `M₂` finite and `M₃` flat whose fibre homology vanishes at every
maximal ideal, the homology of `S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃` vanishes for every
`R`-algebra `S`. Over a field `S = κ(m)` this is the hypothesis; no reducedness of `R` is
needed. -/
theorem subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    (S : Type*) [CommRing S] [Algebra R S] :
    Subsingleton ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  have := subsingleton_homology_of_forall_subsingleton_fiber_homology h hfg
  exact (homologyBaseChange_bijective S hfg).2.subsingleton

/-- **Fibre vanishing: the next homology is torsion-free.** For a complex `M₁ → M₂ → M₃` with
`M₂` finite and `M₃` flat whose fibre homology vanishes at every maximal ideal, the homology at
`M₃` of every complex `M₂ → M₃ → M₄` continuing it is torsion-free: it lies in the flat module
`M₃ ⧸ range g`. If `M₃` is finite projective, then so is `M₃ ⧸ range g`
(`LinearMap.projective_quotient_range_right_of_forall_subsingleton_fiber_homology`). -/
theorem isTorsionFree_homology_right_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    {M₄ : Type*} [AddCommGroup M₄] [Module R M₄] (k : M₃ →ₗ[R] M₄) :
    IsTorsionFree R ((ker k).map (range g).mkQ) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  infer_instance

/-- **Fibre vanishing: images in the next homology are torsion-free.** For a complex
`M₁ → M₂ → M₃` with `M₂` finite and `M₃` flat whose fibre homology vanishes at every maximal
ideal, and for linear maps `φ : N → M₃` and `d : N → N'`, the submodule
`(ker d).map ((range g).mkQ ∘ₗ φ)` of `M₃ ⧸ range g` is torsion-free. It is the image of the map
on homology induced by a map of complexes to `M₂ → M₃ → M₄` with middle component `φ`
(`LinearMap.map_mapQ_map_mkQ_ker`). -/
theorem isTorsionFree_homologyImage_right_of_forall_subsingleton_fiber_homology
    (hfg : g ∘ₗ f = 0) {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N']
    [Module R N'] (φ : N →ₗ[R] M₃) (d : N →ₗ[R] N') :
    IsTorsionFree R ((ker d).map ((range g).mkQ ∘ₗ φ)) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  infer_instance

/-- **Fibre vanishing: images of homology specialize onto images.** Let `M₁ → M₂ → M₃` be a
complex with `M₂` finite and `M₃` flat whose fibre homology vanishes at every maximal ideal. For
linear maps `p : P₁ → P₂` and `φ : M₁ → P₂`, and every `R`-algebra `S`, the base change of the
image `(ker f).map ((range p).mkQ ∘ₗ φ)` maps onto the image formed after base change, since
`M₂ ⧸ range f` is flat. For a map of complexes with component `φ` from a complex ending in
`M₁ → M₂` to a complex ending in `P₁ → P₂`, this image is the image of the map on homology at
`M₁` (`LinearMap.map_mapQ_map_mkQ_ker`). -/
theorem homologyImageBaseChange_surjective_of_forall_subsingleton_fiber_homology
    (hfg : g ∘ₗ f = 0) (S : Type*) [CommRing S] [Algebra R S] {P₁ P₂ : Type*} [AddCommGroup P₁]
    [Module R P₁] [AddCommGroup P₂] [Module R P₂] (p : P₁ →ₗ[R] P₂) (φ : M₁ →ₗ[R] P₂) :
    Function.Surjective (homologyImageBaseChange S p φ f) := by
  have := flat_quotient_range_of_forall_subsingleton_fiber_homology h hfg
  exact homologyImageBaseChange_surjective S p φ f

end Flat

section Projective

variable [Module.Projective R M₃]

/-- **Fibre vanishing: the induced map splits.** For a complex `M₁ → M₂ → M₃` with `M₂` finite and
`M₃` projective whose fibre homology vanishes at every maximal ideal, the map `M₂ ⧸ range f → M₃`
induced by `g` has a left inverse. -/
theorem exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    ∃ r : M₃ →ₗ[R] M₂ ⧸ range f, r ∘ₗ (range f).liftQ g (range_le_ker_iff.2 hfg) = .id :=
  ((range f).liftQ g _).exists_leftInverse_iff_forall_injective_lTensor_residueField.2
    (injective_lTensor_liftQ_of_forall_subsingleton_fiber_homology h hfg)

/-- **Fibre vanishing: the outgoing cokernel is projective.** For a complex `M₁ → M₂ → M₃` with
`M₂` finite and `M₃` projective whose fibre homology vanishes at every maximal ideal, the
cokernel `M₃ ⧸ range g` is projective: it is a direct summand of `M₃`. -/
theorem projective_quotient_range_right_of_forall_subsingleton_fiber_homology
    (hfg : g ∘ₗ f = 0) : Module.Projective R (M₃ ⧸ range g) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology h hfg
  set ψ := (range f).liftQ g (range_le_ker_iff.2 hfg)
  obtain ⟨s, hs⟩ := ((ψ.exact_map_mkQ_range.split_tfae (injective_of_comp_eq_id _ _ hr)
    (range ψ).mkQ_surjective).out 1 2).mpr (show ∃ l, l ∘ₗ ψ = .id from ⟨r, hr⟩)
  have := Module.Projective.of_split s _ hs
  rwa [Submodule.range_liftQ] at this

/-- **Fibre vanishing: the incoming cokernel is projective.** For a complex `M₁ → M₂ → M₃` with
`M₂` finite and `M₃` projective whose fibre homology vanishes at every maximal ideal, the
cokernel `M₂ ⧸ range f` is projective: the map to `M₃` induced by `g` makes it a direct summand
of `M₃`. -/
theorem projective_quotient_range_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Projective R (M₂ ⧸ range f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_liftQ_of_forall_subsingleton_fiber_homology h hfg
  exact Module.Projective.of_split _ r hr

end Projective

end Homology

end LinearMap
