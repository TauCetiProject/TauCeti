/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Homology

import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.LocalProperties.Fiber.Splitting

/-!
# Homology vanishing on every fibre

Let `R` be a commutative ring, with no reducedness or Noetherian hypothesis, and let
`M₁ --f--> M₂ --g--> M₃` be a complex of `R`-modules with `M₂` finite and `M₃` projective.
Suppose that the homology of the fibre complex
`κ(p) ⊗ M₁ → κ(p) ⊗ M₂ → κ(p) ⊗ M₃` vanishes at every prime `p` of `R`. Then:

* the homology `H(M₁ → M₂ → M₃)` vanishes
  (`LinearMap.subsingleton_homology_of_forall_subsingleton_fiber_homology`), and so does the
  homology of `S ⊗ M₁ → S ⊗ M₂ → S ⊗ M₃` for every `R`-algebra `S`
  (`LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology`);
* both cokernels `M₂ ⧸ range f` and `M₃ ⧸ range g` are projective
  (`LinearMap.projective_quotient_range_of_forall_subsingleton_fiber_homology`,
  `LinearMap.projective_quotient_range_right_of_forall_subsingleton_fiber_homology`). For a longer
  complex `M₀ → M₁ → M₂ → M₃` with `M₂` flat, `LinearMap.homologyBaseChange_bijective` then shows
  that the homology at `M₁` commutes with every base change.

This is the vanishing case of the theorem on cohomology and base change, without the reducedness
that Grauert's theorem (`TauCeti.RingTheory.Spectrum.Prime.Grauert`) needs: when a bounded complex
of finite projective modules computes the cohomology of a proper flat family and of all its base
changes, vanishing of `Hⁱ` on every fibre makes `Hⁱ` vanish after every base change, and makes the
formation of `Hⁱ⁻¹` commute with every base change.

The key step is `LinearMap.exists_leftInverse_iff_forall_injective_lTensor_residueField`: a linear
map from a finite module to a projective module that stays injective after tensoring with every
residue field has a left inverse. It is applied to the map `M₂ ⧸ range f → M₃` induced by `g`,
whose kernel is the homology, so both cokernels are direct summands of `M₃`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

open TensorProduct Module

namespace LinearMap

section Homology

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂] [Module.Projective R M₃]
  {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

omit [Module.Finite R M₂] [Module.Projective R M₃] in
/-- For a complex `M₁ → M₂ → M₃`, the map `M₂ ⧸ range f → M₃` induced by `g` stays injective after
base change to `S` exactly when the homology of the base-changed complex vanishes. -/
private theorem injective_baseChange_liftQ_iff (S : Type*) [CommRing S] [Algebra R S]
    (hfg : g ∘ₗ f = 0) :
    Function.Injective (((range f).liftQ g (range_le_ker_iff.2 hfg)).baseChange S) ↔
      Subsingleton ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ) := by
  set ψ := (range f).liftQ g (range_le_ker_iff.2 hfg)
  have hle : range (f.baseChange S) ≤ ker (g.baseChange S) :=
    range_le_ker_iff.2 (by rw [← baseChange_comp, hfg, baseChange_zero])
  have hcomp : ψ.baseChange S ∘ₗ (f.cokernelBaseChangeEquiv (S := S)).symm.toLinearMap =
      (range (f.baseChange S)).liftQ (g.baseChange S) hle := by
    refine Submodule.linearMap_qext _ ?_
    rw [Submodule.liftQ_mkQ, comp_assoc]
    exact liftQ_baseChange_comp_cokernelBaseChangeEquiv_symm hfg
  rw [← Submodule.ker_liftQ _ _ hle, Submodule.subsingleton_iff_eq_bot, ← hcomp, ker_eq_bot,
    coe_comp, LinearEquiv.coe_coe]
  exact (EquivLike.injective_comp _ _).symm

variable (h : ∀ p : PrimeSpectrum R, Subsingleton ((ker (g.baseChange p.asIdeal.ResidueField)).map
  (range (f.baseChange p.asIdeal.ResidueField)).mkQ))

include h

/-- If the fibre homology vanishes everywhere, the map `M₂ ⧸ range f → M₃` induced by `g` has a
left inverse. -/
private theorem exists_leftInverse_liftQ (hfg : g ∘ₗ f = 0) :
    ∃ r : M₃ →ₗ[R] M₂ ⧸ range f, r ∘ₗ (range f).liftQ g (range_le_ker_iff.2 hfg) = .id :=
  ((range f).liftQ g _).exists_leftInverse_iff_forall_injective_lTensor_residueField.2
    fun I _ ↦ (injective_baseChange_liftQ_iff _ hfg).2 (h ⟨I, inferInstance⟩)

/-- **Fibre vanishing: homology vanishes.** For a complex `M₁ → M₂ → M₃` with `M₂` finite and `M₃`
projective whose fibre homology `H(κ(p) ⊗ M₁ → κ(p) ⊗ M₂ → κ(p) ⊗ M₃)` vanishes at every prime
`p`, the homology `H(M₁ → M₂ → M₃)` vanishes. -/
theorem subsingleton_homology_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Subsingleton ((ker g).map (range f).mkQ) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_liftQ h hfg
  rw [Submodule.subsingleton_iff_eq_bot, ← Submodule.ker_liftQ _ _ (range_le_ker_iff.2 hfg),
    ker_eq_bot]
  exact injective_of_comp_eq_id _ _ hr

/-- **Fibre vanishing: the outgoing cokernel is projective.** For a complex `M₁ → M₂ → M₃` with
`M₂` finite and `M₃` projective whose fibre homology vanishes at every prime, the cokernel
`M₃ ⧸ range g` is projective: it is a direct summand of `M₃`. -/
theorem projective_quotient_range_right_of_forall_subsingleton_fiber_homology
    (hfg : g ∘ₗ f = 0) : Module.Projective R (M₃ ⧸ range g) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_liftQ h hfg
  set ψ := (range f).liftQ g (range_le_ker_iff.2 hfg)
  obtain ⟨s, hs⟩ := ((ψ.exact_map_mkQ_range.split_tfae (injective_of_comp_eq_id _ _ hr)
    (range ψ).mkQ_surjective).out 1 2).mpr (show ∃ l, l ∘ₗ ψ = .id from ⟨r, hr⟩)
  have := Module.Projective.of_split s _ hs
  rwa [Submodule.range_liftQ] at this

/-- **Fibre vanishing: the incoming cokernel is projective.** For a complex `M₁ → M₂ → M₃` with
`M₂` finite and `M₃` projective whose fibre homology vanishes at every prime, the cokernel
`M₂ ⧸ range f` is projective: the map to `M₃` induced by `g` makes it a direct summand of `M₃`. -/
theorem projective_quotient_range_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Projective R (M₂ ⧸ range f) := by
  obtain ⟨r, hr⟩ := exists_leftInverse_liftQ h hfg
  exact Module.Projective.of_split _ r hr

/-- **Fibre vanishing: homology vanishes after every base change.** For a complex
`M₁ → M₂ → M₃` with `M₂` finite and `M₃` projective whose fibre homology vanishes at every
prime, the homology of `S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃` vanishes for every `R`-algebra `S`.
Over a field `S = κ(p)` this is the hypothesis; no reducedness of `R` is needed. -/
theorem subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    (S : Type*) [CommRing S] [Algebra R S] :
    Subsingleton ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ) := by
  have := projective_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  have := subsingleton_homology_of_forall_subsingleton_fiber_homology h hfg
  exact (homologyBaseChange_bijective S hfg).2.subsingleton

end Homology

end LinearMap
