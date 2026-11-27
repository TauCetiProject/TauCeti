/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Defs
public import TauCeti.LinearAlgebra.TensorProduct.Homology

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Flat.Extensions

/-!
# Homology vanishing on every fibre

Let `R` be a commutative ring, with no reducedness or Noetherian hypothesis, and let
`M₁ --f--> M₂ --g--> M₃` be a complex of `R`-modules with `M₂` finite and `M₃` finite projective.
Suppose that the homology of the fibre complex
`κ(p) ⊗ M₁ → κ(p) ⊗ M₂ → κ(p) ⊗ M₃` vanishes at every prime `p` of `R`. Then:

* the homology `H(M₁ → M₂ → M₃)` vanishes
  (`LinearMap.subsingleton_homology_of_forall_subsingleton_fiber_homology`), and so does the
  homology of `S ⊗ M₁ → S ⊗ M₂ → S ⊗ M₃` for every `R`-algebra `S`
  (`LinearMap.subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology`);
* both cokernels `M₂ ⧸ range f` and `M₃ ⧸ range g` are flat
  (`LinearMap.flat_quotient_range_of_forall_subsingleton_fiber_homology`,
  `LinearMap.flat_quotient_range_right_of_forall_subsingleton_fiber_homology`). For a longer
  complex `M₀ → M₁ → M₂ → M₃` with `M₂` flat, `LinearMap.homologyBaseChange_bijective` then shows
  that the homology at `M₁` commutes with every base change.

This is the vanishing case of the theorem on cohomology and base change, without the reducedness
that Grauert's theorem (`TauCeti.RingTheory.Spectrum.Prime.Grauert`) needs: when a bounded complex
of finite projective modules computes the cohomology of a proper flat family and of all its base
changes, vanishing of `Hⁱ` on every fibre makes `Hⁱ` vanish after every base change, and makes the
formation of `Hⁱ⁻¹` commute with every base change.

The key step is `LinearMap.flat_quotient_range_of_forall_injective_baseChange_residueField`: a
linear map `ψ : Q → N` from a finite module to a finite projective module that stays injective
after tensoring with every residue field `κ(p)` is injective with flat cokernel. At a prime `p`,
the base change of `ψ` to the local ring `R_p` is a split injection by Mathlib's
`IsLocalRing.split_injective_iff_lTensor_residueField_injective`, and its cokernel is free by
`Module.free_of_lTensor_residueField_injective`; both properties are local. It is applied to the
map `M₂ ⧸ range f → M₃` induced by `g`, whose kernel is the homology.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, III.12.8–III.12.11.
* D. Mumford, *Abelian Varieties*, Tata Institute, 1970, §5.
-/

public section

open TensorProduct Module

namespace LinearMap

section Injective

variable {R Q N : Type*} [CommRing R] [AddCommGroup Q] [Module R Q] [AddCommGroup N] [Module R N]

/-- For a prime `p`, base change to the residue field `κ(p)` of `R` agrees with base change to the
localization `R_p` followed by base change to its residue field, which is `κ(p)`. -/
private theorem cancelBaseChange_lTensor_baseChange (ψ : Q →ₗ[R] N) (p : Ideal R) [p.IsPrime]
    (x : p.ResidueField ⊗[Localization.AtPrime p] (Localization.AtPrime p ⊗[R] Q)) :
    AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p) p.ResidueField
        p.ResidueField N ((ψ.baseChange (Localization.AtPrime p)).lTensor p.ResidueField x) =
      ψ.baseChange p.ResidueField (AlgebraTensorModule.cancelBaseChange R
        (Localization.AtPrime p) p.ResidueField p.ResidueField Q x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul k y =>
    induction y with
    | add y z hy hz => simp only [tmul_add, map_add, hy, hz]
    | tmul a q => simp

/-- If `κ(p) ⊗ ψ` is injective, then so is `κ(p) ⊗_{R_p} (R_p ⊗ ψ)`. -/
private theorem injective_lTensor_baseChange_localization (ψ : Q →ₗ[R] N) (p : Ideal R)
    [p.IsPrime] (h : Function.Injective (ψ.baseChange p.ResidueField)) :
    Function.Injective ((ψ.baseChange (Localization.AtPrime p)).lTensor
      (IsLocalRing.ResidueField (Localization.AtPrime p))) := by
  intro x y hxy
  apply (AlgebraTensorModule.cancelBaseChange R (Localization.AtPrime p) p.ResidueField
    p.ResidueField Q).injective
  apply h
  rw [← cancelBaseChange_lTensor_baseChange, ← cancelBaseChange_lTensor_baseChange]
  exact congrArg _ hxy

variable [Module.Finite R Q] [Module.Finite R N] [Module.Projective R N]

/-- **Fibrewise injectivity gives a split injection at each prime.** For a linear map
`ψ : Q → N` from a finite module to a finite projective module and a prime `p` such that
`κ(p) ⊗ ψ` is injective, the base change of `ψ` to `R_p` has a left inverse. -/
theorem exists_leftInverse_baseChange_localization_of_injective_baseChange_residueField
    (ψ : Q →ₗ[R] N) (p : Ideal R) [p.IsPrime]
    (h : Function.Injective (ψ.baseChange p.ResidueField)) :
    ∃ l : Localization.AtPrime p ⊗[R] N →ₗ[Localization.AtPrime p]
        Localization.AtPrime p ⊗[R] Q,
      l ∘ₗ ψ.baseChange (Localization.AtPrime p) = LinearMap.id := by
  have : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] N) :=
    Module.free_of_flat_of_isLocalRing
  exact (IsLocalRing.split_injective_iff_lTensor_residueField_injective _).mpr
    (injective_lTensor_baseChange_localization ψ p h)

/-- **Fibrewise injectivity gives a free cokernel at each prime.** For a linear map `ψ : Q → N`
from a finite module to a finite projective module and a prime `p` such that `κ(p) ⊗ ψ` is
injective, the base change `R_p ⊗ (N ⧸ range ψ)` of the cokernel is a free `R_p`-module. -/
theorem free_baseChange_quotient_range_of_injective_baseChange_residueField
    (ψ : Q →ₗ[R] N) (p : Ideal R) [p.IsPrime]
    (h : Function.Injective (ψ.baseChange p.ResidueField)) :
    Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] (N ⧸ range ψ)) := by
  have : Module.Free (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] N) :=
    Module.free_of_flat_of_isLocalRing
  have := Module.free_of_lTensor_residueField_injective (ψ.baseChange (Localization.AtPrime p))
    (range _).mkQ (range _).mkQ_surjective (exact_map_mkQ_range _)
    (injective_lTensor_baseChange_localization ψ p h)
  exact Module.Free.of_equiv ψ.cokernelBaseChangeEquiv.symm

/-- **Fibrewise injectivity gives injectivity.** A linear map `ψ : Q → N` from a finite module to
a finite projective module such that `κ(p) ⊗ ψ` is injective for every prime `p` is injective. -/
theorem injective_of_forall_injective_baseChange_residueField (ψ : Q →ₗ[R] N)
    (h : ∀ p : PrimeSpectrum R, Function.Injective (ψ.baseChange p.asIdeal.ResidueField)) :
    Function.Injective ψ := by
  refine (injective_iff_map_eq_zero ψ).mpr fun x hx ↦ ?_
  refine Module.eq_zero_of_localization_maximal
    (fun (P : Ideal R) _ ↦ LocalizedModule P.primeCompl Q)
    (fun (P : Ideal R) _ ↦ LocalizedModule.mkLinearMap P.primeCompl Q) x fun P hP ↦ ?_
  obtain ⟨l, hl⟩ :=
    exists_leftInverse_baseChange_localization_of_injective_baseChange_residueField ψ P
      (h ⟨P, hP.isPrime⟩)
  have h1 : (1 : Localization.AtPrime P) ⊗ₜ[R] x = 0 := by
    have := LinearMap.congr_fun hl (1 ⊗ₜ x)
    rw [comp_apply, baseChange_tmul, hx, tmul_zero, map_zero, id_apply] at this
    exact this.symm
  have := congrArg (LocalizedModule.isBaseChange P.primeCompl Q).equiv h1
  simpa [IsBaseChange.equiv_tmul] using this

/-- **Fibrewise injectivity gives a flat cokernel.** For a linear map `ψ : Q → N` from a finite
module to a finite projective module such that `κ(p) ⊗ ψ` is injective for every prime `p`, the
cokernel `N ⧸ range ψ` is flat. -/
theorem flat_quotient_range_of_forall_injective_baseChange_residueField (ψ : Q →ₗ[R] N)
    (h : ∀ p : PrimeSpectrum R, Function.Injective (ψ.baseChange p.asIdeal.ResidueField)) :
    Module.Flat R (N ⧸ range ψ) := by
  apply Module.flat_of_localized_maximal
  intro P hP
  have := free_baseChange_quotient_range_of_injective_baseChange_residueField ψ P
    (h ⟨P, hP.isPrime⟩)
  have : Module.Flat (Localization.AtPrime P) (LocalizedModule P.primeCompl (N ⧸ range ψ)) :=
    Module.Flat.of_linearEquiv (LocalizedModule.isBaseChange P.primeCompl (N ⧸ range ψ)).equiv.symm
  exact Module.Flat.trans R (Localization.AtPrime P) _

end Injective

section Homology

variable {R M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂]
  [Module R M₂] [AddCommGroup M₃] [Module R M₃] [Module.Finite R M₂] [Module.Finite R M₃]
  [Module.Projective R M₃] {f : M₁ →ₗ[R] M₂} {g : M₂ →ₗ[R] M₃}

omit [Module.Finite R M₂] [Module.Finite R M₃] [Module.Projective R M₃] in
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

/-- If the fibre homology vanishes everywhere, the map `M₂ ⧸ range f → M₃` induced by `g` is
injective with flat cokernel `M₃ ⧸ range g`. -/
private theorem injective_liftQ_and_flat (hfg : g ∘ₗ f = 0) :
    Function.Injective ((range f).liftQ g (range_le_ker_iff.2 hfg)) ∧
      Module.Flat R (M₃ ⧸ range g) := by
  have hinj (p : PrimeSpectrum R) := (injective_baseChange_liftQ_iff _ hfg).mpr (h p)
  refine ⟨injective_of_forall_injective_baseChange_residueField _ hinj, ?_⟩
  have := flat_quotient_range_of_forall_injective_baseChange_residueField _ hinj
  rwa [Submodule.range_liftQ] at this

/-- **Fibre vanishing: homology vanishes.** For a complex `M₁ → M₂ → M₃` with `M₂` finite and `M₃`
finite projective whose fibre homology `H(κ(p) ⊗ M₁ → κ(p) ⊗ M₂ → κ(p) ⊗ M₃)` vanishes at every
prime `p`, the homology `H(M₁ → M₂ → M₃)` vanishes. -/
theorem subsingleton_homology_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Subsingleton ((ker g).map (range f).mkQ) := by
  rw [Submodule.subsingleton_iff_eq_bot, ← Submodule.ker_liftQ _ _ (range_le_ker_iff.2 hfg),
    ker_eq_bot]
  exact (injective_liftQ_and_flat h hfg).1

/-- **Fibre vanishing: the outgoing cokernel is flat.** For a complex `M₁ → M₂ → M₃` with `M₂`
finite and `M₃` finite projective whose fibre homology vanishes at every prime, the cokernel
`M₃ ⧸ range g` is flat. -/
theorem flat_quotient_range_right_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Flat R (M₃ ⧸ range g) :=
  (injective_liftQ_and_flat h hfg).2

/-- **Fibre vanishing: the incoming cokernel is flat.** For a complex `M₁ → M₂ → M₃` with `M₂`
finite and `M₃` finite projective whose fibre homology vanishes at every prime, the cokernel
`M₂ ⧸ range f` is flat: `g` identifies it with `range g`, a submodule of the flat module `M₃` with
flat quotient. -/
theorem flat_quotient_range_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0) :
    Module.Flat R (M₂ ⧸ range f) := by
  obtain ⟨hinj, _⟩ := injective_liftQ_and_flat h hfg
  have := (range g).flat_of_flat_quotient
  have e := LinearEquiv.ofInjective _ hinj
  rw [Submodule.range_liftQ] at e
  exact Module.Flat.of_linearEquiv e

/-- **Fibre vanishing: homology vanishes after every base change.** For a complex
`M₁ → M₂ → M₃` with `M₂` finite and `M₃` finite projective whose fibre homology vanishes at every
prime, the homology of `S ⊗[R] M₁ → S ⊗[R] M₂ → S ⊗[R] M₃` vanishes for every `R`-algebra `S`.
Over a field `S = κ(p)` this is the hypothesis; no reducedness of `R` is needed. -/
theorem subsingleton_homology_baseChange_of_forall_subsingleton_fiber_homology (hfg : g ∘ₗ f = 0)
    (S : Type*) [CommRing S] [Algebra R S] :
    Subsingleton ((ker (g.baseChange S)).map (range (f.baseChange S)).mkQ) := by
  have := flat_quotient_range_right_of_forall_subsingleton_fiber_homology h hfg
  have := subsingleton_homology_of_forall_subsingleton_fiber_homology h hfg
  exact (homologyBaseChange_bijective S hfg).2.subsingleton

end Homology

end LinearMap
