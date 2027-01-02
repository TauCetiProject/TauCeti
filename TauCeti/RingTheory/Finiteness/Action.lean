/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Algebras acting on a module finite over the base

Let an `R`-algebra `S` act on an `R`-module `M` compatibly with scalars. The image of
`Algebra.lsmul R R M` is the quotient of `S` by the annihilator of `M`. If `M` is Noetherian
over `R`, this action image is Noetherian over `R`, and if `M` is torsion-free over `R`, so is
the action image. Already for finitely generated `M`, the image is integral. Lying over then
identifies the base support with the image of the support over `S`, and the two supports have the
same dimension. If `M` is finite over `S`, its support over `S` is homeomorphic to the spectrum of
the quotient of `S` by the annihilator (`Module.quotientAnnihilatorHomeomorphSupport`), compatibly
with the maps to the spectra of `S` and of `R`.

Let `M` be finitely generated over a commutative ring `S`, let `J` be an ideal of `S` with `S ⧸ J`
finitely generated over `R`, and let `H` be an `S`-algebra that acts on `M`. Then the quotient of
`M` by the `H`-submodule `J M` is finitely generated over `R`
(`Module.finite_quotient_map_algebraMap_smul_top`).

For a finite base module, if `S` is a domain of finite Krull dimension and the base support
has dimension at least `dim S`, the action is faithful. If the base module is Noetherian,
then `S` itself is finite over `R`.
This is the dimension argument in M. Kisin, *Moduli of finite flat group schemes, and modularity*,
Lemma 3.3.4.
-/

public section

namespace Module

section Action

variable (R S M : Type*) [CommSemiring R] [Ring S] [Algebra R S]
  [AddCommMonoid M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The annihilator of a module is the kernel of the action homomorphism `Algebra.lsmul`. -/
theorem annihilator_eq_ker_lsmul :
    annihilator S M =
      RingHom.ker ((Algebra.lsmul R R M : S →ₐ[R] Module.End R M) : S →+* Module.End R M) := by
  ext s
  simp [mem_annihilator, LinearMap.ext_iff]

/-- The action identifies the quotient by the annihilator with its image in the algebra
of base-linear endomorphisms. -/
noncomputable def quotientAnnihilatorEquivRangeLsmul :
    (S ⧸ annihilator S M) ≃ₐ[R] (Algebra.lsmul R R M (A := S)).range := by
  let f := Algebra.lsmul R R M (A := S)
  exact (Ideal.quotientEquivAlgOfEq R (annihilator_eq_ker_lsmul R S M)).trans
    (Ideal.quotientKerEquivRange f)

/-- The class of a scalar acts by multiplication by that scalar. -/
@[simp]
theorem quotientAnnihilatorEquivRangeLsmul_mk (s : S) :
    quotientAnnihilatorEquivRangeLsmul R S M (Ideal.Quotient.mk _ s) =
      (Algebra.lsmul R R M).rangeRestrict s := by
  simp [quotientAnnihilatorEquivRangeLsmul, Ideal.quotientKerEquivRange]

/-- The inverse sends a scalar action to the class of any representative. -/
@[simp]
theorem quotientAnnihilatorEquivRangeLsmul_symm_rangeRestrict (s : S) :
    (quotientAnnihilatorEquivRangeLsmul R S M).symm ((Algebra.lsmul R R M).rangeRestrict s) =
      Ideal.Quotient.mk _ s := by
  rw [AlgEquiv.symm_apply_eq, quotientAnnihilatorEquivRangeLsmul_mk]

/-- The effective action algebra on a module that is torsion-free over the base is torsion-free
over the base. -/
theorem isTorsionFree_quotient_annihilator [IsTorsionFree R M] :
    IsTorsionFree R (S ⧸ annihilator S M) := by
  let e := quotientAnnihilatorEquivRangeLsmul R S M
  exact (Subtype.val_injective.comp e.injective).moduleIsTorsionFree _ fun r x ↦ by simp [e]

end Action

section Finiteness

variable (R S M : Type*) [CommRing R] [Ring S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

/-- The effective action algebra on a finitely generated module is integral over the base. -/
theorem isIntegral_quotient_annihilator [Module.Finite R M] :
    Algebra.IsIntegral R (S ⧸ annihilator S M) :=
  (quotientAnnihilatorEquivRangeLsmul R S M).isIntegral_iff.mpr inferInstance

/-- The effective action algebra of a Noetherian base module is Noetherian as a base module. -/
theorem isNoetherian_quotient_annihilator [IsNoetherian R M] :
    IsNoetherian R (S ⧸ annihilator S M) := by
  let e := quotientAnnihilatorEquivRangeLsmul R S M
  exact isNoetherian_of_injective ((Algebra.lsmul R R M (A := S)).range.val.toLinearMap ∘ₗ
    e.toLinearMap) (Subtype.val_injective.comp e.injective)

/-- Let `M` be a module over an algebra `H` over a commutative ring `S`, and let `M` be finitely
generated over `S`. If `J` is an ideal of `S` with `S ⧸ J` finitely generated over `R`, then the
quotient of `M` by the `H`-submodule `J M` is finitely generated over `R`. -/
theorem finite_quotient_map_algebraMap_smul_top {R S H M : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Ring H] [Algebra R H] [Algebra S H] [AddCommGroup M] [Module R M] [Module S M]
    [Module H M] [IsScalarTower R S M] [IsScalarTower R H M] [IsScalarTower S H M]
    [Module.Finite S M] (J : Ideal S) [Module.Finite R (S ⧸ J)] :
    Module.Finite R (M ⧸ J.map (algebraMap S H) • (⊤ : Submodule H M)) := by
  let P := J.map (algebraMap S H) • (⊤ : Submodule H M)
  have hle : J • (⊤ : Submodule S M) ≤ P.restrictScalars S :=
    Submodule.smul_le.mpr fun s hs v _ ↦ by
      rw [Submodule.restrictScalars_mem, ← algebraMap_smul H s v]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ hs) Submodule.mem_top
  have : Module.Finite R (M ⧸ J • (⊤ : Submodule S M)) := .trans (S ⧸ J) _
  let f : (M ⧸ J • (⊤ : Submodule S M)) →ₗ[S] M ⧸ P :=
    (Submodule.Quotient.restrictScalarsEquiv S P).toLinearMap ∘ₗ Submodule.factor hle
  have hf : Function.Surjective f :=
    (Submodule.Quotient.restrictScalarsEquiv S P).surjective.comp (Submodule.factor_surjective hle)
  exact .of_surjective (f.restrictScalars R) hf

end Finiteness

section Support

open PrimeSpectrum

variable (S M : Type*) [CommRing S] [AddCommGroup M] [Module S M] [Module.Finite S M]

/-- The support of a finite module is homeomorphic to the spectrum of the quotient by its
annihilator. -/
noncomputable def quotientAnnihilatorHomeomorphSupport :
    PrimeSpectrum (S ⧸ annihilator S M) ≃ₜ support S M :=
  (quotientHomeomorphZeroLocus _).trans (.setCongr support_eq_zeroLocus.symm)

variable {S M}

/-- The homeomorphism sends a prime of the quotient to its preimage. -/
@[simp]
theorem quotientAnnihilatorHomeomorphSupport_apply_coe
    (x : PrimeSpectrum (S ⧸ annihilator S M)) :
    (quotientAnnihilatorHomeomorphSupport S M x : PrimeSpectrum S) =
      comap (Ideal.Quotient.mk _) x := by
  simp [quotientAnnihilatorHomeomorphSupport]

/-- The homeomorphism is compatible with the maps to the spectrum of a base ring. -/
theorem comap_quotientAnnihilatorHomeomorphSupport {R : Type*} [CommSemiring R] [Algebra R S]
    (x : PrimeSpectrum (S ⧸ annihilator S M)) :
    comap (algebraMap R S) (quotientAnnihilatorHomeomorphSupport S M x) =
      comap (algebraMap R _) x := by
  ext
  simp

end Support

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]

open PrimeSpectrum

/-- For a module finite over the base, the image of its support under contraction is exactly
its support over the base, even when the algebra acting on it is not finite. -/
theorem image_comap_support_of_finite [Module.Finite R M] :
    comap (algebraMap R S) '' support S M = support R M := by
  let A := R ⧸ annihilator R M
  let B := S ⧸ annihilator S M
  have : Module.Finite S M := .of_restrictScalars_finite R S M
  have : (annihilator S M).LiesOver (annihilator R M) := ⟨comap_annihilator.symm⟩
  have : Algebra.IsIntegral R B := isIntegral_quotient_annihilator R S M
  have : Algebra.IsIntegral A B := .tower_top R
  have hsurj := Algebra.IsIntegral.comap_surjective A B
  calc
    _ = Set.range (comap (algebraMap R B)) := by
      rw [support_eq_zeroLocus, ← range_comap_quotientMk_eq_zeroLocus, ← Set.range_comp,
        IsScalarTower.algebraMap_eq R S B, comap_comp]
      rfl
    _ = Set.range (comap (algebraMap R A)) := by
      rw [IsScalarTower.algebraMap_eq R A B, comap_comp, hsurj.range_comp]
    _ = _ := (range_comap_quotientMk_eq_zeroLocus _).trans support_eq_zeroLocus.symm

/-- Restricting scalars preserves support dimension when the module is finite over the base. -/
theorem supportDim_eq_of_restrictScalars_finite [Module.Finite R M] :
    supportDim S M = supportDim R M := by
  have : Module.Finite S M := .of_restrictScalars_finite R S M
  have : (annihilator S M).LiesOver (annihilator R M) := ⟨comap_annihilator.symm⟩
  have := isIntegral_quotient_annihilator R S M
  have : Algebra.IsIntegral (R ⧸ annihilator R M) (S ⧸ annihilator S M) := .tower_top R
  rw [supportDim_eq_ringKrullDim_quotient_annihilator,
    supportDim_eq_ringKrullDim_quotient_annihilator]
  exact TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul

/-- A finite-dimensional domain acting on a finite base module acts faithfully if the base
support has dimension at least that of the domain. -/
theorem faithfulSMul_of_ringKrullDim_le_supportDim
    [Module.Finite R M] [IsDomain S] [FiniteRingKrullDim S]
    (hdim : ringKrullDim S ≤ supportDim R M) : FaithfulSMul S M := by
  have : Module.Finite S M := .of_restrictScalars_finite R S M
  rw [← supportDim_eq_of_restrictScalars_finite R S M,
    supportDim_eq_ringKrullDim_quotient_annihilator] at hdim
  have hinj := (RingHom.injective_iff_ringKrullDim_le_of_surjective
    (Ideal.Quotient.mk (annihilator S M)) Ideal.Quotient.mk_surjective).2 hdim
  apply annihilator_eq_bot.mp
  simpa only [Ideal.mk_ker] using (RingHom.injective_iff_ker_eq_bot _).1 hinj

/-- If the base module is Noetherian and its support has dimension at least that of the
finite-dimensional acting domain, the domain is finite over the base and acts faithfully. -/
theorem finite_and_faithfulSMul_of_ringKrullDim_le_supportDim
    [IsNoetherian R M] [IsDomain S] [FiniteRingKrullDim S]
    (hdim : ringKrullDim S ≤ supportDim R M) : Module.Finite R S ∧ FaithfulSMul S M := by
  have hfaith := faithfulSMul_of_ringKrullDim_le_supportDim R S M hdim
  have hann := annihilator_eq_bot.mpr hfaith
  have : IsNoetherian R (S ⧸ annihilator S M) := isNoetherian_quotient_annihilator R S M
  have hfin := IsNoetherian.finite R (S ⧸ annihilator S M)
  rw [hann] at hfin
  exact ⟨Module.Finite.equiv (AlgEquiv.quotientBot R S).toLinearEquiv, hfaith⟩

/-- A finite-dimensional domain acting on a Noetherian module faithful over the base
is finite over the base and acts faithfully if its dimension is at most that of the base. -/
theorem finite_and_faithfulSMul_of_ringKrullDim_le
    [IsDomain S] [FiniteRingKrullDim S] [IsNoetherian R M] [FaithfulSMul R M]
    (hdim : ringKrullDim S ≤ ringKrullDim R) : Module.Finite R S ∧ FaithfulSMul S M := by
  have hs : supportDim R M = ringKrullDim R := by
    rw [supportDim_eq_ringKrullDim_quotient_annihilator,
      annihilator_eq_bot.mpr (inferInstance : FaithfulSMul R M)]
    exact (RingEquiv.quotientBot R).ringKrullDim
  exact finite_and_faithfulSMul_of_ringKrullDim_le_supportDim R S M (hdim.trans_eq hs.symm)

end Module
