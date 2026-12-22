/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.LinearAlgebra.TensorProduct.Homology.Basic
public import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.Free
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.Extensions

/-!
# The surjectivity locus for homology base change

The residue-field base change map for the homology of a complex is surjective precisely on
the free locus of the cokernel of the outgoing differential. When the relevant terms are
finite projective, this gives a principal neighbourhood on which homology commutes with
arbitrary extension of scalars. At such a prime, homology is free exactly when the cokernel of
the incoming differential is, which is the surjectivity condition one degree lower.

## References

* R. Hartshorne, *Algebraic Geometry*, Theorem III.12.11.
-/

public section

open TensorProduct PrimeSpectrum

namespace LinearMap

variable {R M N P : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

/-- The kernel comparison at a prime is surjective exactly when the cokernel is free at
that prime. -/
theorem surjective_tensorKer_residueField_iff_mem_freeLocus
    [Module.Finite R M] [Module.Finite R N] [Module.Flat R N]
    (f : M →ₗ[R] N) (p : PrimeSpectrum R) :
    Function.Surjective (f.tensorKer p.asIdeal.ResidueField p.asIdeal.ResidueField) ↔
      p ∈ Module.freeLocus R (N ⧸ range f) := by
  let A := Localization.AtPrime p.asIdeal
  let k := p.asIdeal.ResidueField
  let i := (range f).subtype
  let q := (range f).mkQ
  have hq : Function.Surjective (q.baseChange A) :=
    lTensor_surjective A (range f).mkQ_surjective
  have hex : Function.Exact (i.baseChange A) (q.baseChange A) :=
    lTensor_exact A (exact_subtype_mkQ (range f)) (range f).mkQ_surjective
  have hi : Function.Injective (i.baseChange A) :=
    Module.Flat.lTensor_preserves_injective_linearMap i (range f).injective_subtype
  have : Module.Free A (A ⊗[R] N) := Module.free_of_flat_of_isLocalRing
  rw [surjective_tensorKer_iff, ← i.injective_lTensor_baseChange_iff A k,
    Module.mem_freeLocus_iff_tensor p A]
  exact ⟨Module.free_of_lTensor_residueField_injective _ _ hq hex,
    fun _ ↦ lTensor_injective_of_exact_of_flat _ hq _ hi hex k⟩

variable [Module.Finite R N] [Module.Finite R P]
  {f : M →ₗ[R] N} {g : N →ₗ[R] P} (hfg : g ∘ₗ f = 0)

include hfg

/-- Surjectivity of the homology comparison at a prime is equivalent to freeness of the
localized cokernel of the outgoing differential. -/
theorem homologyBaseChange_surjective_residueField_iff_mem_freeLocus [Module.Flat R P]
    (p : PrimeSpectrum R) :
    Function.Surjective (homologyBaseChange p.asIdeal.ResidueField f g) ↔
      p ∈ Module.freeLocus R (P ⧸ range g) := by
  exact (homologyBaseChange_surjective_iff _ hfg).trans <|
    (surjective_tensorKer_iff _ _ g).symm.trans
      (surjective_tensorKer_residueField_iff_mem_freeLocus g p)

/-- Surjectivity of the homology comparison over a nonzero algebra `K` over the residue field of a
prime does not depend on `K`: it is equivalent to freeness, at that prime, of the cokernel of the
outgoing differential. -/
theorem homologyBaseChange_surjective_iff_mem_freeLocus [Module.Flat R P]
    (p : PrimeSpectrum R) (K : Type*) [CommRing K] [Nontrivial K] [Algebra R K]
    [Algebra p.asIdeal.ResidueField K] [IsScalarTower R p.asIdeal.ResidueField K] :
    Function.Surjective (homologyBaseChange K f g) ↔ p ∈ Module.freeLocus R (P ⧸ range g) := by
  let k := p.asIdeal.ResidueField
  rw [← homologyBaseChange_surjective_residueField_iff_mem_freeLocus hfg p,
    homologyBaseChange_surjective_iff K hfg, homologyBaseChange_surjective_iff k hfg,
    ← injective_lTensor_baseChange_iff _ k K]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective k K _

omit [Module.Finite R P] in
/-- At a prime where the cokernel of the outgoing differential is free, the homology of a complex
is free exactly when the cokernel of the incoming differential is. -/
theorem mem_freeLocus_homology_iff [Module.Flat R P] {p : PrimeSpectrum R}
    (hp : p ∈ Module.freeLocus R (P ⧸ range g)) :
    p ∈ Module.freeLocus R ((ker g).map (range f).mkQ) ↔
      p ∈ Module.freeLocus R (N ⧸ range f) := by
  let A := Localization.AtPrime p.asIdeal
  rw [Module.mem_freeLocus_iff_tensor p A] at hp ⊢
  rw [Module.mem_freeLocus_iff_tensor p A]
  -- The image of `g` is a free direct summand of the last term, locally at `p`.
  have hi : Function.Injective ((range g).subtype.baseChange A) :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (range g).injective_subtype
  have hq : Function.Surjective ((range g).mkQ.baseChange A) :=
    lTensor_surjective A (range g).mkQ_surjective
  have hiq : Function.Exact ((range g).subtype.baseChange A) ((range g).mkQ.baseChange A) :=
    lTensor_exact A (exact_subtype_mkQ (range g)) (range g).mkQ_surjective
  have : Module.Flat A (A ⊗[R] range g) := hiq.flat_left_of_injective_of_surjective hi hq
  have : Module.Free A (A ⊗[R] range g) := Module.free_of_flat_of_isLocalRing
  -- Hence homology is a direct summand, with free complement, of the cokernel of `f`.
  let j := ((ker g).map (range f).mkQ).subtype.baseChange A
  let π := (quotientRangeToRange hfg).baseChange A
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap _ (Submodule.injective_subtype _)
  have hπ : Function.Surjective π := lTensor_surjective A (quotientRangeToRange_surjective hfg)
  have hex : Function.Exact j π :=
    lTensor_exact A (exact_subtype_quotientRangeToRange hfg) (quotientRangeToRange_surjective hfg)
  constructor <;> intro h
  · have := hex.flat_of_injective_of_surjective hj hπ
    exact Module.free_of_flat_of_isLocalRing
  · have := hex.flat_left_of_injective_of_surjective hj hπ
    have := Module.finitePresentation_of_projective A (A ⊗[R] range g)
    have : Module.Finite A (A ⊗[R] (ker g).map (range f).mkQ) := by
      have hfg' := Module.FinitePresentation.fg_ker π hπ
      rw [hex.linearMap_ker_eq] at hfg'
      have := Module.Finite.iff_fg.2 hfg'
      exact Module.Finite.equiv (LinearEquiv.ofInjective j hj).symm
    exact Module.free_of_flat_of_isLocalRing

variable [Module.Projective R P]

/-- The primes where the residue-field homology comparison is surjective form a Zariski
open subset of the spectrum. -/
theorem isOpen_setOf_surjective_homologyBaseChange :
    IsOpen {p : PrimeSpectrum R |
      Function.Surjective (homologyBaseChange p.asIdeal.ResidueField f g)} := by
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  have : Module.FinitePresentation R (P ⧸ range g) :=
    Module.FinitePresentation.quotient (Submodule.fg_range g)
  convert Module.isOpen_freeLocus (R := R) (M := P ⧸ range g) using 1
  exact Set.ext (homologyBaseChange_surjective_residueField_iff_mem_freeLocus hfg)

/-- If the homology comparison is surjective at a prime, there is a principal neighbourhood
of that prime on which the comparison is bijective after any extension of scalars. -/
theorem exists_notMem_bijective_homologyBaseChange (p : PrimeSpectrum R)
    (hp : Function.Surjective (homologyBaseChange p.asIdeal.ResidueField f g)) :
    ∃ a : R, a ∉ p.asIdeal ∧ ∀ (S : Type*) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S a) → Function.Bijective (homologyBaseChange S f g) := by
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  let Q := P ⧸ range g
  have : Module.FinitePresentation R Q :=
    Module.FinitePresentation.quotient (Submodule.fg_range g)
  let T := Localization.AtPrime p.asIdeal
  have : Module.Free T (LocalizedModule p.asIdeal.primeCompl Q) :=
    Module.mem_freeLocus.mp
      ((homologyBaseChange_surjective_residueField_iff_mem_freeLocus hfg p).mp hp)
  obtain ⟨a, ha, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl Q) T
  let A := Localization.Away a
  let e := (IsLocalizedModule.isBaseChange (.powers a) A
    (LocalizedModule.mkLinearMap (.powers a) Q)).equiv
  have : Module.Flat A (A ⊗[R] Q) := Module.Flat.of_linearEquiv e
  let i := (range g).subtype
  let q := (range g).mkQ
  have hi : Function.Injective (i.baseChange A) :=
    Module.Flat.lTensor_preserves_injective_linearMap i (range g).injective_subtype
  have hq : Function.Surjective (q.baseChange A) := lTensor_surjective A (range g).mkQ_surjective
  have hExact : Function.Exact (i.baseChange A) (q.baseChange A) :=
    lTensor_exact A (exact_subtype_mkQ (range g)) (range g).mkQ_surjective
  have : Module.Flat A (A ⊗[R] range g) := hExact.flat_left_of_injective_of_surjective hi hq
  refine ⟨a, ha, fun S _ _ hs ↦ ?_⟩
  let : Algebra A S := (IsLocalization.Away.lift a hs).toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun r ↦
    (IsLocalization.Away.lift_eq a hs r).symm
  -- The two localized short exact sequences have flat right terms.
  refine ⟨(homologyBaseChange_injective_iff S).2 ?_,
    (homologyBaseChange_surjective_iff S hfg).2 ?_⟩
  · let j := ((ker g).map (range f).mkQ).subtype
    let π := quotientRangeToRange hfg
    have hπ : Function.Surjective (π.baseChange A) :=
      lTensor_surjective A (quotientRangeToRange_surjective hfg)
    have hj : Function.Injective (j.baseChange A) :=
      Module.Flat.lTensor_preserves_injective_linearMap j (Submodule.injective_subtype _)
    have hex : Function.Exact (j.baseChange A) (π.baseChange A) :=
      lTensor_exact A (exact_subtype_quotientRangeToRange hfg)
        (quotientRangeToRange_surjective hfg)
    exact (j.injective_lTensor_baseChange_iff A S).mp
      (lTensor_injective_of_exact_of_flat _ hπ _ hj hex S)
  · exact (i.injective_lTensor_baseChange_iff A S).mp
      (lTensor_injective_of_exact_of_flat _ hq _ hi hExact S)

end LinearMap
