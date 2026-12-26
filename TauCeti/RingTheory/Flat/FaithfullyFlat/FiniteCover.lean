/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.Flat.Pi

/-!
# Finite subcovers of fppf covers of an affine scheme

A flat ring map of finite presentation is open on prime spectra, and `Spec R` is quasi-compact. So
if flat `R`-algebras `Bₚ` of finite presentation have spectra jointly covering `Spec R`, finitely
many of them already do, and the product of these is a faithfully flat `R`-algebra. This replaces
an fppf cover, in particular an étale cover, of `Spec R` by a single faithfully flat algebra.

## Main results

* `PrimeSpectrum.exists_finset_forall_exists_mem_range_comap`: finitely many members of an fppf
  cover already cover.
* `Module.FaithfullyFlat.pi_of_forall_exists_mem_range_comap`: a flat product of algebras which
  jointly cover the base is faithfully flat.
* `Module.FaithfullyFlat.exists_finset_pi`: finitely many members of an fppf cover have faithfully
  flat product.
-/

public section

/-- **An fppf cover of `Spec R` has a finite subcover.** Let `B i` be flat `R`-algebras of finite
presentation such that every prime of `R` lies in the image of some `Spec (B i)`. Then this holds
with `i` in some finite set `t` of indices. -/
theorem PrimeSpectrum.exists_finset_forall_exists_mem_range_comap {R ι : Type*} [CommRing R]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, Module.Flat R (B i)]
    [∀ i, Algebra.FinitePresentation R (B i)]
    (hB : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B i)))) :
    ∃ t : Finset ι, ∀ p : PrimeSpectrum R, ∃ i : t,
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B i))) := by
  have hopen (i) : IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R (B i)))) :=
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    fun p _ ↦ Set.mem_iUnion.mpr (hB p)
  refine ⟨t, fun p ↦ ?_⟩
  obtain ⟨i, hi, hp⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
  exact ⟨⟨i, hi⟩, hp⟩

/-- **A product of flat algebras which jointly cover the base is faithfully flat.** If every prime
of `R` lies in the image of some `Spec (B i)`, and `∏ i, B i` is flat over `R`, which is automatic
for a finite family of flat algebras, then `∏ i, B i` is faithfully flat. -/
theorem Module.FaithfullyFlat.pi_of_forall_exists_mem_range_comap {R ι : Type*} [CommRing R]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [Module.Flat R (∀ i, B i)]
    (hB : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B i)))) :
    Module.FaithfullyFlat R (∀ i, B i) :=
  .of_comap_surjective fun p ↦
    have ⟨i, x, hx⟩ := hB p
    ⟨PrimeSpectrum.comap (Pi.evalRingHom B i) x, hx⟩

/-- **An fppf cover of `Spec R` has a finite subfamily with faithfully flat product.** Let `B i` be
flat `R`-algebras of finite presentation such that every prime of `R` lies in the image of some
`Spec (B i)`. Then `∏ i ∈ t, B i` is faithfully flat over `R` for some finite set `t` of
indices. -/
theorem Module.FaithfullyFlat.exists_finset_pi {R ι : Type*} [CommRing R] (B : ι → Type*)
    [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)] [∀ i, Module.Flat R (B i)]
    [∀ i, Algebra.FinitePresentation R (B i)]
    (hB : ∀ p : PrimeSpectrum R, ∃ i, p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B i)))) :
    ∃ t : Finset ι, Module.FaithfullyFlat R (∀ i : t, B i) :=
  have ⟨t, ht⟩ := PrimeSpectrum.exists_finset_forall_exists_mem_range_comap B hB
  ⟨t, .pi_of_forall_exists_mem_range_comap (fun i : t ↦ B i) ht⟩
