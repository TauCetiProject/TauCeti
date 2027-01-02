/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Flat covers of an affine scheme

A flat ring map of finite presentation is open on prime spectra, and `Spec R` is quasi-compact. So
if flat `R`-algebras `Bₚ` of finite presentation have spectra jointly covering `Spec R`, finitely
many of them already do, and the product of these is a faithfully flat `R`-algebra. This replaces
an fppf cover, in particular an étale cover, of `Spec R` by a single faithfully flat algebra.

That the spectrum of one flat algebra covers `Spec R` can be tested on geometric points: it suffices
that the algebra has a point over an algebraic closure of every residue field of `R`.

## Main results

* `PrimeSpectrum.exists_finset_forall_exists_mem_range_comap`: finitely many members of an fppf
  cover already cover.
* `Module.FaithfullyFlat.exists_finset_pi`: finitely many members of an fppf cover have faithfully
  flat product.
* `Module.FaithfullyFlat.of_nonempty_algHom_algebraicClosure`: a flat algebra with a point over
  every geometric point of `Spec R` is faithfully flat.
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
  ⟨t, RingHom.faithfullyFlat_algebraMap_iff.mp <|
    (TauCeti.faithfullyFlat_pi_iff fun i : t ↦ algebraMap R (B i)).mpr
      ⟨fun _ ↦ RingHom.flat_algebraMap_iff.mpr inferInstance, ht⟩⟩

/-- **Faithful flatness by geometric points.** A flat `R`-algebra `S` is faithfully flat if, for
every prime `P` of `R`, it has a point with values in an algebraic closure of the residue field of
`P`. No finiteness of `S` is assumed. -/
theorem Module.FaithfullyFlat.of_nonempty_algHom_algebraicClosure {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] [Module.Flat R S]
    (h : ∀ P : PrimeSpectrum R, Nonempty (S →ₐ[R] AlgebraicClosure P.asIdeal.ResidueField)) :
    Module.FaithfullyFlat R S := by
  refine .of_comap_surjective fun P ↦ ?_
  obtain ⟨f⟩ := h P
  exact ⟨⟨_, RingHom.ker_isPrime (f : S →+* AlgebraicClosure P.asIdeal.ResidueField)⟩,
    PrimeSpectrum.ext f.comap_ker_eq_of_residueField⟩
