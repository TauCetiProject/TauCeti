/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Topology
public import TauCeti.RingTheory.Affinoid.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Jacobson
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Nullstellensatz
public import TauCeti.RingTheory.Spectrum.Maximal.Algebraic

import Mathlib.RingTheory.Ideal.GoingUp
import TauCeti.RingTheory.Spectrum.Maximal.Topology

/-!
# Maximal ideals of affinoid algebras

The residue field at every maximal ideal of an affinoid algebra over a complete ultrametric
field is finite over the ground field. Consequently, an algebra map into an affinoid algebra
contracts maximal ideals to maximal ideals, even when its source is not affinoid. This gives the
contravariant map on maximal spectra used for classical points of affinoid spaces, which is
surjective for integral injective maps; so residue fields of an integral subalgebra of an affinoid
algebra are finite over the ground field as well. A maximal ideal `x` of the source has empty
fibre exactly when it generates the unit ideal of the target
(`TauCeti.IsAffinoidAlgebra.map_asIdeal_eq_top_iff`). Every affinoid algebra is moreover a
Jacobson ring, so its maximal ideals, the classical points, determine every radical ideal: each
prime ideal is the intersection of the maximal ideals containing it. In
particular, `Sp A` is Zariski connected if and only if `A` is nontrivial and has only trivial
idempotents (`TauCeti.IsAffinoidAlgebra.connectedSpace_maximalSpectrum_iff_idempotent`).

The residue-field finiteness is the affinoid form of the Tate-algebra Nullstellensatz proved in
`TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Nullstellensatz`, and the Jacobson property descends
from `TauCeti.MvPowerSeries.isJacobsonRing` along a presentation.
-/

public section

namespace TauCeti

universe u v w

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type v} [CommRing A] [Algebra K A]
  {B : Type w} [CommRing B] [Algebra K B]

namespace IsAffinoidAlgebra

/-- The residue field of a maximal ideal of an affinoid algebra is finite over the ground
field. -/
theorem finite_quotient_of_isMaximal (hA : IsAffinoidAlgebra K A) (m : Ideal A)
    [m.IsMaximal] : Module.Finite K (A ⧸ m) := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  exact _root_.TauCeti.MvPowerSeries.finite_quotient_of_surjective hπ m

/-- **Affinoid algebras are Jacobson rings.** Every prime ideal of an affinoid algebra is the
intersection of the maximal ideals containing it. -/
theorem isJacobsonRing (hA : IsAffinoidAlgebra K A) : IsJacobsonRing A := by
  obtain ⟨n, π, hπ⟩ := (isAffinoidAlgebra_iff K A).mp hA
  exact isJacobsonRing_of_surjective ⟨π.toRingHom, hπ⟩

/-- The residue fields of an affinoid algebra at its maximal ideals are algebraic over the ground
field. -/
theorem isAlgebraic_quotient (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) :
    Algebra.IsAlgebraic K (A ⧸ x.asIdeal) :=
  have := hA.finite_quotient_of_isMaximal x.asIdeal
  inferInstance

/-- An algebra map into an affinoid algebra contracts a maximal ideal to a maximal ideal.
The source algebra need not itself be affinoid. -/
theorem comap_isMaximal (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B) (m : Ideal B)
    [m.IsMaximal] : (m.comap (f : A →+* B)).IsMaximal :=
  have := hB.isAlgebraic_quotient ⟨m, inferInstance⟩
  f.comap_isMaximal_of_isAlgebraic m

/-- The contravariant map on maximal spectra induced by an algebra map whose target is
affinoid: `AlgHom.maximalSpectrumComap`, for the residue fields of `B` algebraic over `K`. -/
def maximalSpectrumComap (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B) :
    MaximalSpectrum B → MaximalSpectrum A :=
  have := hB.isAlgebraic_quotient
  f.maximalSpectrumComap

/-- The affinoid map on maximal spectra is `AlgHom.maximalSpectrumComap`, with the residue fields
of `B` algebraic over `K` by `IsAffinoidAlgebra.isAlgebraic_quotient`. -/
theorem maximalSpectrumComap_eq (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B) :
    hB.maximalSpectrumComap f = (have := hB.isAlgebraic_quotient; f.maximalSpectrumComap) :=
  (rfl)

@[simp]
theorem maximalSpectrumComap_asIdeal (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B)
    (x : MaximalSpectrum B) :
    (hB.maximalSpectrumComap f x).asIdeal = x.asIdeal.comap (f : A →+* B) :=
  have := hB.isAlgebraic_quotient
  f.maximalSpectrumComap_asIdeal x

@[simp]
theorem maximalSpectrumComap_id (hA : IsAffinoidAlgebra K A) :
    hA.maximalSpectrumComap (AlgHom.id K A) = id :=
  have := hA.isAlgebraic_quotient
  AlgHom.maximalSpectrumComap_id

@[simp]
theorem maximalSpectrumComap_comp {C : Type*} [CommRing C] [Algebra K C]
    (hB : IsAffinoidAlgebra K B) (hC : IsAffinoidAlgebra K C)
    (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    hC.maximalSpectrumComap (g.comp f) =
      hB.maximalSpectrumComap f ∘ hC.maximalSpectrumComap g :=
  have := hB.isAlgebraic_quotient
  have := hC.isAlgebraic_quotient
  AlgHom.maximalSpectrumComap_comp f g

/-- A surjective algebra map into an affinoid algebra induces an injective map on maximal
spectra. -/
theorem maximalSpectrumComap_injective (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B)
    (hf : Function.Surjective f) : Function.Injective (hB.maximalSpectrumComap f) := by
  intro x y hxy
  apply MaximalSpectrum.ext
  exact Ideal.comap_injective_of_surjective (f : A →+* B) hf
    (by simpa using congrArg MaximalSpectrum.asIdeal hxy)

/-- A maximal ideal `y` of an affinoid algebra `B` lies over a maximal ideal `x` of `A` under an
algebra map `f : A → B` if and only if `y` contains the extended ideal `x B`. -/
theorem maximalSpectrumComap_eq_iff (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B)
    {x : MaximalSpectrum A} {y : MaximalSpectrum B} :
    hB.maximalSpectrumComap f y = x ↔ x.asIdeal.map (f : A →+* B) ≤ y.asIdeal := by
  rw [Ideal.map_le_iff_le_comap]
  refine ⟨fun h ↦ ?_, fun h ↦ MaximalSpectrum.ext ?_⟩
  · rw [← h, maximalSpectrumComap_asIdeal]
  · rw [maximalSpectrumComap_asIdeal]
    exact (x.isMaximal.eq_of_le (Ideal.comap_ne_top _ y.isMaximal.ne_top) h).symm

/-- **Empty fibres of maps of maximal spectra.** For an algebra map `f : A → B` into an affinoid
algebra and a maximal ideal `x` of `A`, the extended ideal `x B` is the unit ideal if and only if
no maximal ideal of `B` lies over `x`. -/
theorem map_asIdeal_eq_top_iff (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B)
    (x : MaximalSpectrum A) :
    x.asIdeal.map (f : A →+* B) = ⊤ ↔ x ∉ Set.range (hB.maximalSpectrumComap f) := by
  refine ⟨fun h ⟨y, hy⟩ ↦ y.isMaximal.ne_top (top_le_iff.mp ?_), fun h ↦ by_contra fun hne ↦ ?_⟩
  · exact h ▸ (hB.maximalSpectrumComap_eq_iff f).mp hy
  · -- A maximal ideal containing `x B` lies over `x`.
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact h ⟨⟨m, hm⟩, (hB.maximalSpectrumComap_eq_iff f).mpr hle⟩

/-- An integral injective algebra map into an affinoid algebra induces a surjective map on maximal
spectra. -/
theorem maximalSpectrumComap_surjective (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B)
    (hf : f.toRingHom.IsIntegral) (hfi : Function.Injective f) :
    Function.Surjective (hB.maximalSpectrumComap f) := by
  algebraize [f.toRingHom]
  let _ : Algebra.IsIntegral A B := ⟨hf⟩
  intro x
  obtain ⟨m, hm, hmcomap⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (R := A) (S := B) x.asIdeal (by
    have hinj : Function.Injective (algebraMap A B) := hfi
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le)
  refine ⟨⟨m, hm⟩, ?_⟩
  apply MaximalSpectrum.ext
  rw [maximalSpectrumComap_asIdeal]
  exact hmcomap

/-- The residue field of a maximal ideal of `A` is finite over the ground field when `A` maps
integrally and injectively into an affinoid algebra, since the ideal lies under a maximal ideal
of the affinoid algebra. The source algebra need not itself be affinoid. -/
theorem finite_quotient_of_isIntegral (hB : IsAffinoidAlgebra K B) (f : A →ₐ[K] B)
    (hf : f.toRingHom.IsIntegral) (hfi : Function.Injective f) (m : Ideal A) [m.IsMaximal] :
    Module.Finite K (A ⧸ m) := by
  obtain ⟨y, hy⟩ := hB.maximalSpectrumComap_surjective f hf hfi ⟨m, inferInstance⟩
  obtain rfl : y.asIdeal.comap (f : A →+* B) = m := by
    simpa using congrArg MaximalSpectrum.asIdeal hy
  have := hB.finite_quotient_of_isMaximal y.asIdeal
  exact Module.Finite.of_injective (Ideal.quotientMapₐ y.asIdeal f le_rfl).toLinearMap
    Ideal.quotientMap_injective

/-- **Zariski connectedness criterion for affinoid spectra.** The classical spectrum `Sp A` of an
affinoid algebra is connected in the Zariski topology if and only if `A` is nontrivial and its only
idempotents are `0` and `1`. -/
theorem connectedSpace_maximalSpectrum_iff_idempotent
    (hA : IsAffinoidAlgebra K A) :
    ConnectedSpace (MaximalSpectrum A) ↔
      Nontrivial A ∧ ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1 := by
  have := hA.isJacobsonRing
  rcases subsingleton_or_nontrivial A with hsub | hnt
  · have : IsEmpty (MaximalSpectrum A) := ⟨fun x ↦ x.isMaximal.ne_top (Subsingleton.elim _ _)⟩
    exact ⟨fun h ↦ False.elim (IsEmpty.false h.toNonempty.some),
      fun ⟨hnt, _⟩ ↦ False.elim ((not_nontrivial_iff_subsingleton.mpr hsub) hnt)⟩
  · simp [hnt, MaximalSpectrum.connectedSpace_iff_idempotent (R := A)]

end IsAffinoidAlgebra

end TauCeti
