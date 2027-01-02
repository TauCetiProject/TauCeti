/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.RingTheory.Algebraic.Basic

/-!
# Contracting maximal ideals with algebraic residue fields

Let `K` be a field. If `φ : A → B` is a `K`-algebra map and `m` is a prime ideal of `B` whose
quotient `B ⧸ m` is algebraic over `K`, then the contraction of `m` along `φ` is a maximal
ideal of `A`, even when `A` is not itself of finite type. So a `K`-algebra map into an algebra all
of whose residue fields at maximal ideals are algebraic over `K` induces a contravariant map on
maximal spectra, `AlgHom.maximalSpectrumComap`.

This covers affinoid and dagger algebras, whose residue fields at maximal ideals are finite over the
ground field: the affinoid form is `TauCeti.IsAffinoidAlgebra.maximalSpectrumComap`, and dagger
algebras provide the residue-field hypothesis as an instance.

## Main definitions

* `AlgHom.maximalSpectrumComap φ`: the map `MaximalSpectrum B → MaximalSpectrum A` induced by
  `φ : A →ₐ[K] B`, when every residue field of `B` at a maximal ideal is algebraic over `K`.

## Main results

* `AlgHom.comap_isMaximal_of_isAlgebraic`: the contraction of a prime ideal with quotient algebraic
  over `K` is maximal.
* `AlgHom.isAlgebraic_quotient_of_surjective`: algebraicity of the residue fields at maximal ideals
  passes to the target of a surjective algebra map.
-/

public section

variable {K A B C : Type*} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C]

namespace AlgHom

/-- A `K`-algebra map contracts a prime ideal whose quotient is algebraic over the field `K` to a
maximal ideal. The source algebra is arbitrary, and need not be commutative. -/
theorem comap_isMaximal_of_isAlgebraic {A : Type*} [Ring A] [Algebra K A] (φ : A →ₐ[K] B)
    (m : Ideal B) [m.IsPrime] [Algebra.IsAlgebraic K (B ⧸ m)] :
    (m.comap (φ : A →+* B)).IsMaximal := by
  -- The contraction is the kernel of the map `A → B ⧸ m` into a domain algebraic over `K`.
  have hker : RingHom.ker ((Ideal.Quotient.mkₐ K m).comp φ : A →+* B ⧸ m) =
      m.comap (φ : A →+* B) := by
    ext
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  exact hker ▸ ((Ideal.Quotient.mkₐ K m).comp φ).ker_isMaximal_of_isAlgebraic

/-- If the residue fields of `A` at its maximal ideals are algebraic over `R`, then so are those of
the image of a surjective `R`-algebra map `φ : A → B`. -/
theorem isAlgebraic_quotient_of_surjective {R : Type*} [CommRing R] [Algebra R A] [Algebra R B]
    [∀ x : MaximalSpectrum A, Algebra.IsAlgebraic R (A ⧸ x.asIdeal)] (φ : A →ₐ[R] B)
    (hφ : Function.Surjective φ) (y : MaximalSpectrum B) :
    Algebra.IsAlgebraic R (B ⧸ y.asIdeal) where
  isAlgebraic b := by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, rfl⟩ := hφ b
    have hx : (y.asIdeal.comap (φ : A →+* B)).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective (φ : A →+* B) hφ
    have ha := Algebra.IsAlgebraic.isAlgebraic (R := R)
      (Ideal.Quotient.mk (MaximalSpectrum.asIdeal ⟨_, hx⟩) a)
    exact ha.algHom (Ideal.quotientMapₐ y.asIdeal φ le_rfl)

/-- The contravariant map on maximal spectra induced by a `K`-algebra map `φ : A → B`, when every
residue field of `B` at a maximal ideal is algebraic over `K`: a maximal ideal of `B` is sent to its
contraction along `φ`. -/
def maximalSpectrumComap (φ : A →ₐ[K] B)
    [∀ y : MaximalSpectrum B, Algebra.IsAlgebraic K (B ⧸ y.asIdeal)] :
    MaximalSpectrum B → MaximalSpectrum A :=
  fun y ↦ ⟨y.asIdeal.comap (φ : A →+* B), φ.comap_isMaximal_of_isAlgebraic y.asIdeal⟩

variable [∀ y : MaximalSpectrum B, Algebra.IsAlgebraic K (B ⧸ y.asIdeal)]

@[simp]
theorem maximalSpectrumComap_asIdeal (φ : A →ₐ[K] B) (y : MaximalSpectrum B) :
    (φ.maximalSpectrumComap y).asIdeal = y.asIdeal.comap (φ : A →+* B) :=
  (rfl)

@[simp]
theorem maximalSpectrumComap_id : (AlgHom.id K B).maximalSpectrumComap = id :=
  funext fun y ↦ MaximalSpectrum.ext (Ideal.comap_id y.asIdeal)

@[simp]
theorem maximalSpectrumComap_comp [∀ z : MaximalSpectrum C, Algebra.IsAlgebraic K (C ⧸ z.asIdeal)]
    (φ : A →ₐ[K] B) (χ : B →ₐ[K] C) :
    (χ.comp φ).maximalSpectrumComap = φ.maximalSpectrumComap ∘ χ.maximalSpectrumComap :=
  funext fun _ ↦ MaximalSpectrum.ext (Ideal.comap_comapₐ φ χ).symm

end AlgHom
