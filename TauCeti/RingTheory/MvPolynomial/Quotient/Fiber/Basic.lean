/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.RingTheory.MvPolynomial.Quotient.Basic
import TauCeti.RingTheory.Localization.Ideal

/-!
# Fibres of polynomial ideals

`Ideal.fiberIdeal` extends a polynomial ideal to the residue field at a prime
of the coefficient ring.

A system of polynomial equations cuts out the empty scheme precisely when it does so
on every residue-field fibre. In particular this detects whether the partial derivatives
generate the unit ideal on a hypersurface over an arbitrary base ring.
-/

public section

namespace Ideal

open MvPolynomial

section

variable {A σ : Type*} [CommRing A] (I : Ideal (MvPolynomial σ A)) (p : PrimeSpectrum A)

/-- The extension of a polynomial ideal to the residue field at a parameter prime. -/
noncomputable def fiberIdeal : Ideal (MvPolynomial σ p.asIdeal.ResidueField) :=
  I.map (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField))

theorem fiberIdeal_def :
    I.fiberIdeal p = I.map (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField)) := (rfl)

/-- The specialization of a member of the ideal belongs to its fibre. -/
@[simp]
theorem map_mem_fiberIdeal {f : MvPolynomial σ A} (hf : f ∈ I) :
    MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) f ∈ I.fiberIdeal p :=
  Ideal.mem_map_of_mem _ hf

variable {I} in
/-- Taking fibres preserves inclusion of ideals. -/
theorem fiberIdeal_mono {J : Ideal (MvPolynomial σ A)} (h : I ≤ J) :
    I.fiberIdeal p ≤ J.fiberIdeal p :=
  Ideal.map_mono h

/-- A fibre lies in `J` exactly when the contraction of `J` contains the original ideal. -/
theorem fiberIdeal_le_iff {J : Ideal (MvPolynomial σ p.asIdeal.ResidueField)} :
    I.fiberIdeal p ≤ J ↔ I ≤ J.comap (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField)) :=
  Ideal.map_le_iff_le_comap

@[simp]
theorem fiberIdeal_bot : (⊥ : Ideal (MvPolynomial σ A)).fiberIdeal p = ⊥ :=
  Ideal.map_bot

@[simp]
theorem fiberIdeal_top : (⊤ : Ideal (MvPolynomial σ A)).fiberIdeal p = ⊤ :=
  Ideal.map_top _

/-- Specializing a generating set gives generators of the fibre. -/
theorem fiberIdeal_span (G : Set (MvPolynomial σ A)) :
    (span G).fiberIdeal p =
      span (MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) '' G) := by
  rw [fiberIdeal_def, map_span]

/-- Extending the fibre along a residue-field map specializes the original ideal
along the composite coefficient map. -/
theorem map_fiberIdeal {B : Type*} [CommRing B] (ψ : p.asIdeal.ResidueField →+* B) :
    (I.fiberIdeal p).map (MvPolynomial.map ψ) =
      I.map (MvPolynomial.map (ψ.comp (algebraMap A p.asIdeal.ResidueField))) := by
  rw [fiberIdeal_def, Ideal.map_map]
  exact congrArg (fun f ↦ I.map f) (RingHom.ext fun _ ↦ MvPolynomial.map_map _ _ _)

/-- **Clearing denominators in a fibre.** Every element `g` of the fibre of `I` at `p` becomes
the specialization of an element of `I` after multiplication by the image of some `r ∉ p`, which is
a unit of the residue field. -/
theorem exists_map_eq_C_mul_of_mem_fiberIdeal {g : MvPolynomial σ p.asIdeal.ResidueField}
    (hg : g ∈ I.fiberIdeal p) :
    ∃ f ∈ I, ∃ r ∉ p.asIdeal, MvPolynomial.map (algebraMap A p.asIdeal.ResidueField) f =
      C (algebraMap A p.asIdeal.ResidueField r) * g := by
  -- Lift `g` to the local ring at `p` and clear its denominators there.
  let L := Localization.AtPrime p.asIdeal
  let ρ := IsLocalRing.residue L
  have hρ : ρ.comp (algebraMap A L) = algebraMap A p.asIdeal.ResidueField := by
    simp only [ρ, ← IsLocalRing.ResidueField.algebraMap_eq]
    exact (IsScalarTower.algebraMap_eq A L p.asIdeal.ResidueField).symm
  have hJ : I.fiberIdeal p =
      (I.map (MvPolynomial.map (algebraMap A L))).map (MvPolynomial.map ρ) := by
    rw [Ideal.map_map, fiberIdeal_def, ← hρ]
    exact congrArg (I.map ·) (RingHom.ext fun f ↦ (MvPolynomial.map_map _ _ f).symm)
  rw [hJ] at hg
  obtain ⟨g', hg', rfl⟩ := (Ideal.mem_map_iff_of_surjective _
    (map_surjective _ IsLocalRing.residue_surjective)).1 hg
  obtain ⟨r, hr, h⟩ := exists_map_eq_C_mul_of_subset_map (M := p.asIdeal.primeCompl)
    (Set.finite_singleton g') (Set.singleton_subset_iff.2 hg')
  obtain ⟨f, hf, hfg⟩ := h g' rfl
  refine ⟨f, hf, r, hr, ?_⟩
  rw [← hρ, ← MvPolynomial.map_map, hfg, map_mul, map_C, RingHom.comp_apply]

end

/-- A polynomial ideal is the unit ideal exactly when its image over the residue
field at every prime of the coefficient ring is the unit ideal. -/
theorem eq_top_iff_forall_fiberIdeal_eq_top {R ι : Type*} [CommRing R]
    (I : Ideal (MvPolynomial ι R)) :
    I = ⊤ ↔ ∀ p : PrimeSpectrum R, I.fiberIdeal p = ⊤ := by
  refine ⟨fun h p ↦ by rw [h, fiberIdeal_top], fun h ↦ ?_⟩
  by_contra hI
  let S := MvPolynomial ι R ⧸ I
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨q⟩ := (inferInstance : Nonempty (PrimeSpectrum S))
  let p := PrimeSpectrum.comap (algebraMap R S) q
  have := (p.nontrivial_iff_mem_rangeComap (S := S)).mpr ⟨q, rfl⟩
  let e := I.tensorQuotientMvPolynomialEquiv (B := p.asIdeal.ResidueField)
  exact Ideal.Quotient.nontrivial_iff.mp e.symm.toEquiv.nontrivial (h p)

end Ideal
