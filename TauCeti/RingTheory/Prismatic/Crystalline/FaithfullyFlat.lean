/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.Crystalline.Basis
public import TauCeti.RingTheory.Prismatic.Crystalline.Retraction
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Faithful flatness on the special fibre of the twisted prism map

The Frobenius map between the two thickenings is surjective on spectra:
composition with reduction in the opposite direction induces the identity.
Consequently the flatness hypothesis of Bhatt–Scholze, Construction 6.1
already gives faithful flatness. The last arrow is faithfully flat unconditionally
for an oriented transversal prism.
-/

public section

namespace TauCeti.Prism

open periodPDEnvelopeOfIdeal

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]
  (P : Prism p A)

local notation "I" => Ideal.span {(p : A)} ⊔ P.ideal
local notation "K" => Ideal.span {(p : A)} ⊔ P.ideal ^ p

/-- On spectra, the inverse to the thickening Frobenius is induced by the
quotient map in the opposite direction. -/
theorem comap_frobeniusModIdealPow_bijective :
    Function.Bijective (PrimeSpectrum.comap P.frobeniusModIdealPow) := by
  have hl : K ≤ I := sup_le_sup_left (Ideal.pow_le_self hp.out.ne_zero) _
  let g := PrimeSpectrum.comap (Ideal.Quotient.factor hl)
  suffices Function.LeftInverse g (PrimeSpectrum.comap P.frobeniusModIdealPow) ∧
      Function.RightInverse g (PrimeSpectrum.comap P.frobeniusModIdealPow) from
    ⟨this.1.injective, this.2.surjective⟩
  constructor
  · intro x
    apply PrimeSpectrum.ext
    ext a
    change P.frobeniusModIdealPow (Ideal.Quotient.factor hl a) ∈ x.asIdeal ↔ _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.factor_mk, frobeniusModIdealPow_mk, map_pow,
      x.isPrime.pow_mem_iff_mem p hp.out.pos]
  · intro x
    apply PrimeSpectrum.ext
    ext a
    change Ideal.Quotient.factor hl (P.frobeniusModIdealPow a) ∈ x.asIdeal ↔ _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [frobeniusModIdealPow_mk, Ideal.Quotient.factor_mk, map_pow,
      x.isPrime.pow_mem_iff_mem p hp.out.pos]

/-- Flatness of this relative Frobenius suffices for faithful flatness. -/
theorem faithfullyFlat_frobeniusModIdealPow (hf : P.frobeniusModIdealPow.Flat) :
    P.frobeniusModIdealPow.FaithfullyFlat :=
  RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    ⟨hf, P.comap_frobeniusModIdealPow_bijective.surjective⟩

variable [Algebra ℤ_[p] A] {P}

namespace Orientation

variable (d : P.Orientation)

/-- Faithful flatness of the map from the thickening to the PD envelope modulo `p`. -/
theorem faithfullyFlat_toPDMod (h : P.IsTransversal) : d.toPDMod.FaithfullyFlat := by
  apply RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
  refine ⟨?_, fun x ↦ ⟨PrimeSpectrum.comap h.pdRetraction x, ?_⟩⟩
  · let := d.toPDMod.toAlgebra
    have := d.free_toPDMod h
    exact Module.Flat.of_free
  · rw [← PrimeSpectrum.comap_comp_apply,
      show h.pdRetraction.comp d.toPDMod = RingHom.id _ from
        RingHom.ext (h.pdRetraction_leftInverse d), PrimeSpectrum.comap_id]

/-- After killing the orientation, the remainder of the mod-`p` factorization
is faithfully flat. -/
theorem faithfullyFlat_toPDMod_comp (h : P.IsTransversal) (hf : P.frobeniusModIdealPow.Flat) :
    (d.toPDMod.comp P.frobeniusModIdealPow).FaithfullyFlat :=
  RingHom.FaithfullyFlat.stableUnderComposition _ _
    (P.faithfullyFlat_frobeniusModIdealPow hf) (d.faithfullyFlat_toPDMod h)

end Orientation

end TauCeti.Prism
