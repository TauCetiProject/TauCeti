/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.ZMod
import TauCeti.RingTheory.AlgebraicIndependent.Basic
import TauCeti.RingTheory.LocalRing.Etale
import TauCeti.RingTheory.LocalRing.ResidueField.MvPolynomial

/-!
# Lifting finitely generated fields of characteristic `p` to characteristic zero

Let `F` be a finitely generated field extension of `𝔽_p`. This file constructs a flat, formally
smooth `ℤ`-algebra `R` with `R / p ≅ F`. It is a local ring, essentially of finite type over `ℤ`.

As `𝔽_p` is perfect, `F` is finite and separable over `𝔽_p(s)` for some transcendence basis `s`.
The localization `R₀` of the polynomial ring `ℤ[s]` at the prime ideal `(p)` has residue field
`𝔽_p(s)`, and the residue field extension `F / 𝔽_p(s)` lifts to a finite étale extension of `R₀`.

## Main results

* `TauCeti.exists_formallySmooth_int_ker_eq_span`: a finitely generated field extension of `𝔽_p`
  is the reduction modulo `p` of a flat, formally smooth `ℤ`-algebra.

## References

* A. Grothendieck, *Éléments de géométrie algébrique* IV, §17–18, for the lifting of étale
  extensions along a surjection.
* S. Bloch and K. Kato, *p-adic étale cohomology*, Publ. Math. IHÉS **63** (1986), §1, where such
  lifts with their Frobenius endomorphisms are used.
-/

public section

open MvPolynomial

universe u

namespace TauCeti

variable (p : ℕ) [hp : Fact p.Prime] {F : Type u} [Field F] [Algebra (ZMod p) F]

/-- Let `x` be a family in `F`. The residue field of `ℤ[X]` at the kernel of the evaluation at `x`
is `𝔽_p(x)`. So if `F` is finite and separable over `𝔽_p(x)`, it is so over this residue field, for
a suitable algebra structure. -/
private theorem exists_algebra_finite_and_isSeparable {σ : Type*} (x : σ → F)
    [Module.Finite (IntermediateField.adjoin (ZMod p) (Set.range x)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin (ZMod p) (Set.range x)) F] :
    let κ := (RingHom.ker (aeval (R := ℤ) x : MvPolynomial σ ℤ →+* F)).ResidueField
    ∃ _ : Algebra κ F, Module.Finite κ F ∧ Algebra.IsSeparable κ F := by
  intro κ
  have hZ : Function.Surjective (algebraMap ℤ (ZMod p)) := ZMod.intCast_surjective
  let e := residueFieldKerAevalEquiv (R := ℤ) (k := ZMod p)
    (by rw [hZ.range_eq, Subfield.closure_univ]) x
  let _ := ((algebraMap (IntermediateField.adjoin (ZMod p) (Set.range x)) F).comp
    e.toRingHom).toAlgebra
  have he : (algebraMap κ F).comp e.symm.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap _ F) := by
    ext y
    simp [RingHom.algebraMap_toAlgebra]
  exact ⟨inferInstance, .of_equiv_equiv e.symm (.refl F) he, .of_equiv_equiv e.symm (.refl F) he⟩

/-- **Lifting to characteristic zero.** A finitely generated field extension `F` of `𝔽_p` is the
quotient `R / p` of a flat, formally smooth `ℤ`-algebra `R`. -/
theorem exists_formallySmooth_int_ker_eq_span [Algebra.EssFiniteType (ZMod p) F] :
    ∃ (R : Type u) (_ : CommRing R) (π : R →+* F), Algebra.FormallySmooth ℤ R ∧
      Module.Flat ℤ R ∧ Function.Surjective π ∧ RingHom.ker π = Ideal.span {(p : R)} := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (ZMod p) F
  let P := MvPolynomial s ℤ
  let x : s → F := Subtype.val
  let I : Ideal P := RingHom.ker (aeval (R := ℤ) x : P →+* F)
  have : I.IsPrime := isPrime_ker_aeval x
  have hI : I = Ideal.span {(p : P)} := by
    have hZ : RingHom.ker (algebraMap ℤ (ZMod p)) = Ideal.span {(p : ℤ)} :=
      ZMod.ker_intCastRingHom p
    refine (AlgebraicIndependent.ker_aeval_eq_map_C hs.1).trans ?_
    rw [hZ, Ideal.map_span, Set.image_singleton, map_natCast]
  have hx : Set.range x = s := by ext; simp [x]
  rw [← hx] at hsep
  have : Algebra.EssFiniteType (IntermediateField.adjoin (ZMod p) (Set.range x)) F :=
    .of_comp (ZMod p) _ F
  have : Module.Finite (IntermediateField.adjoin (ZMod p) (Set.range x)) F :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨_, _, _⟩ := exists_algebra_finite_and_isSeparable p x
  let R₀ := Localization.AtPrime I
  -- The extension of `F` over the residue field of `R₀` lifts to a finite étale extension of `R₀`.
  obtain ⟨S, _, _, _, _, _, _, ⟨g⟩⟩ := IsLocalRing.exists_etale_residueField_algEquiv R₀ F
  let _ : Algebra P S := ((algebraMap R₀ S).comp (algebraMap P R₀)).toAlgebra
  have : IsScalarTower P R₀ S := .of_algebraMap_eq' rfl
  have : Algebra.FormallySmooth P R₀ := .of_isLocalization I.primeCompl
  have : Module.Flat P R₀ := IsLocalization.flat _ I.primeCompl
  have : Algebra.FormallySmooth P S := .comp P R₀ S
  have : Module.Flat P S := .trans P R₀ S
  refine ⟨S, inferInstance, (g : IsLocalRing.ResidueField S →+* F).comp (IsLocalRing.residue S),
    .comp ℤ P S, .trans ℤ P S, g.surjective.comp IsLocalRing.residue_surjective, ?_⟩
  rw [RingHom.ker_comp_of_injective _ g.injective, IsLocalRing.ker_residue,
    ← Algebra.FormallyUnramified.map_maximalIdeal (R := R₀),
    ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    hI, Ideal.map_span, Set.image_singleton, map_natCast]

end TauCeti
