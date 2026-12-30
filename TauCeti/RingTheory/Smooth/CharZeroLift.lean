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
import TauCeti.RingTheory.LocalRing.Etale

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

/-! ### The local ring of `ℤ[s]` at `p` -/

section ResidueField

variable (s : Set F)

/-- The evaluation `ℤ[s] → F` at the elements of `s`. -/
private noncomputable abbrev evalInt : MvPolynomial s ℤ →+* F :=
  (aeval (R := ℤ) ((↑) : s → F)).toRingHom

variable {s} in
/-- If `s` is algebraically independent over `𝔽_p`, the kernel of `ℤ[s] → F` is `(p)`. -/
private theorem ker_evalInt (hs : AlgebraicIndependent (ZMod p) ((↑) : s → F)) :
    RingHom.ker (evalInt s) = Ideal.span {(p : MvPolynomial s ℤ)} := by
  have h : evalInt s =
      (aeval (R := ZMod p) ((↑) : s → F)).toRingHom.comp (map (Int.castRingHom (ZMod p))) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp) fun i ↦ by simp
  rw [h, ← RingHom.comap_ker, (RingHom.injective_iff_ker_eq_bot _).mp hs,
    ← RingHom.ker_eq_comap_bot, MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span,
    Set.image_singleton, map_natCast]

private instance : (RingHom.ker (evalInt s)).IsPrime := RingHom.ker_isPrime _

/-- The embedding into `F` of the residue field of `ℤ[s]` at the kernel of `ℤ[s] → F`. -/
private noncomputable def residueHom : (RingHom.ker (evalInt s)).ResidueField →+* F :=
  Ideal.ResidueField.lift _ (evalInt s) le_rfl fun _ ha ↦ isUnit_iff_ne_zero.mpr ha

private theorem residueHom_algebraMap (a : MvPolynomial s ℤ) :
    residueHom s (algebraMap _ _ a) = evalInt s a :=
  Ideal.ResidueField.lift_algebraMap ..

/-- The image in `F` of the residue field of `ℤ[s]` at the kernel of `ℤ[s] → F` is `𝔽_p(s)`. -/
private theorem exists_residueHom_eq_iff {y : F} :
    (∃ x, residueHom s x = y) ↔ y ∈ IntermediateField.adjoin (ZMod p) s := by
  have h (a : MvPolynomial s ℤ) :
      aeval Subtype.val (map (algebraMap ℤ (ZMod p)) a) = residueHom s (algebraMap _ _ a) := by
    rw [residueHom_algebraMap]
    exact aeval_map_algebraMap (ZMod p) _ a
  rw [IntermediateField.mem_adjoin_iff]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, b, -, rfl⟩ :=
      IsFractionRing.div_surjective (A := MvPolynomial s ℤ ⧸ RingHom.ker (evalInt s)) x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨map (algebraMap ℤ (ZMod p)) a, map (algebraMap ℤ (ZMod p)) b, ?_⟩
    rw [h, h, map_div₀, Ideal.algebraMap_quotient_residueField_mk,
      Ideal.algebraMap_quotient_residueField_mk]
  · rintro ⟨r, t, rfl⟩
    have hsurj : Function.Surjective (map (σ := s) (algebraMap ℤ (ZMod p))) :=
      map_surjective _ ZMod.intCast_surjective
    obtain ⟨a, rfl⟩ := hsurj r
    obtain ⟨b, rfl⟩ := hsurj t
    exact ⟨algebraMap _ _ a / algebraMap _ _ b, by rw [h, h, map_div₀]⟩

private noncomputable instance : Algebra (RingHom.ker (evalInt s)).ResidueField F :=
  (residueHom s).toAlgebra

/-- The residue field of `ℤ[s]` at the kernel of `ℤ[s] → F` is `𝔽_p(s)`. So if `F` is finite and
separable over `𝔽_p(s)`, it is so over this residue field. -/
private theorem finite_and_isSeparable_residueField
    [Module.Finite (IntermediateField.adjoin (ZMod p) s) F]
    [Algebra.IsSeparable (IntermediateField.adjoin (ZMod p) s) F] :
    Module.Finite (RingHom.ker (evalInt s)).ResidueField F ∧
      Algebra.IsSeparable (RingHom.ker (evalInt s)).ResidueField F := by
  let e : (RingHom.ker (evalInt s)).ResidueField ≃+* IntermediateField.adjoin (ZMod p) s :=
    .ofBijective ((residueHom s).codRestrict _ fun x ↦
        (exists_residueHom_eq_iff p s).mp ⟨x, rfl⟩)
      ⟨RingHom.injective _, fun y ↦
        ((exists_residueHom_eq_iff p s).mpr y.property).imp fun x hx ↦ Subtype.ext hx⟩
  have he : (algebraMap (RingHom.ker (evalInt s)).ResidueField F).comp
      (e.symm : IntermediateField.adjoin (ZMod p) s →+* (RingHom.ker (evalInt s)).ResidueField) =
      ((RingEquiv.refl F : F ≃+* F) : F →+* F).comp (algebraMap _ F) := by
    refine RingHom.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := e.surjective y
    simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.symm_apply_apply]
    rfl
  exact ⟨.of_equiv_equiv e.symm (.refl F) he, .of_equiv_equiv e.symm (.refl F) he⟩

end ResidueField

/-- **Lifting to characteristic zero.** A finitely generated field extension `F` of `𝔽_p` is the
quotient `R / p` of a flat, formally smooth `ℤ`-algebra `R`. -/
theorem exists_formallySmooth_int_ker_eq_span [Algebra.EssFiniteType (ZMod p) F] :
    ∃ (R : Type u) (_ : CommRing R) (π : R →+* F), Algebra.FormallySmooth ℤ R ∧
      Module.Flat ℤ R ∧ Function.Surjective π ∧ RingHom.ker π = Ideal.span {(p : R)} := by
  obtain ⟨s, hs, _⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField (ZMod p) F
  have : Algebra.EssFiniteType (IntermediateField.adjoin (ZMod p) (s : Set F)) F :=
    .of_comp (ZMod p) _ F
  have : Module.Finite (IntermediateField.adjoin (ZMod p) (s : Set F)) F :=
    Algebra.finite_of_essFiniteType_of_isAlgebraic
  obtain ⟨_, _⟩ := finite_and_isSeparable_residueField p (s : Set F)
  let P := MvPolynomial (s : Set F) ℤ
  let R₀ := Localization.AtPrime (RingHom.ker (evalInt (s : Set F)))
  -- The extension of `F` over the residue field of `R₀` lifts to a finite étale extension of `R₀`.
  obtain ⟨S, _, _, _, _, _, _, ⟨g⟩⟩ := IsLocalRing.exists_etale_residueField_algEquiv R₀ F
  let _ : Algebra P S := ((algebraMap R₀ S).comp (algebraMap P R₀)).toAlgebra
  have : IsScalarTower P R₀ S := .of_algebraMap_eq' rfl
  have : Algebra.FormallySmooth P R₀ :=
    .of_isLocalization (RingHom.ker (evalInt (s : Set F))).primeCompl
  have : Module.Flat P R₀ := IsLocalization.flat _ (RingHom.ker (evalInt (s : Set F))).primeCompl
  have : Algebra.FormallySmooth P S := .comp P R₀ S
  have : Module.Flat P S := .trans P R₀ S
  refine ⟨S, inferInstance, (g : IsLocalRing.ResidueField S →+* F).comp (IsLocalRing.residue S),
    .comp ℤ P S, .trans ℤ P S, g.surjective.comp IsLocalRing.residue_surjective, ?_⟩
  rw [RingHom.ker_comp_of_injective _ g.injective, IsLocalRing.ker_residue,
    ← Algebra.FormallyUnramified.map_maximalIdeal (R := R₀),
    ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq,
    ker_evalInt p hs.1, Ideal.map_span, Set.image_singleton, map_natCast]

end TauCeti
