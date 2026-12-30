/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.FieldTheory.TranscendentalSeparable
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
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

private theorem residueHom_mem_adjoin (x : (RingHom.ker (evalInt s)).ResidueField) :
    residueHom s x ∈ IntermediateField.adjoin (ZMod p) s := by
  have hmem (a : MvPolynomial s ℤ) :
      residueHom s (algebraMap _ _ a) ∈ IntermediateField.adjoin (ZMod p) s := by
    rw [residueHom_algebraMap]
    induction a using MvPolynomial.induction_on with
    | C n => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact mul_mem ha (by simpa using IntermediateField.subset_adjoin _ _ i.property)
  obtain ⟨a, b, -, rfl⟩ :=
    IsFractionRing.div_surjective (A := MvPolynomial s ℤ ⧸ RingHom.ker (evalInt s)) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [map_div₀]
  exact div_mem (hmem a) (hmem b)

private theorem exists_residueHom_eq {y : F} (hy : y ∈ IntermediateField.adjoin (ZMod p) s) :
    ∃ x, residueHom s x = y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    exact ⟨algebraMap _ _ (X (⟨y, hy⟩ : s)), by rw [residueHom_algebraMap]; simp⟩
  | algebraMap r =>
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective r
    exact ⟨n, (map_intCast (residueHom s) n).trans (map_intCast (algebraMap (ZMod p) F) n).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | inv x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨a⁻¹, map_inv₀ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, map_mul _ _ _⟩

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
    .ofBijective ((residueHom s).codRestrict _ (residueHom_mem_adjoin p s))
      ⟨RingHom.injective _, fun y ↦
        (exists_residueHom_eq p s y.property).imp fun x hx ↦ Subtype.ext hx⟩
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
