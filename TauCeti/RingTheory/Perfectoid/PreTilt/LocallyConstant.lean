/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.Spectrum.Prime.LocallyConstant.RingHom
public import TauCeti.Topology.LocallyConstant.CharP

/-!
# Locally constant `𝔽_p`-valued functions into the tilt

For a prime `p` and a commutative ring `A` in which `p` is not a unit, specialising
`PrimeSpectrum.ofLocallyConstant` to `ZMod.castHom (dvd_refl p) (ModP A p)` yields a canonical
Frobenius-fixed, natural, injective ring homomorphism `ModP.ofLocallyConstant A p` from locally
constant `ZMod p`-valued functions on `Spec (ModP A p)` into `ModP A p`. Since
`LocallyConstant X (ZMod p)` is a perfect ring of characteristic `p`, lifting via
`Perfection.lift` yields natural ring homomorphisms `PreTilt.ofLocallyConstantModP A p` and
`PreTilt.ofLocallyConstant A p` into the tilt `PreTilt A p`.

## Main definitions and results

* `ModP.ofLocallyConstant`, `ModP.ofLocallyConstant_def`, `ModP.ofLocallyConstant_eq_sum_univ`,
  `ModP.ofLocallyConstant_const`,
  `ModP.ofLocallyConstant_charFn`, `ModP.ofLocallyConstant_pow_prime`,
  `ModP.map_ofLocallyConstant`, `ModP.algebraMap_residueField_ofLocallyConstant`,
  `ModP.ofLocallyConstant_injective`: the canonical Frobenius-fixed, natural, injective ring
  homomorphism `LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p) →+* ModP A p`.
* `PreTilt.ofLocallyConstantModP`, `PreTilt.coeff_ofLocallyConstantModP`,
  `PreTilt.ofLocallyConstantModP_pow_prime`, `PreTilt.map_ofLocallyConstantModP`,
  `PreTilt.ofLocallyConstantModP_injective`: the lift via `Perfection.lift` to `PreTilt A p`.
* `PreTilt.ofLocallyConstant`, `PreTilt.ofLocallyConstant_apply`,
  `PreTilt.coeff_ofLocallyConstant`, `PreTilt.ofLocallyConstant_pow_prime`,
  `PreTilt.map_ofLocallyConstant`: restriction along `Spec (A ⧸ p) → Spec A` composed with
  `PreTilt.ofLocallyConstantModP`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` (declaration
  `New.Variety.locConstToTilt`); Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section

open Ideal PrimeSpectrum

variable {A B : Type*} [CommRing A] [CommRing B]

namespace ModP

variable (A) (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- The canonical ring homomorphism sending a locally constant `ZMod p`-valued function `f` on
`Spec (ModP A p)` to `∑ a : ZMod p, (a : ModP A p) * eₐ`, where `eₐ` is the fibre idempotent of `f`
at `a`. -/
noncomputable def ofLocallyConstant :
    LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p) →+* ModP A p :=
  PrimeSpectrum.ofLocallyConstant (ZMod.castHom (dvd_refl p) (ModP A p))

/-- `ModP.ofLocallyConstant A p` is the specialization of `PrimeSpectrum.ofLocallyConstant` to
`ZMod.castHom (dvd_refl p) (ModP A p)`. -/
theorem ofLocallyConstant_def :
    ofLocallyConstant A p =
      PrimeSpectrum.ofLocallyConstant (ZMod.castHom (dvd_refl p) (ModP A p)) :=
  (rfl)

variable {A p}

/-- `ModP.ofLocallyConstant A p f` equals `∑ a : ZMod p, (a : ModP A p) * eₐ`. -/
theorem ofLocallyConstant_eq_sum_univ
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ofLocallyConstant A p f =
      ∑ a : ZMod p, ZMod.castHom (dvd_refl p) (ModP A p) a *
        fiberIdempotent f.isLocallyConstant a :=
  PrimeSpectrum.ofLocallyConstant_eq_sum_univ _ f

/-- `ModP.ofLocallyConstant A p` sends a constant function `a` to `(a : ModP A p)`. -/
@[simp]
theorem ofLocallyConstant_const (a : ZMod p) :
    ofLocallyConstant A p (LocallyConstant.const _ a) =
      ZMod.castHom (dvd_refl p) (ModP A p) a :=
  PrimeSpectrum.ofLocallyConstant_const _ a

/-- `ModP.ofLocallyConstant A p` sends the characteristic function of a clopen set `U` to the
corresponding idempotent in `ModP A p`. -/
@[simp]
theorem ofLocallyConstant_charFn (U : TopologicalSpace.Clopens (PrimeSpectrum (ModP A p))) :
    ofLocallyConstant A p (LocallyConstant.charFn (ZMod p) U.isClopen) =
      (isIdempotentElemEquivClopens.symm U).val :=
  PrimeSpectrum.ofLocallyConstant_charFn _ U

/-- Every element in the image of `ModP.ofLocallyConstant A p` is fixed by the `p`-th power
Frobenius. -/
@[simp]
theorem ofLocallyConstant_pow_prime (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ofLocallyConstant A p f ^ p = ofLocallyConstant A p f :=
  PrimeSpectrum.ofLocallyConstant_pow_prime _ f

/-- Naturality of `ModP.ofLocallyConstant` under ring homomorphisms. -/
theorem map_ofLocallyConstant [Fact ¬IsUnit (p : B)] (φ : A →+* B)
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ModP.map p φ (ofLocallyConstant A p f) =
      ofLocallyConstant B p (f.comap ⟨comap (ModP.map p φ), continuous_comap _⟩) := by
  rw [ofLocallyConstant_def, PrimeSpectrum.map_ofLocallyConstant, ofLocallyConstant_def,
    Subsingleton.elim ((ModP.map p φ).comp _) (ZMod.castHom (dvd_refl p) (ModP B p))]

/-- Evaluating `ModP.ofLocallyConstant A p f` in the residue field at `q` recovers `f q`. -/
@[simp]
theorem algebraMap_residueField_ofLocallyConstant
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) (q : PrimeSpectrum (ModP A p)) :
    algebraMap (ModP A p) q.asIdeal.ResidueField (ofLocallyConstant A p f) =
      algebraMap (ModP A p) q.asIdeal.ResidueField
        (ZMod.castHom (dvd_refl p) (ModP A p) (f q)) :=
  PrimeSpectrum.algebraMap_residueField_ofLocallyConstant _ f q

/-- `ModP.ofLocallyConstant A p` is injective. -/
theorem ofLocallyConstant_injective : Function.Injective (ofLocallyConstant A p) :=
  PrimeSpectrum.ofLocallyConstant_injective _

end ModP

namespace PreTilt

variable (A) (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : A)]

/-- The canonical ring homomorphism from locally constant `ZMod p`-valued functions on
`Spec (ModP A p)` into `PreTilt A p`, obtained via `Perfection.lift` from
`ModP.ofLocallyConstant A p`. -/
noncomputable def ofLocallyConstantModP :
    LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p) →+* PreTilt A p :=
  (equivPerfection.symm.toRingHom).comp
    (Perfection.lift p (LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) (ModP A p)
      (ModP.ofLocallyConstant A p))

variable {A p}

/-- Every coordinate of `PreTilt.ofLocallyConstantModP A p f` equals
`ModP.ofLocallyConstant A p f`. -/
@[simp]
theorem coeff_ofLocallyConstantModP (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p))
    (n : ℕ) :
    coeff n (ofLocallyConstantModP A p f) = ModP.ofLocallyConstant A p f := by
  have hfix :
      (iterateFrobeniusEquiv (LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) p n).symm f =
        f := by
    refine (iterateFrobeniusEquiv _ p n).symm_apply_eq.mpr ?_
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def, pow_succ, pow_mul,
        ← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply, ← ih,
        LocallyConstant.pow_prime_eq_self]
  rw [ofLocallyConstantModP, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom, coeff_equivPerfection_symm, Perfection.coeff_lift_apply]
  exact congrArg (ModP.ofLocallyConstant A p) hfix

/-- Every element in the image of `PreTilt.ofLocallyConstantModP A p` is fixed by Frobenius. -/
@[simp]
theorem ofLocallyConstantModP_pow_prime (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    ofLocallyConstantModP A p f ^ p = ofLocallyConstantModP A p f :=
  ext fun n ↦ by rw [map_pow, coeff_ofLocallyConstantModP, ModP.ofLocallyConstant_pow_prime]

/-- Naturality of `PreTilt.ofLocallyConstantModP` under ring homomorphisms. -/
theorem map_ofLocallyConstantModP [Fact ¬IsUnit (p : B)] (φ : A →+* B)
    (f : LocallyConstant (PrimeSpectrum (ModP A p)) (ZMod p)) :
    PreTilt.map p φ (ofLocallyConstantModP A p f) =
      ofLocallyConstantModP B p (f.comap ⟨comap (ModP.map p φ), continuous_comap _⟩) :=
  ext fun n ↦ by simp [ModP.map_ofLocallyConstant]

/-- `PreTilt.ofLocallyConstantModP A p` is injective. -/
theorem ofLocallyConstantModP_injective : Function.Injective (ofLocallyConstantModP A p) :=
  fun _ _ hfg ↦ ModP.ofLocallyConstant_injective <| by simpa using congrArg (coeff 0) hfg

variable (A p) in
/-- The canonical ring homomorphism from locally constant `ZMod p`-valued functions on `Spec A`
into `PreTilt A p`, obtained by restricting to `Spec (ModP A p)`. -/
noncomputable def ofLocallyConstant :
    LocallyConstant (PrimeSpectrum A) (ZMod p) →+* PreTilt A p :=
  (ofLocallyConstantModP A p).comp
    (LocallyConstant.comapRingHom
      ⟨comap (Ideal.Quotient.mk (span {(p : A)})), continuous_comap _⟩)

theorem ofLocallyConstant_apply (f : LocallyConstant (PrimeSpectrum A) (ZMod p)) :
    ofLocallyConstant A p f =
      ofLocallyConstantModP A p
        (f.comap ⟨comap (Ideal.Quotient.mk (span {(p : A)})), continuous_comap _⟩) := by
  rfl

/-- Every coordinate of `PreTilt.ofLocallyConstant A p f` equals `ModP.ofLocallyConstant A p`
evaluated on the restriction of `f` to `Spec (ModP A p)`. -/
@[simp]
theorem coeff_ofLocallyConstant (f : LocallyConstant (PrimeSpectrum A) (ZMod p)) (n : ℕ) :
    coeff n (ofLocallyConstant A p f) =
      ModP.ofLocallyConstant A p
        (f.comap ⟨comap (Ideal.Quotient.mk (span {(p : A)})), continuous_comap _⟩) :=
  coeff_ofLocallyConstantModP _ n

/-- Every element in the image of `PreTilt.ofLocallyConstant A p` is fixed by Frobenius. -/
@[simp]
theorem ofLocallyConstant_pow_prime (f : LocallyConstant (PrimeSpectrum A) (ZMod p)) :
    ofLocallyConstant A p f ^ p = ofLocallyConstant A p f :=
  ofLocallyConstantModP_pow_prime _

/-- Naturality of `PreTilt.ofLocallyConstant` under ring homomorphisms. -/
theorem map_ofLocallyConstant [Fact ¬IsUnit (p : B)] (φ : A →+* B)
    (f : LocallyConstant (PrimeSpectrum A) (ZMod p)) :
    PreTilt.map p φ (ofLocallyConstant A p f) =
      ofLocallyConstant B p (f.comap ⟨comap φ, continuous_comap φ⟩) := by
  rw [ofLocallyConstant_apply, map_ofLocallyConstantModP, ofLocallyConstant_apply,
    LocallyConstant.comap_comap, LocallyConstant.comap_comap]
  congr 2
  ext1
  simp only [ContinuousMap.coe_comp, ContinuousMap.coe_mk, ← comap_comp, ModP.map_comp_mk]

end PreTilt
