/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Reduction of `R ⧸ 𝔪` at a place dividing `𝔪`, and characters attached to tame parts

Let `R` be a Dedekind domain with fraction field `K`, `𝔪` an ideal of `R` and `v` a place with
`𝔪 ⊆ 𝔭_v`. Reduction `R → 𝒪_v ⧸ 𝔭_v` factors through `R ⧸ 𝔪`. For characters `ψ_v` of the residue
units at the places `v` of a finite set `Q` of places dividing `𝔪`, the product
`x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` is a character of `(R ⧸ 𝔪)ˣ`.

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.quotientResidue`: the reduction `R ⧸ 𝔪 → 𝒪_v ⧸ 𝔭_v`.
* `TauCeti.tamePartCharacter`: the character `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` of `(R ⧸ 𝔪)ˣ`.

## References

* `TauCeti.tamePartCharacter` is ported from `New.Modulus.charOfTamePart` in
  `src/Lib/ClassField/HeckeCharacter/TameModulus.lean` of
  [leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis)
  at `bc0e48a9c6` (Apache 2.0), which descends from lsernau/grh-lean.
-/

public section
noncomputable section

open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

namespace IsDedekindDomain.HeightOneSpectrum

variable (K) in
/-- Reduction `R ⧸ 𝔪 → 𝒪_v ⧸ 𝔭_v` to the residue field of the completion at a place `v` dividing
`𝔪`. -/
def quotientResidue (v : HeightOneSpectrum R) {𝔪 : Ideal R} (h : 𝔪 ≤ v.asIdeal) :
    R ⧸ 𝔪 →+* IsLocalRing.ResidueField (v.adicCompletionIntegers K) :=
  Ideal.Quotient.lift 𝔪
    ((IsLocalRing.residue _).comp (algebraMap R (v.adicCompletionIntegers K))) fun r hr ↦ by
      simpa using (v.residue_algebraMap_adicCompletionIntegers_eq_iff (K := K) (y := 0)).2
        (by simpa using h hr)

/-- The residue at `v` of the class of `r ∈ R` is the residue of `r` in `𝒪_v`. -/
@[simp]
theorem quotientResidue_mk (v : HeightOneSpectrum R) {𝔪 : Ideal R} (h : 𝔪 ≤ v.asIdeal) (r : R) :
    v.quotientResidue K h (Ideal.Quotient.mk 𝔪 r) =
      IsLocalRing.residue _ (algebraMap R (v.adicCompletionIntegers K) r) :=
  Ideal.Quotient.lift_mk _ _ _

end IsDedekindDomain.HeightOneSpectrum

namespace TauCeti

/-- The character `x ↦ ∏_{v ∈ Q} ψ_v(x mod v)` of `(R ⧸ 𝔪)ˣ`, for characters `ψ_v` of the units of
the residue fields of the completions at the places `v ∈ Q`, all of which divide `𝔪`. -/
def tamePartCharacter {M : Type*} [CommMonoid M] (𝔪 : Ideal R) {Q : Finset (HeightOneSpectrum R)}
    (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M) :
    (R ⧸ 𝔪)ˣ →* M :=
  ∏ v : Q, (ψ v).comp (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom)

/-- The value of `tamePartCharacter 𝔪 hQ ψ` at `x` is the product over `v ∈ Q` of `ψ_v` at the
residue of `x` at `v`. -/
theorem tamePartCharacter_apply {M : Type*} [CommMonoid M] (𝔪 : Ideal R)
    {Q : Finset (HeightOneSpectrum R)} (hQ : ∀ v ∈ Q, 𝔪 ≤ v.asIdeal)
    (ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers K))ˣ →* M)
    (x : (R ⧸ 𝔪)ˣ) :
    tamePartCharacter 𝔪 hQ ψ x =
      ∏ v : Q, ψ v (Units.map (v.val.quotientResidue K (hQ v v.property)).toMonoidHom x) := by
  simp [tamePartCharacter, MonoidHom.finsetProd_apply]

end TauCeti
