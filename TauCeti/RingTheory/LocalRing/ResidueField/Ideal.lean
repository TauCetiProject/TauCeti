/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.LocalRing.Localization
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Functoriality and local-ring identifications for prime residue fields

For ring maps `f : R → S` and `g : S → T` and primes `P`, `Q`, `Q'` of `R`, `S`, `T` lying over
one another, the maps `κ(P) → κ(Q) → κ(Q')` of Mathlib's `Ideal.ResidueField.map` compose to the
map `κ(P) → κ(Q')` induced by `g ∘ f`. Thus residue fields are preserved along a composite when
they are preserved along each step, as for a tower of étale neighbourhoods that do not extend the
residue field at a point. At maximal ideals, the residue field map is bijective exactly when the
map of quotients is. Any localization `S` of `R` at a prime `P` has residue field `κ(P)`.

For a local ring `R`, localizing at `maximalIdeal R` inverts only units, identifying the prime
residue field `(maximalIdeal R).ResidueField` with `IsLocalRing.ResidueField R` as an `R`-algebra
(`TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv`). Transporting field-valued points along
this equivalence relates `R`-algebra maps `S →ₐ[R] IsLocalRing.ResidueField R` to primes `𝔮` of
`S` lying over `maximalIdeal R` whose residue-field map `κ(𝔪_R) → κ(𝔮)` is surjective or bijective.

At a minimal prime `p` of a reduced ring, the local ring `R_p` is already a field, so it maps
isomorphically onto the residue field `κ(p)`: the residue field of a generic point of a reduced
scheme is its local ring.

## Main definitions and results

* `Ideal.ResidueField.exists_mul_algebraMap_eq`: every element of `κ(P)` is a fraction `x / y` of
  elements of `R` with `y ∉ P`.
* `Ideal.ResidueField.exists_comp_algebraMap_eq`: a homomorphism to a field with kernel `P` factors
  through `κ(P)`.
* `Ideal.ResidueField.map_comp_map`: the residue field maps of `f` and `g` compose to that of
  `g ∘ f`.
* `Ideal.ResidueField.isScalarTower`: compatible algebra structures between the residue fields at
  primes of a tower `R → S → T` form a tower.
* `Ideal.ResidueField.map_bijective_of_comap`: if an `R`-algebra retraction `τ : S →ₐ[R] R` pulls a
  prime `P` of `R` back to `𝔮`, then `κ(P) → κ(𝔮)` is bijective.
* `Ideal.ResidueField.map_bijective_iff_quotientMap_bijective`: at maximal ideals, `κ(P) → κ(Q)` is
  bijective exactly when `R ⧸ P → S ⧸ Q` is.
* `Ideal.residueFieldAlgEquivOfIsLocalization`: for a localization `S` of `R` at a prime `P`,
  canonical `R`-algebra equivalence `P.ResidueField ≃ₐ[R] IsLocalRing.ResidueField S`.
* `TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv`: canonical `R`-algebra equivalence
  `(maximalIdeal R).ResidueField ≃ₐ[R] IsLocalRing.ResidueField R`.
* `AlgHom.residueFieldMap_bijective_of_ker_eq`: a prime cut out by an `R`-algebra map to
  `ResidueField R` has bijective residue-field map over `𝔪_R`.
* `TauCeti.IsLocalRing.exists_algHom_residueField_ker_eq`: every prime `𝔮` over `𝔪_R` with
  `κ(𝔪_R) → κ(𝔮)` surjective is the kernel of an `R`-algebra map `S →ₐ[R] ResidueField R`.
* `Ideal.bijective_algebraMap_residueField_of_mem_minimalPrimes`: at a minimal prime `p` with
  `R_p` reduced, for instance a minimal prime of a reduced ring, `R_p → κ(p)` is bijective.
* `Ideal.map_algebraMap_residueField_eq_top_iff`: an ideal `I` extends to the unit ideal of `κ(p)`
  iff `I ⊄ p`.
-/

public section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Every element `z` of the residue field `κ(P)` at a prime ideal `P` is a fraction `x / y` of
elements of `R` with `y ∉ P`. -/
theorem Ideal.ResidueField.exists_mul_algebraMap_eq (P : Ideal R) [P.IsPrime] (z : P.ResidueField) :
    ∃ x, ∃ y ∉ P, z * algebraMap R P.ResidueField y = algebraMap R P.ResidueField x := by
  obtain ⟨⟨x, y, hy⟩, hxy⟩ := IsLocalization.surj (nonZeroDivisors (R ⧸ P)) z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, y, fun h ↦ nonZeroDivisors.ne_zero hy (Ideal.Quotient.eq_zero_iff_mem.mpr h),
    by simpa only [Ideal.algebraMap_quotient_residueField_mk] using hxy⟩

/-- A ring homomorphism to a field with kernel `P` factors through the residue field `κ(P)`. -/
theorem Ideal.ResidueField.exists_comp_algebraMap_eq {K : Type*} [Field K] {P : Ideal R}
    [P.IsPrime] {f : R →+* K} (hf : RingHom.ker f = P) :
    ∃ g : P.ResidueField →+* K, g.comp (algebraMap R P.ResidueField) = f :=
  have hu : P.primeCompl ≤ (IsUnit.submonoid K).comap f := fun _ hx ↦
    Ne.isUnit fun h ↦ hx (hf ▸ RingHom.mem_ker.mpr h)
  ⟨Ideal.ResidueField.lift P f hf.ge hu, RingHom.ext (lift_algebraMap P f hf.ge hu)⟩

/-- The residue field maps `κ(P) → κ(Q)` along `f` and `κ(Q) → κ(Q')` along `g` compose to the
residue field map `κ(P) → κ(Q')` along `g ∘ f`. -/
theorem Ideal.ResidueField.map_comp_map (P : Ideal R) (Q : Ideal S) (Q' : Ideal T) [P.IsPrime]
    [Q.IsPrime] [Q'.IsPrime] (f : R →+* S) (g : S →+* T) (hf : P = Q.comap f)
    (hg : Q = Q'.comap g) :
    (Ideal.ResidueField.map Q Q' g hg).comp (Ideal.ResidueField.map P Q f hf) =
      Ideal.ResidueField.map P Q' (g.comp f) (by rw [hf, hg, Ideal.comap_comap]) :=
  Ideal.ResidueField.ringHom_ext <| RingHom.ext fun r ↦ by
    simp [Ideal.ResidueField.map_algebraMap]

/-- Let `P`, `Q`, `Q'` be primes in a tower of rings `R → S → T`. Algebra structures between the
residue fields `κ(P)`, `κ(Q)`, `κ(Q')` that are compatible with the tower form a tower. -/
theorem Ideal.ResidueField.isScalarTower [Algebra R S] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] (P : Ideal R) (Q : Ideal S) (Q' : Ideal T) [P.IsPrime] [Q.IsPrime]
    [Q'.IsPrime] [Algebra P.ResidueField Q.ResidueField] [Algebra Q.ResidueField Q'.ResidueField]
    [Algebra P.ResidueField Q'.ResidueField] [IsScalarTower R P.ResidueField Q.ResidueField]
    [IsScalarTower S Q.ResidueField Q'.ResidueField]
    [IsScalarTower R P.ResidueField Q'.ResidueField] :
    IsScalarTower P.ResidueField Q.ResidueField Q'.ResidueField := by
  refine .of_algebraMap_eq' <| Ideal.ResidueField.ringHom_ext <| RingHom.ext fun x ↦ ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    ← IsScalarTower.algebraMap_apply R P.ResidueField, ← IsScalarTower.algebraMap_apply R,
    IsScalarTower.algebraMap_apply R S Q.ResidueField, ← IsScalarTower.algebraMap_apply S,
    ← IsScalarTower.algebraMap_apply R S]

/-- If an `R`-algebra retraction `τ : S →ₐ[R] R` pulls a prime `P` of `R` back to a prime `𝔮` of
`S`, then `𝔮` lies over `P` and the induced map `κ(P) → κ(𝔮)` on residue fields is bijective. -/
theorem Ideal.ResidueField.map_bijective_of_comap {P : Ideal R} [P.IsPrime] [Algebra R S]
    {τ : S →ₐ[R] R} {𝔮 : Ideal S} [𝔮.IsPrime] (hτ : P.comap τ = 𝔮)
    (h𝔮 : 𝔮.comap (algebraMap R S) = P := by
      rw [← hτ, Ideal.comap_comap]
      simpa [RingHom.ext_iff] using congrArg P.comap τ.comp_algebraMap) :
    Function.Bijective (Ideal.ResidueField.map P 𝔮 (algebraMap R S) h𝔮.symm) := by
  have hker : RingHom.ker ((Algebra.ofId R P.ResidueField).comp τ : S →+* P.ResidueField) = 𝔮 := by
    ext s
    simp [← hτ, RingHom.mem_ker]
  subst hker
  exact ((Algebra.ofId R P.ResidueField).comp τ).residueFieldMap_bijective

/-- At maximal ideals `P` of `R` and `Q` of `S` with `Q` over `P` along `f`, the residue field map
`κ(P) → κ(Q)` is bijective exactly when `R ⧸ P → S ⧸ Q` is: at a maximal ideal, the quotient is
already the residue field. -/
theorem Ideal.ResidueField.map_bijective_iff_quotientMap_bijective (P : Ideal R) (Q : Ideal S)
    [P.IsMaximal] [Q.IsMaximal] (f : R →+* S) (hf : P = Q.comap f) :
    Function.Bijective (Ideal.ResidueField.map P Q f hf) ↔
      Function.Bijective (Ideal.quotientMap Q f hf.le) := by
  have hcomp : Ideal.ResidueField.map P Q f hf ∘ algebraMap (R ⧸ P) P.ResidueField =
      algebraMap (S ⧸ Q) Q.ResidueField ∘ Ideal.quotientMap Q f hf.le := by
    ext r
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp [Ideal.quotientMap_mk]
  rw [← Function.Bijective.of_comp_iff _ P.bijective_algebraMap_quotient_residueField, hcomp,
    Function.Bijective.of_comp_iff' Q.bijective_algebraMap_quotient_residueField]

section IsLocalization

variable (P : Ideal R) [P.IsPrime] (S) [Algebra R S] [IsLocalization.AtPrime S P]
  [IsLocalRing S]

/-- For a localization `S` of `R` at a prime `P`, the residue field `κ(P)` is canonically
`R`-isomorphic to the residue field of the local ring `S`, because `S` and `R_P` are canonically
isomorphic `R`-algebras. -/
noncomputable def Ideal.residueFieldAlgEquivOfIsLocalization :
    P.ResidueField ≃ₐ[R] IsLocalRing.ResidueField S :=
  IsLocalRing.ResidueField.mapAlgEquiv
    (IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P) S)

/-- `Ideal.residueFieldAlgEquivOfIsLocalization` sends the image of `r : R` in `κ(P)` to the
residue of its image in `S`. -/
theorem Ideal.residueFieldAlgEquivOfIsLocalization_algebraMap (r : R) :
    P.residueFieldAlgEquivOfIsLocalization S (algebraMap R P.ResidueField r) =
      IsLocalRing.residue S (algebraMap R S r) := by
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_apply R S (IsLocalRing.ResidueField S),
    IsLocalRing.ResidueField.algebraMap_eq]

/-- The inverse of `Ideal.residueFieldAlgEquivOfIsLocalization` sends the residue of the image of
`r : R` in `S` to the image of `r` in `κ(P)`. -/
@[simp]
theorem Ideal.residueFieldAlgEquivOfIsLocalization_symm_residue (r : R) :
    (P.residueFieldAlgEquivOfIsLocalization S).symm (IsLocalRing.residue S (algebraMap R S r)) =
      algebraMap R P.ResidueField r := by
  rw [AlgEquiv.symm_apply_eq, Ideal.residueFieldAlgEquivOfIsLocalization_algebraMap]

end IsLocalization

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

section Equiv

variable (R) [_root_.IsLocalRing R]

/-- For a local ring `R`, the prime residue field `(maximalIdeal R).ResidueField` at the maximal
ideal is canonically `R`-isomorphic to `IsLocalRing.ResidueField R`, because localizing `R` at
`maximalIdeal R` inverts only units. -/
noncomputable def maximalIdealResidueFieldAlgEquiv :
    (maximalIdeal R).ResidueField ≃ₐ[R] ResidueField R :=
  (ResidueField.mapAlgEquiv (algEquivLocalizationAtMaximalIdeal R R)).symm

/-- `maximalIdealResidueFieldAlgEquiv` sends the residue of `x` in the localization at
`maximalIdeal R` to the residue of its preimage in `R`. -/
@[simp]
theorem maximalIdealResidueFieldAlgEquiv_residue (x : Localization.AtPrime (maximalIdeal R)) :
    maximalIdealResidueFieldAlgEquiv R (residue _ x) =
      residue R ((algEquivLocalizationAtMaximalIdeal R R).symm x) := by
  rfl

/-- `maximalIdealResidueFieldAlgEquiv` sends the image of `r : R` in
`(maximalIdeal R).ResidueField` to `residue R r`. -/
theorem maximalIdealResidueFieldAlgEquiv_algebraMap (r : R) :
    maximalIdealResidueFieldAlgEquiv R (algebraMap R (maximalIdeal R).ResidueField r) =
      residue R r := by
  simp

/-- The inverse of `maximalIdealResidueFieldAlgEquiv` sends `residue R r` to the image of `r` in
`(maximalIdeal R).ResidueField`. -/
@[simp]
theorem maximalIdealResidueFieldAlgEquiv_symm_residue (r : R) :
    (maximalIdealResidueFieldAlgEquiv R).symm (residue R r) =
      algebraMap R (maximalIdeal R).ResidueField r := by
  simp [maximalIdealResidueFieldAlgEquiv,
    IsScalarTower.algebraMap_apply R (Localization.AtPrime (maximalIdeal R))
      (maximalIdeal R).ResidueField]

end Equiv

/-- A prime `𝔮` of `S` over `𝔪_R` with `κ(𝔪_R) → κ(𝔮)` surjective is the kernel of an
`R`-algebra map `S →ₐ[R] ResidueField R`. -/
theorem exists_algHom_residueField_ker_eq [_root_.IsLocalRing R] [Algebra R S] {𝔮 : Ideal S}
    [𝔮.IsPrime] (h𝔮 : 𝔮.comap (algebraMap R S) = maximalIdeal R)
    (hκ : Function.Surjective
      (Ideal.ResidueField.map (maximalIdeal R) 𝔮 (algebraMap R S) h𝔮.symm)) :
    ∃ ψ : S →ₐ[R] ResidueField R, RingHom.ker (ψ : S →+* ResidueField R) = 𝔮 := by
  let f := Ideal.ResidueField.mapₐ (maximalIdeal R) 𝔮 (Algebra.ofId R S) h𝔮.symm
  let e : (maximalIdeal R).ResidueField ≃ₐ[R] 𝔮.ResidueField :=
    AlgEquiv.ofBijective f ⟨f.toRingHom.injective, hκ⟩
  let embedding : 𝔮.ResidueField →ₐ[R] ResidueField R :=
    (maximalIdealResidueFieldAlgEquiv R).toAlgHom.comp e.symm.toAlgHom
  exact ⟨embedding.comp (IsScalarTower.toAlgHom R S 𝔮.ResidueField),
    Ideal.ker_residueEmbedding_comp 𝔮 embedding⟩

end TauCeti.IsLocalRing

/-- If `𝔮` is the kernel of an `R`-algebra map `ψ : S →ₐ[R] ResidueField R`, then the induced map
`κ(𝔪_R) → κ(𝔮)` on residue fields is bijective. -/
theorem AlgHom.residueFieldMap_bijective_of_ker_eq [IsLocalRing R] [Algebra R S]
    (ψ : S →ₐ[R] IsLocalRing.ResidueField R) {𝔮 : Ideal S} [𝔮.IsPrime]
    (hker : RingHom.ker (ψ : S →+* IsLocalRing.ResidueField R) = 𝔮)
    (h𝔮 : 𝔮.comap (algebraMap R S) = IsLocalRing.maximalIdeal R :=
      hker ▸ ψ.comap_ker_residueField) :
    Function.Bijective
      (Ideal.ResidueField.map (IsLocalRing.maximalIdeal R) 𝔮 (algebraMap R S) h𝔮.symm) := by
  let ψ' : S →ₐ[R] (IsLocalRing.maximalIdeal R).ResidueField :=
    (TauCeti.IsLocalRing.maximalIdealResidueFieldAlgEquiv R).symm.toAlgHom.comp ψ
  have hker' : RingHom.ker (ψ' : S →+* (IsLocalRing.maximalIdeal R).ResidueField) = 𝔮 := by
    rw [← hker]
    ext s
    simp [ψ', RingHom.mem_ker]
  subst hker'
  exact ψ'.residueFieldMap_bijective

/-- At a minimal prime `p` of a ring `R` whose local ring `R_p` is reduced, for instance a minimal
prime of a reduced ring, `R_p` is a field, so the residue map `R_p → κ(p)` is bijective. -/
theorem Ideal.bijective_algebraMap_residueField_of_mem_minimalPrimes (p : Ideal R) [p.IsPrime]
    [IsReduced (Localization.AtPrime p)] (hp : p ∈ minimalPrimes R) :
    Function.Bijective (algebraMap (Localization.AtPrime p) p.ResidueField) := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization _ hp _
  have hm := IsLocalRing.isField_iff_maximalIdeal_eq.mp
    (Ring.KrullDimLE.isField_of_isReduced (R := Localization.AtPrime p))
  rw [IsLocalRing.ResidueField.algebraMap_eq]
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_, IsLocalRing.residue_surjective⟩
  rw [IsLocalRing.residue_eq_zero_iff, hm] at hx
  exact Ideal.mem_bot.mp hx

/-- The extension of an ideal `I` to the residue field `κ(p)` of a prime `p` is the unit ideal iff
`I` is not contained in `p`. -/
theorem Ideal.map_algebraMap_residueField_eq_top_iff (I p : Ideal R) [p.IsPrime] :
    I.map (algebraMap R p.ResidueField) = ⊤ ↔ ¬ I ≤ p := by
  have h := Ideal.map_eq_bot_iff_le_ker (I := I) (algebraMap R p.ResidueField)
  rw [Ideal.ker_algebraMap_residueField] at h
  rw [← h]
  rcases Ideal.eq_bot_or_top (I.map (algebraMap R p.ResidueField)) with h' | h' <;> simp [h']
