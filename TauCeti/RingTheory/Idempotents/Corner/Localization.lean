/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.Spectrum.Maximal.Localization
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Localization

/-!
# Localization at maximal ideals via orthogonal idempotents

For a single idempotent `e` of a commutative ring `R` and a maximal ideal `m` such that
`e ∉ m.asIdeal` and `e ∈ n.asIdeal` for every maximal ideal `n ≠ m`, the corner ring `eRe`
(`he.Corner`) is canonically a localization of `R` at `m.asIdeal`
(`IsIdempotentElem.isLocalization_corner`,
`IsIdempotentElem.cornerAlgEquivLocalizationAtPrime`), derived from
`IsIdempotentElem.isLocalizedModule_smulTopRetraction`.

When `R` carries an orthogonal family of idempotents `e : MaximalSpectrum R → R` such that
`e m ∉ m.asIdeal` for every maximal ideal `m`, each idempotent `e m` vanishes in every maximal
ideal `n ≠ m` (`OrthogonalIdempotents.mem_asIdeal_of_ne`), specializing the single-idempotent
results (`OrthogonalIdempotents.isLocalization_corner`,
`OrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime`). When `MaximalSpectrum R` is finite and
`e` is complete (`CompleteOrthogonalIdempotents e`), composing Mathlib's corner-product
decomposition (`CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral`, wrapped as
`CompleteOrthogonalIdempotents.algEquivOfIsMulCentral`) with the per-corner localization
equivalences gives an `R`-algebra isomorphism `R ≃ₐ[R] MaximalSpectrum.PiLocalization R`
(`CompleteOrthogonalIdempotents.toPiLocalizationEquiv`), with inverse summing the corner
components.

The companion local idempotent construction for rings with discrete prime spectrum lives in
`TauCeti.RingTheory.Spectrum.Maximal.Localization`.
-/

public section

open scoped Pointwise

namespace IsIdempotentElem

variable {R : Type*} [CommRing R] {e : R} (he : IsIdempotentElem e)

/-- If an idempotent `e` of a commutative ring `R` satisfies `e ∉ m.asIdeal` and `e ∈ n.asIdeal`
for every maximal ideal `n ≠ m`, then the corner `he.Corner` is a localization of `R` at
`m.asIdeal`. -/
theorem isLocalization_corner (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) :
    IsLocalization.AtPrime he.Corner m.asIdeal := by
  have hmod := he.isLocalizedModule_smulTopRetraction (M := R) m.asIdeal hm
    fun 𝔫 h𝔫 he𝔫 hne ↦
      absurd (hn ⟨𝔫, h𝔫⟩ fun h ↦ hne (congrArg MaximalSpectrum.asIdeal h)) he𝔫
  have hsub : e • (⊤ : Submodule R R) = TauCeti.cornerSubmodule R e e := by
    ext x
    rw [he.mem_smul_top_iff_smul_eq_self, TauCeti.mem_cornerSubmodule_iff R he he, smul_eq_mul]
    exact ⟨fun h ↦ by rw [h, mul_comm, h], fun h ↦ by
      conv_lhs => rw [← h]
      rw [← mul_assoc, ← mul_assoc, he.eq, h]⟩
  let eLin : ↥(e • (⊤ : Submodule R R)) ≃ₗ[R] he.Corner :=
    (LinearEquiv.ofEq _ _ hsub).trans (he.cornerLinearEquivCornerSubmodule (R := R)).symm
  have hcomp : eLin.toLinearMap ∘ₗ TauCeti.smulTopRetraction (S := R) e =
      Algebra.linearMap R he.Corner :=
    LinearMap.ext fun r ↦ Subtype.ext <| by
      simp [eLin, TauCeti.coe_smulTopRetraction_apply, smul_eq_mul, mul_comm]
  have hloc : IsLocalizedModule m.asIdeal.primeCompl (Algebra.linearMap R he.Corner) :=
    hcomp ▸ IsLocalizedModule.of_linearEquiv m.asIdeal.primeCompl
      (TauCeti.smulTopRetraction (S := R) e) eLin
  exact (isLocalizedModule_iff_isLocalization' m.asIdeal.primeCompl he.Corner).mp hloc

/-- The canonical `R`-algebra equivalence between the corner `he.Corner` and
`Localization.AtPrime m.asIdeal` when `e ∉ m.asIdeal` and `e ∈ n.asIdeal` for all maximal
`n ≠ m`. -/
noncomputable def cornerAlgEquivLocalizationAtPrime (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) :
    he.Corner ≃ₐ[R] Localization.AtPrime m.asIdeal :=
  letI := he.isLocalization_corner m hm hn
  IsLocalization.algEquiv m.asIdeal.primeCompl he.Corner (Localization.AtPrime m.asIdeal)

@[simp]
theorem cornerAlgEquivLocalizationAtPrime_apply (m : MaximalSpectrum R) (hm : e ∉ m.asIdeal)
    (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) (y : he.Corner) :
    he.cornerAlgEquivLocalizationAtPrime m hm hn y =
      algebraMap R (Localization.AtPrime m.asIdeal) y.val := by
  have hy : algebraMap R he.Corner y.val = y := Subtype.ext <| by
    simp only [Corner.val_algebraMap, smul_eq_mul, he.corner_val_mul]
  conv_lhs => rw [← hy]
  exact (he.cornerAlgEquivLocalizationAtPrime m hm hn).commutes y.val

theorem cornerAlgEquivLocalizationAtPrime_symm_algebraMap (m : MaximalSpectrum R)
    (hm : e ∉ m.asIdeal) (hn : ∀ n : MaximalSpectrum R, n ≠ m → e ∈ n.asIdeal) (x : R) :
    (he.cornerAlgEquivLocalizationAtPrime m hm hn).symm
        (algebraMap R (Localization.AtPrime m.asIdeal) x) =
      algebraMap R he.Corner x :=
  (he.cornerAlgEquivLocalizationAtPrime m hm hn).symm.commutes x

end IsIdempotentElem

namespace OrthogonalIdempotents

variable {R : Type*} [CommRing R] {e : MaximalSpectrum R → R} (he : OrthogonalIdempotents e)
  (hmem : ∀ m, e m ∉ m.asIdeal)
include he hmem

/-- An idempotent in an orthogonal family indexed by `MaximalSpectrum R` with `e m ∉ m.asIdeal`
lies in every other maximal ideal `n ≠ m`. -/
theorem mem_asIdeal_of_ne {m n : MaximalSpectrum R} (hmn : m ≠ n) : e m ∈ n.asIdeal := by
  have h0 : e m * e n ∈ n.asIdeal := by simp [he.ortho hmn]
  exact (n.isMaximal.isPrime.mem_or_mem h0).resolve_right (hmem n)

/-- When an orthogonal family of idempotents `e : MaximalSpectrum R → R` satisfies
`e m ∉ m.asIdeal`, the corner `(he.idem m).Corner` is a localization of `R` at `m.asIdeal`. -/
theorem isLocalization_corner (m : MaximalSpectrum R) :
    IsLocalization.AtPrime (he.idem m).Corner m.asIdeal :=
  (he.idem m).isLocalization_corner m (hmem m) fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm

/-- The canonical `R`-algebra equivalence between the corner `(he.idem m).Corner` and
`Localization.AtPrime m.asIdeal`. -/
noncomputable def cornerAlgEquivLocalizationAtPrime (m : MaximalSpectrum R) :
    (he.idem m).Corner ≃ₐ[R] Localization.AtPrime m.asIdeal :=
  (he.idem m).cornerAlgEquivLocalizationAtPrime m (hmem m)
    fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm

/-- `OrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime` is the single-idempotent corner
equivalence applied to `he.idem m`. -/
theorem cornerAlgEquivLocalizationAtPrime_eq (m : MaximalSpectrum R) :
    he.cornerAlgEquivLocalizationAtPrime hmem m =
      (he.idem m).cornerAlgEquivLocalizationAtPrime m (hmem m)
        fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm := (rfl)

@[simp]
theorem cornerAlgEquivLocalizationAtPrime_apply (m : MaximalSpectrum R)
    (y : (he.idem m).Corner) :
    he.cornerAlgEquivLocalizationAtPrime hmem m y =
      algebraMap R (Localization.AtPrime m.asIdeal) y.val :=
  (he.idem m).cornerAlgEquivLocalizationAtPrime_apply m (hmem m)
    (fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm) y

theorem cornerAlgEquivLocalizationAtPrime_symm_algebraMap (m : MaximalSpectrum R) (x : R) :
    (he.cornerAlgEquivLocalizationAtPrime hmem m).symm
        (algebraMap R (Localization.AtPrime m.asIdeal) x) =
      algebraMap R (he.idem m).Corner x :=
  (he.idem m).cornerAlgEquivLocalizationAtPrime_symm_algebraMap m (hmem m)
    (fun _ hnm ↦ he.mem_asIdeal_of_ne hmem hnm.symm) x

end OrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

variable {R : Type*} [CommRing R] [Fintype (MaximalSpectrum R)]
  {e : MaximalSpectrum R → R} (he : CompleteOrthogonalIdempotents e) (hmem : ∀ m, e m ∉ m.asIdeal)

/-- When a complete orthogonal family of idempotents `e : MaximalSpectrum R → R` satisfies
`e m ∉ m.asIdeal`, `R` is canonically isomorphic as an `R`-algebra to
`MaximalSpectrum.PiLocalization R`, by composing Mathlib's corner-product decomposition with the
per-corner localization equivalences. -/
noncomputable def toPiLocalizationEquiv : R ≃ₐ[R] MaximalSpectrum.PiLocalization R :=
  (he.algEquivOfIsMulCentral (R := R)
    fun _ ↦ Set.mem_center_iff.mp (Semigroup.mem_center_iff.mpr fun _ ↦ mul_comm ..)).trans
    (AlgEquiv.piCongrRight fun m ↦
      he.toOrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime hmem m)

@[simp]
theorem toPiLocalizationEquiv_apply_apply (x : R) (m : MaximalSpectrum R) :
    he.toPiLocalizationEquiv hmem x m = algebraMap R (Localization.AtPrime m.asIdeal) x := by
  simpa only [Algebra.algebraMap_self, RingHom.id_apply, Pi.algebraMap_apply] using
    congr_fun ((he.toPiLocalizationEquiv hmem).commutes x) m

/-- The inverse of `toPiLocalizationEquiv` sums the lifted corner components over all maximal
ideals. -/
@[simp]
theorem toPiLocalizationEquiv_symm_apply (y : MaximalSpectrum.PiLocalization R) :
    (he.toPiLocalizationEquiv hmem).symm y =
      ∑ m : MaximalSpectrum R,
        ((he.toOrthogonalIdempotents.cornerAlgEquivLocalizationAtPrime hmem m).symm (y m)).val := by
  rw [toPiLocalizationEquiv, AlgEquiv.symm_trans_apply,
    CompleteOrthogonalIdempotents.algEquivOfIsMulCentral_symm_apply,
    AlgEquiv.piCongrRight_symm]
  simp only [AlgEquiv.piCongrRight_apply]

end CompleteOrthogonalIdempotents
