/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Ext.BassModule
public import TauCeti.RingTheory.Polynomial.Cyclotomic.HabiroComplete
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Localization.Laurent
import TauCeti.RingTheory.Localization.BassModule

/-!
# Habiro-complete modules as an `Ext`-orthogonal

Let `R` be a commutative ring and `S⁻¹R[q]` the localization of `R[q]` at all `q ^ m - 1` with
`m ≥ 1`. An `R[q]`-module `M` is Habiro-complete (`TauCeti.IsHabiroComplete`) if and only if
`Hom(S⁻¹R[q], M) = 0` and `Ext¹(S⁻¹R[q], M) = 0`
(`TauCeti.isHabiroComplete_iff_subsingleton_hom_and_subsingleton_ext_one`); the higher `Ext`
groups vanish for every `M`, since `S⁻¹R[q]` is a sequential colimit of free modules of rank one and
so has projective dimension at most one (`ModuleCat.hasProjectiveDimensionLT_succ_of_isColimit`).
For a module over the Laurent polynomials `R[q, q⁻¹]` one can compute `Hom` and `Ext¹` over
`R[q, q⁻¹]`, out of the localization of `R[q, q⁻¹]`
(`TauCeti.isHabiroComplete_iff_subsingleton_hom_and_subsingleton_ext_one_laurent`).

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Appendix B, Lemma B.2
  and its proof.
-/

public section

open CategoryTheory CategoryTheory.Abelian LaurentPolynomial Polynomial Finset

universe u

namespace TauCeti

variable {R : Type u} [CommRing R] (L : Type u) [CommRing L]

/-- **Habiro-completeness as an `Ext`-orthogonality.** For the localization `L` of `R[X]` at all
`X ^ m - 1` with `m ≥ 1`, an `R[X]`-module `M` is Habiro-complete if and only if `Hom(L, M)` and
`Ext¹(L, M)` vanish. -/
theorem isHabiroComplete_iff_subsingleton_hom_and_subsingleton_ext_one [Algebra R[X] L]
    [IsLocalization (xPowSubOneSubmonoid R) L] (M : Type u) [AddCommGroup M] [Module R[X] M] :
    IsHabiroComplete R M ↔ Subsingleton (L →ₗ[R[X]] M) ∧
      Subsingleton (Ext.{u} (ModuleCat.of R[X] L) (ModuleCat.of R[X] M) 1) := by
  have h := ModuleCat.bijective_seqTelescope_iff_subsingleton_hom_and_subsingleton_ext_one
    (.of R[X] M)
    (BassModule.exact_bassDiff_linearCombination_mk' _
      (exists_dvd_prod_Ico_xPowSubOneDenominator R) L)
    (BassModule.linearCombination_mk'_surjective _
      (exists_dvd_prod_Ico_xPowSubOneDenominator R) L)
  simpa only [coe_xPowSubOneDenominator, ← isHabiroComplete_iff] using h

/-- For the localization `L` of `R[T;T⁻¹]` at all `1 - T ^ m` with `m ≥ 1`, an `R[T;T⁻¹]`-module `M`
is Habiro-complete as an `R[X]`-module if and only if `Hom(L, M)` and `Ext¹(L, M)`, computed over
`R[T;T⁻¹]`, vanish. -/
theorem isHabiroComplete_iff_subsingleton_hom_and_subsingleton_ext_one_laurent [Algebra R[T;T⁻¹] L]
    [IsLocalization (LaurentLocalization.denominators R) L] (M : Type u) [AddCommGroup M]
    [Module R[T;T⁻¹] M] [Module R[X] M] [IsScalarTower R[X] R[T;T⁻¹] M] :
    IsHabiroComplete R M ↔ Subsingleton (L →ₗ[R[T;T⁻¹]] M) ∧
      Subsingleton (Ext.{u} (ModuleCat.of R[T;T⁻¹] L) (ModuleCat.of R[T;T⁻¹] M) 1) := by
  have := (LaurentLocalization.isLocalization_iff_map_xPowSubOneSubmonoid R L).1 inferInstance
  -- The images of the `X ^ (n + 1) - 1` are cofinal among the images of the denominators.
  let b (n : ℕ) : (xPowSubOneSubmonoid R).map (toLaurent : R[X] →+* R[T;T⁻¹]) :=
    ⟨algebraMap R[X] R[T;T⁻¹] (X ^ (n + 1) - 1), by
      rw [algebraMap_eq_toLaurent]
      exact Submonoid.mem_map_of_mem _ (X_pow_sub_one_mem_xPowSubOneSubmonoid R n)⟩
  have hb (i : ℕ) (s : (xPowSubOneSubmonoid R).map (toLaurent : R[X] →+* R[T;T⁻¹])) :
      ∃ j ≥ i, (s : R[T;T⁻¹]) ∣ ∏ k ∈ Ico i j, (b k : R[T;T⁻¹]) := by
    obtain ⟨_, p, hp, rfl⟩ := s
    obtain ⟨j, hij, hj⟩ := exists_dvd_prod_Ico_X_pow_sub_one_of_mem R i hp
    exact ⟨j, hij, by simpa [b, map_prod] using map_dvd (toLaurent : R[X] →+* R[T;T⁻¹]) hj⟩
  rw [isHabiroComplete_iff, ← coe_seqTelescope_algebraMap (S := R[T;T⁻¹])]
  exact ModuleCat.bijective_seqTelescope_iff_subsingleton_hom_and_subsingleton_ext_one
    (.of R[T;T⁻¹] M)
    (BassModule.exact_bassDiff_linearCombination_mk' b hb L)
    (BassModule.linearCombination_mk'_surjective b hb L)

end TauCeti
