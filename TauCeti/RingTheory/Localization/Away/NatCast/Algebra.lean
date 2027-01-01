/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Localization.Algebra
public import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Scalars from `R[1/n]` on `A[1/n]`

Let `K = R[1/n]` for a natural number `n`, and let `A` be an `R`-algebra. Then `A[1/n]` is a
`K`-algebra, and the map `A[1/n] → B[1/n]` induced by a ring homomorphism `A → B` that respects the
scalars from `R` respects the scalars from `K`. The case used for `p`-adic period rings is
`ℚ_[p] = ℤ_[p][1/p]` (`PadicInt.isLocalization_away_p`): for a `ℤ_[p]`-algebra `A`, the ring
`A[1/p]` is a `ℚ_[p]`-algebra.

## Main definitions

* `Localization.awayNatCastAlgebra`: the `K`-algebra structure on `A[1/n]`.
* `Localization.awayNatCastMapₐ`: the `K`-algebra map `A[1/n] → B[1/n]` induced by an `R`-algebra
  map `A → B`.
* `Localization.awayNatCastEquivₐ`: the isomorphism `A[1/n] ≃ B[1/n]` induced by an isomorphism
  `A ≃ B` of `R`-algebras.

## Main results

* `Localization.isScalarTower_awayNatCastAlgebra`: it extends the `R`-algebra structure.
* `Localization.isLocalizedModule_toAlgHom_awayNatCast`: `A → A[1/n]` is the localization of `A` at
  the powers of `n`, as a map of `R`-modules.

## Provenance

The scalar structure follows David Loeffler's TauCeti pull request #67228, which puts the
`ℚ_[p]`-algebra structure on `B⁺_cris`.
-/

public section

namespace Localization

variable (R K : Type*) [CommSemiring R] [CommSemiring K] [Algebra R K] (n : ℕ)
  [IsLocalization.Away (n : R) K]

section Algebra

variable (A : Type*) [CommSemiring A] [Algebra R A]

/-- For an `R`-algebra `A`, the ring `A[1/n]` is the localization of `A` at the image of the powers
of `n` in `R`. -/
local instance : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers (n : R)))
    (Localization.Away (n : A)) :=
  isLocalization_algebraMapSubmonoid_powers_natCast n (algebraMap R A)

/-- If `K = R[1/n]` and `A` is an `R`-algebra, then `A[1/n]` is a `K`-algebra. For example, `A[1/p]`
is a `ℚ_[p]`-algebra for a `ℤ_[p]`-algebra `A`. This is not an instance: `A[1/n]` may already have
a `K`-algebra structure, for instance when `A` is itself a `K`-algebra. -/
noncomputable abbrev awayNatCastAlgebra : Algebra K (Localization.Away (n : A)) :=
  localizationAlgebra (Submonoid.powers (n : R)) A

/-- For `K = R[1/n]`, the `K`-algebra structure `Localization.awayNatCastAlgebra` on `A[1/n]`
extends the `R`-algebra structure. -/
theorem isScalarTower_awayNatCastAlgebra :
    letI := awayNatCastAlgebra R K n A
    IsScalarTower R K (Localization.Away (n : A)) :=
  isScalarTower_localizationAlgebra (Submonoid.powers (n : R)) A

/-- For an `R`-algebra `A`, the map `A → A[1/n]` is the localization of the `R`-module `A` at the
powers of the natural number `n` in `R`. -/
theorem isLocalizedModule_toAlgHom_awayNatCast :
    IsLocalizedModule (Submonoid.powers (n : R))
      (IsScalarTower.toAlgHom R A (Localization.Away (n : A))).toLinearMap :=
  isLocalizedModule_iff_isLocalization.mpr inferInstance

end Algebra

variable {R} {A B : Type*} [CommSemiring A] [CommSemiring B] [Algebra R A] [Algebra R B]

section Map

variable [Algebra K (Localization.Away (n : A))] [Algebra K (Localization.Away (n : B))]
  [IsScalarTower R K (Localization.Away (n : A))] [IsScalarTower R K (Localization.Away (n : B))]

/-- Let `K = R[1/n]`. An `R`-algebra map `f : A → B` induces a `K`-algebra map
`A[1/n] → B[1/n]`. -/
noncomputable def awayNatCastMapₐ (f : A →ₐ[R] B) :
    Localization.Away (n : A) →ₐ[K] Localization.Away (n : B) :=
  IsLocalization.mapₐ (Submonoid.powers (n : R)) K _ _ f

@[simp]
theorem coe_awayNatCastMapₐ (f : A →ₐ[R] B) :
    ⇑(awayNatCastMapₐ K n f) = awayNatCastMap n (f : A →+* B) :=
  congrArg DFunLike.coe <| IsLocalization.map_unique
    (Algebra.algebraMapSubmonoid_le_comap (Submonoid.powers (n : R)) f)
    (awayNatCastMap n (f : A →+* B)) (awayNatCastMap_algebraMap n (f : A →+* B))

end Map

section Equiv

/-- An isomorphism `A ≃ B` of `R`-algebras induces an isomorphism `A[1/n] ≃ B[1/n]` of
`R`-algebras. -/
noncomputable def awayNatCastEquivₐ (e : A ≃ₐ[R] B) :
    Localization.Away (n : A) ≃ₐ[R] Localization.Away (n : B) :=
  IsLocalization.algEquivOfAlgEquiv (M := .powers (n : A)) (T := .powers (n : B)) _ _ e
    (by rw [Submonoid.map_powers, map_natCast])

@[simp]
theorem coe_awayNatCastEquivₐ (e : A ≃ₐ[R] B) :
    ⇑(awayNatCastEquivₐ n e) = awayNatCastMap n (e : A →+* B) := by
  rw [awayNatCastMap_def n _ (Submonoid.powers_le.mpr (by simp))]
  exact congrArg DFunLike.coe (IsLocalization.algEquivOfAlgEquiv_eq_map
    (S := Localization.Away (n : A)) (Q := Localization.Away (n : B)) (h := e)
    (by rw [Submonoid.map_powers, map_natCast]))

@[simp]
theorem coe_awayNatCastEquivₐ_symm (e : A ≃ₐ[R] B) :
    ⇑(awayNatCastEquivₐ n e).symm = awayNatCastMap n (e.symm : B →+* A) := by
  rw [awayNatCastEquivₐ, IsLocalization.algEquivOfAlgEquiv_symm]
  exact coe_awayNatCastEquivₐ n e.symm

end Equiv

end Localization
