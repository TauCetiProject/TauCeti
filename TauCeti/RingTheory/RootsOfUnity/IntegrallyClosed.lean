/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.GroupTheory.Torsion.Map

/-!
# Roots of unity do not leave an integrally closed subring

If `R` is integrally closed in `A`, then `R` and `A` have the same `n`-th roots of unity for every
`n ≠ 0`: an `n`-th root of unity `x` of `A` is a root of the monic polynomial `X ^ n - 1`, so it is
integral over `R` and therefore comes from `R`.

The typical use is `R` a valuation ring and `A` its fraction field, where it says that all roots of
unity of the field are already units of the valuation ring.

## Main results

* `TauCeti.restrictRootsOfUnity_bijective`: the inclusion `R → A` induces a bijection on
  `n`-th roots of unity.
* `TauCeti.rootsOfUnityMulEquiv`: the inclusion `R → A` restricts to an
  isomorphism `μ_n(R) ≃* μ_n(A)`.
* `TauCeti.torsionUnitsMulEquiv`: the inclusion `R → A` restricts to an isomorphism between the
  groups of all roots of unity of `R` and of `A`.
-/

public section

namespace TauCeti

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] [IsIntegrallyClosedIn R A]
variable (n : ℕ) [NeZero n]

/-- If `R` is integrally closed in `A` and `n ≠ 0`, restricting the inclusion `R → A` to `n`-th
roots of unity is a bijection `μ_n(R) → μ_n(A)`. -/
theorem restrictRootsOfUnity_bijective :
    Function.Bijective (restrictRootsOfUnity (algebraMap R A) n) := by
  have hinj : Function.Injective (algebraMap R A) := IsIntegralClosure.algebraMap_injective R R A
  refine ⟨fun x y h => Subtype.ext (Units.map_injective hinj (congrArg Subtype.val h)), fun ξ => ?_⟩
  have hξ : ((ξ : Aˣ) : A) ^ n = 1 := (mem_rootsOfUnity' n _).1 ξ.property
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (A := A) (NeZero.pos n) (hξ ▸ isIntegral_one)
  have hyn : y ^ n = 1 := hinj (by rw [map_pow, hy, hξ, map_one])
  exact ⟨rootsOfUnity.mkOfPowEq y hyn, by ext; simpa using hy⟩

/-- If `R` is integrally closed in `A`, the inclusion `R → A` identifies the `n`-th roots of unity
of `R` with those of `A`. -/
noncomputable def rootsOfUnityMulEquiv : rootsOfUnity n R ≃* rootsOfUnity n A :=
  MulEquiv.ofBijective (restrictRootsOfUnity (algebraMap R A) n)
    (restrictRootsOfUnity_bijective R A n)

@[simp] theorem coe_rootsOfUnityMulEquiv (x : rootsOfUnity n R) :
    ((rootsOfUnityMulEquiv R A n x : Aˣ) : A) = algebraMap R A ((x : Rˣ) : R) := by
  simp [rootsOfUnityMulEquiv]

/-- The inverse of `rootsOfUnityMulEquiv`, read in `A`: the root of unity of `R` that an `n`-th
root of unity `x` of `A` comes from maps back to `x`. -/
@[simp] theorem algebraMap_rootsOfUnityMulEquiv_symm_apply (x : rootsOfUnity n A) :
    algebraMap R A (((rootsOfUnityMulEquiv R A n).symm x : Rˣ) : R) = ((x : Aˣ) : A) := by
  rw [← coe_rootsOfUnityMulEquiv, MulEquiv.apply_symm_apply]

/-- Over an integrally closed subring, every element of the ambient algebra whose positive
power is one descends to a root of unity of the subring. -/
theorem exists_rootsOfUnity_algebraMap_eq {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [IsIntegrallyClosedIn R A] {n : ℕ} [NeZero n] {w : A} (hw : w ^ n = 1) :
    ∃ ζ : rootsOfUnity n R, algebraMap R A ((ζ : Rˣ) : R) = w := by
  let x := rootsOfUnity.mkOfPowEq w hw
  refine ⟨(rootsOfUnityMulEquiv R A n).symm x, ?_⟩
  rw [algebraMap_rootsOfUnityMulEquiv_symm_apply, rootsOfUnity.coe_mkOfPowEq]

private theorem torsionMap_unitsMap_algebraMap_bijective (R A : Type*) [CommRing R] [CommRing A]
    [Algebra R A] [IsIntegrallyClosedIn R A] :
    Function.Bijective (Units.map (algebraMap R A : R →* A)).torsionMap := by
  refine ⟨MonoidHom.torsionMap_injective
    (Units.map_injective (IsIntegralClosure.algebraMap_injective R R A)), fun x ↦ ?_⟩
  obtain ⟨n, hn, hx⟩ := isOfFinOrder_iff_pow_eq_one.1 (CommGroup.isOfFinOrder_coe_torsion x)
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ, hζ⟩ := exists_rootsOfUnity_algebraMap_eq (R := R) (w := ((x : Aˣ) : A)) <| by
    rw [← Units.val_pow_eq_pow_val, hx, Units.val_one]
  exact ⟨⟨ζ, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, (mem_rootsOfUnity _ _).1 ζ.property⟩⟩,
    Subtype.ext (Units.ext (by simpa using hζ))⟩

/-- If `R` is integrally closed in `A`, the inclusion `R → A` identifies the group of all roots of
unity of `R` with that of `A`. -/
noncomputable def torsionUnitsMulEquiv (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [IsIntegrallyClosedIn R A] : CommGroup.torsion Rˣ ≃* CommGroup.torsion Aˣ :=
  .ofBijective _ (torsionMap_unitsMap_algebraMap_bijective R A)

/-- `torsionUnitsMulEquiv` is the inclusion `R → A` on roots of unity. -/
@[simp]
theorem coe_torsionUnitsMulEquiv (x : CommGroup.torsion Rˣ) :
    ((torsionUnitsMulEquiv R A x : Aˣ) : A) = algebraMap R A ((x : Rˣ) : R) := by
  simp [torsionUnitsMulEquiv]

/-- The inverse of `torsionUnitsMulEquiv`, read in `A`: the root of unity of `R` that a root of
unity `x` of `A` comes from maps back to `x`. -/
@[simp]
theorem algebraMap_torsionUnitsMulEquiv_symm_apply (x : CommGroup.torsion Aˣ) :
    algebraMap R A (((torsionUnitsMulEquiv R A).symm x : Rˣ) : R) = ((x : Aˣ) : A) := by
  rw [← coe_torsionUnitsMulEquiv, MulEquiv.apply_symm_apply]

end TauCeti
