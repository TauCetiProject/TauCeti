/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.FractionalIdeal.Operations
public import Mathlib.RingTheory.PicardGroup

import TauCeti.RingTheory.PicardGroup.Submodule

/-!
# Operations on fractional ideals

Facts about Mathlib's `FractionalIdeal.ringEquivOfRingEquiv`, the transport of fractional
ideals along a ring equivalence `f : R ≃+* R'` extended to fraction rings, and facts about
fractional ideals: a fractional ideal and its integral numerator are invertible together, a
fractional ideal whose underlying `A`-submodule has an `A`-submodule inverse for multiplication is
invertible, and scaling by a unit is cancelled by scaling by its inverse. The principal-ideal map
has the base-ring units as its kernel and is unchanged by negation of a generator.

The principal-map kernel is adapted from Michael Stoll's elliptic-curves formalisation
(`github.com/MichaelStollBayreuth/EllipticCurves`, `EllipticCurves/Mathlib/FractionalIdeal.lean`
at pin `66889eada51a`, Apache 2.0, by Michael Stoll).

## Main results

* `FractionalIdeal.canonicalEquiv_eq_ringEquivOfRingEquiv`: the canonical equivalence between the
  fractional ideals of two fraction rings of `R` is transport along the identity.
* `FractionalIdeal.ringEquivOfRingEquiv_coeIdeal`: transport sends the fractional ideal of an ideal
  `I` to that of `Ideal.map f I`.
* `FractionalIdeal.ringEquivOfRingEquiv_le_ringEquivOfRingEquiv_iff`: transport preserves and
  reflects inclusions.
* `FractionalIdeal.mem_ringEquivOfRingEquiv_iff`: `x` lies in the transport of `I` exactly when
  its preimage under the induced isomorphism of fraction rings lies in `I`.
* `FractionalIdeal.toPrincipalIdeal_eq_one_iff`: the principal-map kernel consists of base units.
* `FractionalIdeal.toPrincipalIdeal_neg`: negating a generator preserves its principal ideal.
* `FractionalIdeal.isUnit_num_iff`: a fractional ideal and its integral numerator are invertible
  together, over any localization.
* `FractionalIdeal.isUnit_of_restrictScalars_mul_eq_one`: a fractional ideal is invertible once its
  underlying `A`-submodule times some `A`-submodule `t` equals the image of `R`, over any
  localization.
* `FractionalIdeal.coeToSubmodule_spanSingleton_mul` identifies the underlying submodule of
  `spanSingleton S x * I` with the submodule of `I` scaled by `x`.
* `FractionalIdeal.coeToSubmodule_coeIdeal_mul`: the underlying submodule of the product `I * A` of
  an ideal and a fractional ideal is `I • A`.
* `coeToSubmodule_toPrincipalIdeal_mul` gives the same formula for multiplication by
  `toPrincipalIdeal R L x` in the group of invertible fractional ideals.
* `FractionalIdeal.spanSingleton_inv_mul_cancel_left`: scaling by a unit and then by its inverse
  returns the fractional ideal.
* `FractionalIdeal.spanSingleton_smul_eq` and `FractionalIdeal.spanSingleton_units_smul`: scaling
  the generator of a principal fractional ideal by a unit of the base ring leaves the ideal
  unchanged.
* `FractionalIdeal.mem_spanSingleton_sup_spanSingleton_iff`: the elements of `R x + R y` are the
  combinations `a • x + b • y`.
* `FractionalIdeal.coe_unitsMulEquivSubmodule`: the invertible submodule of an invertible
  fractional ideal is its underlying submodule.
* `FractionalIdeal.tensorEquivMul` and `FractionalIdeal.coe_tensorEquivMul_tmul`: the isomorphism
  `I ⊗ J ≃ I * J` of invertible fractional ideals is multiplication.
* `Ideal.moduleInvertible_of_isUnit_fractionalIdeal`: an ideal invertible in a faithful
  localization is an invertible module over the base ring.
-/

public section

open scoped nonZeroDivisors TensorProduct

namespace FractionalIdeal

section RingEquiv

variable {R R' : Type*} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']

/-- The canonical equivalence between the fractional ideals of two fraction fields of `R` is
transport along the identity ring equivalence. This lets a change of fraction field and a transport
along a ring equivalence be composed by `FractionalIdeal.ringEquivOfRingEquiv_trans_apply`. -/
theorem canonicalEquiv_eq_ringEquivOfRingEquiv (K K' : Type*) [CommRing K] [CommRing K']
    [Algebra R K] [Algebra R K'] [IsFractionRing R K] [IsFractionRing R K'] :
    canonicalEquiv R⁰ K K' = ringEquivOfRingEquiv K K' (RingEquiv.refl R) := by
  let : RingHomInvPair (RingEquiv.refl R : R →+* R) (RingEquiv.refl R).symm :=
    RingHomInvPair.of_ringEquiv (RingEquiv.refl R)
  let : RingHomInvPair ((RingEquiv.refl R).symm : R →+* R) (RingEquiv.refl R) :=
    RingHomInvPair.of_ringEquiv (RingEquiv.refl R).symm
  ext I x
  rw [FractionalIdeal.mem_canonicalEquiv_apply]
  erw [FractionalIdeal.ringEquivOfRingEquiv_apply]
  -- the right-hand side is the image submodule under the semilinear equivalence, presented by
  -- `erw` through the equivalence's coercion; `change` names it so `Submodule.mem_map` fires.
  change _ ↔ x ∈ Submodule.map
      (IsFractionRing.semilinearEquivOfRingEquiv K K' (RingEquiv.refl R)).toLinearMap I.val
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    erw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
      IsFractionRing.ringEquivOfRingEquiv_apply]
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y, hy, ?_⟩
    erw [IsFractionRing.semilinearEquivOfRingEquiv_apply,
      IsFractionRing.ringEquivOfRingEquiv_apply]
    -- what is left is `IsLocalization.map K' (RingHom.id R) _ y = IsLocalization.map K'
    -- ↑(RingEquiv.refl R) _ y`: the coercion of `RingEquiv.refl R` *is* `RingHom.id R`, and the
    -- two remaining field arguments are proofs.
    rfl

/-- Transport of a `coeIdeal` along `FractionalIdeal.ringEquivOfRingEquiv f` is the `coeIdeal` of
the pushforward ideal `Ideal.map f`. This is the fraction-field shadow of `Ideal.map`. -/
@[simp]
theorem ringEquivOfRingEquiv_coeIdeal (K L : Type*)
    [CommRing K] [CommRing L] [Algebra R K] [Algebra R' L] [IsFractionRing R K]
    [IsFractionRing R' L] (f : R ≃+* R')
    (I : Ideal R) :
    ringEquivOfRingEquiv K L f (I : FractionalIdeal R⁰ K) =
      (Ideal.map (f : R →+* R') I : FractionalIdeal R'⁰ L) := by
  -- Pin the `RingHomInvPair` instances to resolve an `f`/`f.symm.symm` defeq diamond, so the `erw`
  -- rewrites below fire without a transparency option.
  let : RingHomInvPair (f : R →+* R') (f.symm : R' →+* R) := RingHomInvPair.of_ringEquiv f
  let : RingHomInvPair (f.symm : R' →+* R) (f : R →+* R') := RingHomInvPair.of_ringEquiv f.symm
  apply FractionalIdeal.coeToSubmodule_injective
  dsimp only
  rw [← FractionalIdeal.val_eq_coe, FractionalIdeal.ringEquivOfRingEquiv_apply_val,
    FractionalIdeal.val_eq_coe, FractionalIdeal.coeToSubmodule_coeIdeal,
    FractionalIdeal.coeToSubmodule_coeIdeal]
  ext x
  simp only [Submodule.mem_map, FractionalIdeal.mem_coeSubmodule]
  constructor
  · rintro ⟨y, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨f r, Ideal.mem_map_of_mem _ hr, by
      erw [IsFractionRing.semilinearEquivOfRingEquiv_algebraMap]⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective (f : R →+* R') f.surjective).mp hs
    exact ⟨algebraMap R K r, ⟨r, hr, rfl⟩, by
      erw [IsFractionRing.semilinearEquivOfRingEquiv_algebraMap]; rfl⟩

/-- Transport of fractional ideals along a ring equivalence preserves and reflects inclusions. -/
@[simp]
theorem ringEquivOfRingEquiv_le_ringEquivOfRingEquiv_iff {K L : Type*} [CommRing K]
    [CommRing L] [Algebra R K] [Algebra R' L] [IsFractionRing R K] [IsFractionRing R' L]
    {f : R ≃+* R'} {I J : FractionalIdeal R⁰ K} :
    ringEquivOfRingEquiv K L f I ≤ ringEquivOfRingEquiv K L f J ↔ I ≤ J := by
  -- `I ≤ J` means `I + J = J`, which an injective additive map preserves and reflects.
  rw [← sup_eq_right, ← sup_eq_right (a := I), sup_eq_add, sup_eq_add, ← map_add,
    (ringEquivOfRingEquiv K L f).injective.eq_iff]

/-- An element lies in the transport of a fractional ideal `I` along `f` if and only if its
preimage under the induced isomorphism of fraction rings lies in `I`. -/
@[simp]
theorem mem_ringEquivOfRingEquiv_iff {K L : Type*} [CommRing K] [CommRing L] [Algebra R K]
    [Algebra R' L] [IsFractionRing R K] [IsFractionRing R' L] {f : R ≃+* R'}
    {I : FractionalIdeal R⁰ K} {x : L} :
    x ∈ ringEquivOfRingEquiv K L f I ↔ (IsFractionRing.ringEquivOfRingEquiv f).symm x ∈ I := by
  rw [← spanSingleton_le_iff_mem, ← spanSingleton_le_iff_mem,
    ← ringEquivOfRingEquiv_le_ringEquivOfRingEquiv_iff (L := L) (f := f),
    ringEquivOfRingEquiv_spanSingleton, RingEquiv.apply_symm_apply]

end RingEquiv

section Localization

variable {R : Type*} [CommRing R] {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P]
  [IsLocalization S P]

/-- The invertible submodule `unitsMulEquivSubmodule I` is the underlying submodule of `I`. -/
@[simp]
theorem coe_unitsMulEquivSubmodule (I : (FractionalIdeal S P)ˣ) :
    ((unitsMulEquivSubmodule I : (Submodule R P)ˣ) : Submodule R P) =
      ((I : FractionalIdeal S P) : Submodule R P) :=
  rfl

/-- The isomorphism `I ⊗ J ≃ I * J` of invertible fractional ideals, given by multiplication
(`FractionalIdeal.coe_tensorEquivMul_tmul`); Mathlib's `Submodule.tensorEquivMul` for their
underlying submodules. -/
noncomputable def tensorEquivMul [FaithfulSMul R P] (I J : (FractionalIdeal S P)ˣ) :
    ((I : FractionalIdeal S P) : Submodule R P) ⊗[R] ((J : FractionalIdeal S P) : Submodule R P)
      ≃ₗ[R] (((I * J : (FractionalIdeal S P)ˣ) : FractionalIdeal S P) : Submodule R P) :=
  TensorProduct.congr (.ofEq _ _ (coe_unitsMulEquivSubmodule I).symm)
      (.ofEq _ _ (coe_unitsMulEquivSubmodule J).symm) ≪≫ₗ
    Submodule.tensorEquivMul _ _ ≪≫ₗ .ofEq _ _ (by rw [← map_mul, coe_unitsMulEquivSubmodule])

/-- The isomorphism `I ⊗ J ≃ I * J` of invertible fractional ideals is multiplication. -/
theorem coe_tensorEquivMul_tmul [FaithfulSMul R P] (I J : (FractionalIdeal S P)ˣ)
    (x : ((I : FractionalIdeal S P) : Submodule R P))
    (y : ((J : FractionalIdeal S P) : Submodule R P)) :
    (tensorEquivMul I J (x ⊗ₜ y) : P) = x * y := by
  rw [tensorEquivMul, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, TensorProduct.congr_tmul, Submodule.coe_tensorEquivMul_tmul,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.coe_ofEq_apply]

/-- A fractional ideal is invertible exactly when its integral numerator is invertible.
This extends Mathlib's `FractionalIdeal.isUnit_num` to any localization. -/
@[simp]
theorem isUnit_num_iff {I : FractionalIdeal S P} :
    IsUnit (I.num : FractionalIdeal S P) ↔ IsUnit I := by
  rw [← den_mul_self_eq_num' S P I, IsUnit.mul_iff,
    and_iff_right ((IsLocalization.map_units P I.den).map (spanSingleton S))]

open scoped Pointwise in
/-- The product of the principal fractional ideal generated by `x` with `I` has underlying
submodule `x • I`. -/
theorem coeToSubmodule_spanSingleton_mul (x : P) (I : FractionalIdeal S P) :
    ((spanSingleton S x * I : FractionalIdeal S P) : Submodule R P) = x • (I : Submodule R P) := by
  rw [coeToSubmodule_mul, coeToSubmodule_spanSingleton, Submodule.span_singleton_mul]

omit [IsLocalization S P] in
/-- The product of an ideal `I` and a fractional ideal `A` has as its underlying submodule the
scalar multiple `I • A`. -/
theorem coeToSubmodule_coeIdeal_mul (I : Ideal R) (A : FractionalIdeal S P) :
    ((I * A : FractionalIdeal S P) : Submodule R P) = I • (A : Submodule R P) := by
  rw [coeToSubmodule_mul]
  refine le_antisymm (Submodule.mul_le.2 fun y hy x hx ↦ ?_)
    (Submodule.smul_le.2 fun r hr x hx ↦ ?_)
  · obtain ⟨r, hr, rfl⟩ := (mem_coeIdeal S).1 hy
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem_smul hr hx
  · rw [Algebra.smul_def]
    exact Submodule.mul_mem_mul (mem_coeIdeal_of_mem S hr) hx

/-- Scaling a fractional ideal by a unit and then by its inverse returns the ideal. -/
theorem spanSingleton_inv_mul_cancel_left (x : Pˣ) (I : FractionalIdeal S P) :
    spanSingleton S ((x⁻¹ : Pˣ) : P) * (spanSingleton S (x : P) * I) = I := by
  rw [← mul_assoc, ← map_mul (spanSingleton _), Units.inv_mul, map_one (spanSingleton _), one_mul]

/-- Scaling the generator of a principal fractional ideal by a unit of the base ring leaves the
ideal unchanged. -/
theorem spanSingleton_smul_eq {r : R} (hr : IsUnit r) (x : P) :
    spanSingleton S (r • x) = spanSingleton S x := by
  rw [← coeToSubmodule_inj, coeToSubmodule_spanSingleton, coeToSubmodule_spanSingleton,
    Submodule.span_singleton_smul_eq hr]

/-- Scaling the generator of a principal fractional ideal by an element of `Rˣ` leaves the ideal
unchanged. -/
@[simp]
theorem spanSingleton_units_smul (u : Rˣ) (x : P) :
    spanSingleton S (u • x) = spanSingleton S x :=
  spanSingleton_smul_eq u.isUnit x

/-- The elements of the fractional ideal `R x + R y` are the combinations `a • x + b • y` with
`a, b ∈ R`. -/
theorem mem_spanSingleton_sup_spanSingleton_iff {x y z : P} :
    z ∈ spanSingleton S x ⊔ spanSingleton S y ↔ ∃ a b : R, a • x + b • y = z := by
  rw [← mem_coeToSubmodule, coeToSubmodule_sup, coeToSubmodule_spanSingleton,
    coeToSubmodule_spanSingleton, ← Submodule.span_union, Set.singleton_union,
    Submodule.mem_span_pair]

/-- **Criterion for invertibility of a fractional ideal.** A fractional ideal whose
`A`-submodule has an `A`-submodule inverse for multiplication, with product the image of `R`,
is invertible. -/
theorem isUnit_of_restrictScalars_mul_eq_one {A : Type*} [CommSemiring A] [Algebra A R]
    [Algebra A P] [IsScalarTower A R P] {I : FractionalIdeal S P} {t : Submodule A P}
    (hinv : (I : Submodule R P).restrictScalars A * t = (1 : Submodule R P).restrictScalars A) :
    IsUnit I := by
  -- The `R`-span of `t` is an inverse of `I` among the `R`-submodules of `P`.
  have hJ : (I : Submodule R P) * Submodule.span R (t : Set P) = 1 := by
    have h := congrArg (fun N : Submodule A P ↦ Submodule.span R (N : Set P)) hinv
    rwa [Submodule.mul_eq_span_mul_set, Submodule.span_span_of_tower,
      Submodule.coe_restrictScalars, Submodule.coe_restrictScalars, Submodule.span_eq,
      ← Submodule.span_mul_span, Submodule.span_eq] at h
  -- Invertible `R`-submodules of `P` are fractional ideals (`unitsMulEquivSubmodule`).
  obtain ⟨u, hu⟩ : IsUnit (I : Submodule R P) := .of_mul_eq_one _ hJ
  exact ⟨unitsMulEquivSubmodule.symm u, coeToSubmodule_inj.mp hu⟩

end Localization

/-- The kernel of the principal-ideal map is the image of `Rˣ`: `toPrincipalIdeal R K u` is trivial
exactly when `u` comes from a unit of `R`. This is the left end of the ideal class exact
sequence. -/
lemma toPrincipalIdeal_eq_one_iff {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (u : Kˣ) :
    toPrincipalIdeal R K u = 1 ↔ ∃ a : Rˣ, Units.map (algebraMap R K : R →* K) a = u := by
  rw [← Units.val_inj, coe_toPrincipalIdeal, Units.val_one, ← coeToSubmodule_inj,
    coeToSubmodule_spanSingleton, coeToSubmodule_one, Submodule.span_singleton_eq_one_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, Units.ext ha.symm⟩, fun ⟨a, ha⟩ ↦ ⟨a, by rw [← ha]; rfl⟩⟩

/-- Negating a generator preserves its principal ideal, because `-1` is a unit of the base ring. -/
@[simp] theorem toPrincipalIdeal_neg {R : Type*} [CommRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (x : Kˣ) :
    toPrincipalIdeal R K (-x) = toPrincipalIdeal R K x := by
  have hneg : toPrincipalIdeal R K (-1 : Kˣ) = 1 :=
    (toPrincipalIdeal_eq_one_iff _).mpr ⟨-1, Units.ext (by simp)⟩
  rw [← neg_one_mul x, map_mul, hneg, one_mul]

end FractionalIdeal

open scoped Pointwise in
/-- Multiplication by the principal ideal generated by `x` scales the underlying submodule
of an invertible fractional ideal by `x`. -/
theorem coeToSubmodule_toPrincipalIdeal_mul {R L : Type*} [CommRing R] [Field L] [Algebra R L]
    [IsFractionRing R L] (x : Lˣ) (I : (FractionalIdeal R⁰ L)ˣ) :
    ((toPrincipalIdeal R L x * I : (FractionalIdeal R⁰ L)ˣ) : Submodule R L) =
      (x : L) • (I : Submodule R L) := by
  rw [Units.val_mul, coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton_mul]

namespace Ideal

-- Extracted from the point-to-class argument adapted from Chris Birkbeck's AINTLIB
-- (`github.com/CBirkbeck/AINTLIB`, `HasseWeil/Pic0/ToClassSurjective.lean`,
-- revision `dev/hasse-weil @ 513e83879e2f`, Apache-2.0).
/-- An integral ideal that is invertible as a fractional ideal in a faithful localization
is an invertible module over the base ring. -/
theorem moduleInvertible_of_isUnit_fractionalIdeal {R : Type*} [CommRing R]
    {S : Submonoid R} {P : Type*} [CommRing P] [Algebra R P] [IsLocalization S P]
    [FaithfulSMul R P] (I : Ideal R) (hI : IsUnit (I : FractionalIdeal S P)) :
    Module.Invertible R I := by
  let U : (Submodule R P)ˣ := FractionalIdeal.unitsMulEquivSubmodule hI.unit
  have hU : (U : Submodule R P) = (I : FractionalIdeal S P).coeToSubmodule :=
    congrArg FractionalIdeal.coeToSubmodule hI.unit_spec
  have hmap : Submodule.map (Algebra.linearMap R P) I =
      (I : FractionalIdeal S P).coeToSubmodule := by
    rw [FractionalIdeal.coeToSubmodule_coeIdeal, IsLocalization.coeSubmodule]
  let e : I ≃ₗ[R] U :=
    (Submodule.equivMapOfInjective (Algebra.linearMap R P)
      (FaithfulSMul.algebraMap_injective R P) I).trans
      ((LinearEquiv.ofEq _ _ hmap).trans (LinearEquiv.ofEq _ _ hU.symm))
  exact Module.Invertible.congr e.symm

end Ideal
