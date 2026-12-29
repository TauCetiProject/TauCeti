/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.SInteger.IntegralClosure
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit
public import TauCeti.RingTheory.Norm.IntegralRestrict
import TauCeti.RingTheory.Localization.FiniteDimensional

/-!
# Norms of units of rings of S-integers

For an integral extension of Dedekind domains with fraction fields `K ⊆ L`, the field norm
takes units supported above `S` to `S`-units. This is the arithmetic map used for transfer
in degree one (Weibel, *The K-book*, V.6.6.3–4). The support may be infinite.

* `Set.unitNorm` acts on the subgroups of field units. It commutes with enlarging the
  support and composes in towers.
* `Set.projectiveNorm_inclusion_integer_primesAbove` gives the enlargement square on integers.
* `Set.unitEquivUnitsInteger_unitNorm` identifies this map on units of the two
  S-integer rings with the determinant of multiplication whenever the upper ring is module-finite.
  No choice of a free basis is needed.

The construction uses Mathlib's `Algebra.intNormAux` on the given fields and
`IsDedekindDomain.isIntegralClosure_integer_primesAbove`. For infinite field extensions
the norm has Mathlib's constant value one.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (S : Set (HeightOneSpectrum R))
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
  {B : Type*} [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L] [Algebra K L]
  [Algebra R L] [IsScalarTower R K L] [IsScalarTower R B L]

/-- The norm from units supported on primes above `S` to `S`-units. -/
noncomputable def unitNorm : (primesAbove R B S).unit L →* S.unit K :=
  (S.unitEquivUnitsInteger K).symm.toMonoidHom.comp
    ((Units.map (Algebra.intNormAux (S.integer K) K L ((primesAbove R B S).integer L))).comp
      ((primesAbove R B S).unitEquivUnitsInteger L).toMonoidHom)

/-- On field units the norm is the restriction of the field norm. -/
@[simp] theorem unitNorm_apply (u : (primesAbove R B S).unit L) :
    (S.unitNorm K u : Kˣ) = Units.map (Algebra.norm K) (u : Lˣ) := by
  apply Units.ext
  simp only [unitNorm, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    unitEquivUnitsInteger_symm_apply_coe, Units.val_mk0, Units.coe_map]
  -- The structure maps of the two subalgebras into their fields are subtype coercions.
  exact (Algebra.map_intNormAux (A := S.integer K) (K := K) (L := L)
      (((primesAbove R B S).unitEquivUnitsInteger L u) : (primesAbove R B S).integer L)).trans
    (congrArg (Algebra.norm K) (val_unitEquivUnitsInteger_apply_coe _ _ u))

/-- The norm commutes with enlarging the set of inverted primes. -/
theorem unitNorm_inclusion {S S' : Set (HeightOneSpectrum R)} (h : S ⊆ S')
    (u : (primesAbove R B S).unit L) :
    S'.unitNorm K (Subgroup.inclusion (unit_mono L (primesAbove_mono R B h)) u) =
      Subgroup.inclusion (unit_mono K h) (S.unitNorm K u) := by
  apply Subtype.ext
  simp

/-- The determinant of multiplication by an upper integer, viewed in the lower
fraction field, is the field norm. -/
@[simp] theorem coe_projectiveNorm_integer_primesAbove
    [Module.Finite (S.integer K) ((primesAbove R B S).integer L)]
    (x : (primesAbove R B S).integer L) :
    (Algebra.projectiveNorm (S.integer K) x : K) = Algebra.norm K (x : L) := by
  have := TauCeti.IsFractionRing.finiteDimensional_of_finite (S.integer K)
    ((primesAbove R B S).integer L) K L
  rw [← Algebra.intNorm_eq_projectiveNorm]
  -- The structure maps into the fraction fields are the two subalgebra inclusions.
  exact Algebra.algebraMap_intNorm (A := S.integer K) (K := K) (L := L) x

/-- Enlarging the support commutes with the determinant norm on the integer rings. -/
theorem projectiveNorm_inclusion_integer_primesAbove {S S' : Set (HeightOneSpectrum R)}
    [Module.Finite (S.integer K) ((primesAbove R B S).integer L)]
    (h : S ⊆ S') (x : (primesAbove R B S).integer L) :
    letI := finite_integer_primesAbove_of_subset (K := K) (B := B) L h
    Algebra.projectiveNorm (S'.integer K)
        (Subalgebra.inclusion (integer_mono L (primesAbove_mono R B h)) x) =
      Subalgebra.inclusion (integer_mono K h) (Algebra.projectiveNorm (S.integer K) x) := by
  apply Subtype.ext
  simp

/-- Under the identification with units of the integer rings, the norm is the
determinant of multiplication on the finite projective module of upper integers. -/
theorem unitEquivUnitsInteger_unitNorm
    [Module.Finite (S.integer K) ((primesAbove R B S).integer L)]
    (u : (primesAbove R B S).unit L) :
    S.unitEquivUnitsInteger K (S.unitNorm K u) =
      Units.map (Algebra.projectiveNorm (S.integer K))
        ((primesAbove R B S).unitEquivUnitsInteger L u) := by
  apply Units.ext
  apply Subtype.ext
  simp

/-- For the identity extension the norm just identifies the two supports by contraction. -/
@[simp] theorem unitNorm_self (u : (primesAbove R R S).unit K) :
    S.unitNorm K u = Subgroup.inclusion (unit_mono K (by
      intro w
      -- Contraction along the identity algebra map fixes the underlying ideal.
      have hw : under R w = w := HeightOneSpectrum.ext (under_asIdeal R w)
      simp [hw])) u := by
  apply Subtype.ext
  simp [Algebra.norm_self]

/-- In a tower, taking the two successive norms agrees with taking the direct norm.
The inclusion identifies the iterated inverse image of `S` with its direct inverse image. -/
theorem unitNorm_unitNorm {C : Type*} [CommRing C] [IsDedekindDomain C]
    [Algebra B C] [Algebra R C] [IsScalarTower R B C]
    [Algebra.IsIntegral B C]
    {M : Type*} [Field M] [Algebra C M] [IsFractionRing C M]
    [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [Algebra B M] [IsScalarTower B L M] [IsScalarTower B C M]
    [Algebra R M] [IsScalarTower R K M]
    (u : (primesAbove B C (primesAbove R B S)).unit M) :
    letI : Algebra.IsIntegral R C := Algebra.IsIntegral.trans B
    letI := IsScalarTower.to₁₃₄ R K L M
    letI := IsScalarTower.to₁₂₄ R B L M
    letI := IsScalarTower.to₁₃₄ R B C M
    S.unitNorm K ((primesAbove R B S).unitNorm L u) =
      S.unitNorm K (B := C) (L := M) (Subgroup.inclusion (unit_mono M
        (by intro w; simp [under_under B])) u) := by
  apply Subtype.ext
  apply Units.ext
  simp [Algebra.norm_norm]

variable (B L) in
/-- Extending a unit to the upper integer ring and taking its norm raises it to
the degree of the field extension. -/
@[simp] theorem unitNorm_map_algebraMap
    (u : (S.integer K)ˣ) :
    S.unitNorm K (((primesAbove R B S).unitEquivUnitsInteger L).symm
      (Units.map (algebraMap (S.integer K) ((primesAbove R B S).integer L)) u)) =
      (S.unitEquivUnitsInteger K).symm u ^ Module.finrank K L := by
  apply Subtype.ext
  apply Units.ext
  simp [Algebra.norm_algebraMap]

end Set
