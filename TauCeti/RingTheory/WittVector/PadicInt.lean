/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Frobenius

import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.WittVector.PadicConstants
import TauCeti.RingTheory.WittVector.Units

/-!
# The map `ℤ_p → 𝕎 R` for a ring `R` of characteristic `p`

Mathlib identifies the `p`-adic integers with the Witt vectors of `𝔽_p`
(`WittVector.fromPadicInt : ℤ_[p] →+* 𝕎 (ZMod p)`). For a ring `R` of characteristic `p`, the
unique ring homomorphism `ZMod p → R` induces `𝕎 (ZMod p) → 𝕎 R`, and composing gives the
structure map `ℤ_[p] → 𝕎 R` (`TauCeti.WittVector.padicIntHom`). For `R = 𝒪_F` this is the
structure map `ℤ_p → A_inf`, the ring map underlying the projection of `Spa(A_inf, A_inf)`, and of
the period domain of the Fargues–Fontaine curve inside it, to `Spa(ℤ_p, ℤ_p)`.

The map is natural in `R`, so the Witt-vector Frobenius, which in characteristic `p` is the map
induced by the Frobenius of `R`, fixes it: Frobenius is a map over `ℤ_p`. Like every ring
homomorphism out of `ℤ_[p]`, the map is continuous for every adic topology on `𝕎 R` defined by an
ideal containing `p`, such as the `(p, [ϖ])`-adic topology of `A_inf`
(`PadicInt.continuous_of_isAdic`, in `TauCeti.RingTheory.Huber.Padic.Basic`).

## Main definitions

* `TauCeti.WittVector.padicIntHom`: the ring homomorphism `ℤ_[p] → 𝕎 R`.

## Main results

* `TauCeti.WittVector.padicIntHom_zmod`: for `R = ZMod p` it is `WittVector.fromPadicInt`.
* `TauCeti.WittVector.coeff_algebraMap_padicInt`: the Witt-vector coefficients of the image of
  `x : ℤ_[p]` under any `ℤ_p`-algebra structure on `𝕎 R` are the images of those of `x`.
* `TauCeti.WittVector.padicIntHom_injective`: it is injective.
* `TauCeti.WittVector.instCharZero`: Witt vectors of a ring of characteristic `p` have
  characteristic zero.
* `TauCeti.WittVector.instIsTorsionFreePadicInt`: over a reduced ring of characteristic `p`, `𝕎 R`
  is a torsion-free `ℤ_p`-module, for any `ℤ_p`-algebra structure.
* `TauCeti.WittVector.map_comp_padicIntHom`, `TauCeti.WittVector.map_padicIntHom`: it is natural
  in `R`.
* `TauCeti.WittVector.frobenius_comp_padicIntHom`, `TauCeti.WittVector.frobenius_padicIntHom`:
  Frobenius fixes it.
-/

public section

namespace TauCeti.WittVector

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [CharP R p]

local notation "𝕎" => _root_.WittVector p

/-- **The structure map `ℤ_p → 𝕎 R`** of the Witt vectors of a ring `R` of characteristic `p`:
Mathlib's identification `ℤ_[p] ≅ 𝕎 (ZMod p)` followed by the map of Witt vectors induced by the
unique ring homomorphism `ZMod p → R`. -/
noncomputable def padicIntHom : ℤ_[p] →+* 𝕎 R :=
  (map (ZMod.castHom (dvd_refl p) R)).comp (fromPadicInt p)

/-- The Witt-vector coefficients of the image of a `p`-adic integer are the images in `R` of its
coefficients in `𝕎 (ZMod p)`. -/
theorem coeff_padicIntHom (x : ℤ_[p]) (n : ℕ) :
    (padicIntHom p R x).coeff n = ZMod.castHom (dvd_refl p) R ((fromPadicInt p x).coeff n) := by
  simp [padicIntHom, map_coeff]

/-- For `R = ZMod p` the structure map is Mathlib's `WittVector.fromPadicInt`. -/
theorem padicIntHom_zmod : padicIntHom p (ZMod p) = fromPadicInt p := by
  ext x n
  simp [coeff_padicIntHom]

/-- For any `ℤ_p`-algebra structure on `𝕎 R`, the Witt-vector coefficients of the image of a
`p`-adic integer are the images in `R` of its coefficients in `𝕎 (ZMod p)`: since `𝕎 R` is
`p`-adically separated, the structure map is `padicIntHom`. -/
theorem coeff_algebraMap_padicInt [Algebra (ZMod p) R] [Algebra ℤ_[p] (𝕎 R)] (x : ℤ_[p]) (n : ℕ) :
    (algebraMap ℤ_[p] (𝕎 R) x).coeff n = algebraMap (ZMod p) R ((fromPadicInt p x).coeff n) := by
  rw [PadicInt.ringHom_eq_of_isHausdorff (algebraMap ℤ_[p] (𝕎 R)) (padicIntHom p R),
    coeff_padicIntHom, RingHom.ext_zmod (algebraMap (ZMod p) R) (ZMod.castHom dvd_rfl R)]

/-- The structure map `ℤ_[p] → 𝕎 R` is injective: `R` is nontrivial, so `ZMod p → R` is injective,
and so is the map it induces on Witt vectors. -/
theorem padicIntHom_injective : Function.Injective (padicIntHom p R) := by
  have := CharP.nontrivial_of_char_ne_one (R := R) (Fact.out : p.Prime).one_lt.ne'
  have hfrom : Function.Injective (fromPadicInt p) :=
    Function.LeftInverse.injective (g := toPadicInt p) fun x => by
      rw [← RingHom.comp_apply, toPadicInt_comp_fromPadicInt, RingHom.id_apply]
  rw [padicIntHom, RingHom.coe_comp]
  exact (map_injective _ (ZMod.castHom (dvd_refl p) R).injective).comp hfrom

/-- The Witt vectors of a ring of characteristic `p` have characteristic zero, since `ℤ_[p]`
injects into them. -/
instance instCharZero : CharZero (𝕎 R) :=
  charZero_of_injective_ringHom (padicIntHom_injective p R)

/-- Over a reduced ring of characteristic `p`, the Witt vectors are a torsion-free module over
`ℤ_p`, for any `ℤ_p`-algebra structure (such as `(padicIntHom p R).toAlgebra`): a nonzero `p`-adic
integer is a unit times a power of `p`, and `p` is a nonzerodivisor of `𝕎 R`. -/
instance instIsTorsionFreePadicInt [IsReduced R] [Algebra ℤ_[p] (𝕎 R)] :
    Module.IsTorsionFree ℤ_[p] (𝕎 R) :=
  .of_smul_eq_zero fun a x h ↦ by
    refine or_iff_not_imp_left.2 fun ha ↦ ?_
    have hu : IsUnit (algebraMap ℤ_[p] (𝕎 R) (PadicInt.unitCoeff ha)) :=
      (PadicInt.unitCoeff ha).isUnit.map _
    -- `a • x = u * (p ^ v * x)` with `u` the image of a unit
    rw [Algebra.smul_def, PadicInt.unitCoeff_spec ha] at h
    simp only [map_mul, map_pow, map_natCast, mul_assoc, hu.mul_right_eq_zero] at h
    exact (pow_mem ((p_mem_nonZeroDivisors_iff_isReduced (p := p)).2 ‹IsReduced R›) _).2 x
      (by rwa [mul_comm])

variable {R} in
/-- **Naturality**: the map of Witt vectors induced by a ring homomorphism `R → S` of rings of
characteristic `p` carries the structure map of `𝕎 R` to that of `𝕎 S`. -/
@[simp]
theorem map_comp_padicIntHom {S : Type*} [CommRing S] [CharP S p] (f : R →+* S) :
    (map f).comp (padicIntHom p R) = padicIntHom p S := by
  ext x n
  rw [RingHom.comp_apply, map_coeff, coeff_padicIntHom, coeff_padicIntHom, ← RingHom.comp_apply,
    RingHom.ext_zmod (f.comp _) (ZMod.castHom (dvd_refl p) S)]

variable {R} in
/-- Naturality of the structure map, applied to a `p`-adic integer. -/
@[simp]
theorem map_padicIntHom {S : Type*} [CommRing S] [CharP S p] (f : R →+* S) (x : ℤ_[p]) :
    map f (padicIntHom p R x) = padicIntHom p S x :=
  congr($(map_comp_padicIntHom p f) x)

/-- **Frobenius is a map over `ℤ_p`**: the Witt-vector Frobenius of `𝕎 R`, which is induced by the
Frobenius of `R`, fixes the structure map `ℤ_[p] → 𝕎 R`. -/
@[simp]
theorem frobenius_comp_padicIntHom : frobenius.comp (padicIntHom p R) = padicIntHom p R := by
  rw [frobenius_eq_map_frobenius, map_comp_padicIntHom]

/-- Frobenius fixes the image of every `p`-adic integer under the structure map. -/
@[simp]
theorem frobenius_padicIntHom (x : ℤ_[p]) : frobenius (padicIntHom p R x) = padicIntHom p R x :=
  congr($(frobenius_comp_padicIntHom p R) x)

end TauCeti.WittVector
