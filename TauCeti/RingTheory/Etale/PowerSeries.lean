/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.Etale.Coordinates
import TauCeti.RingTheory.PowerSeries.Dvd
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.Operator
import TauCeti.RingTheory.RingHom.Etale
import TauCeti.RingTheory.Unramified.AdicCompletion

/-!
# Power series deformations along formally étale algebras

Let `R → S → T` be a tower of commutative rings. An `R`-algebra map `θ : T → B⟦X⟧` whose constant
term is a given map `T → B` is a formal one-parameter deformation of that map; its coefficients
form a Hasse–Schmidt derivation of infinite order. When `B = T` and the constant term is the
identity, `θ` is the Taylor expansion of a family of higher derivations of `T`.

If `T` is formally unramified over `S`, such a deformation is determined by its restriction to `S`
(`Algebra.FormallyUnramified.powerSeries_algHom_ext`): two deformations agreeing on `S` agree
modulo `X`, and `B⟦X⟧` is separated for the `X`-adic topology. If `T` is formally étale over `S`,
then for every `T`-algebra `B`, a deformation `φ : S → B⟦X⟧` of the composite `S → T → B` extends
to a deformation of `T → B` (`Algebra.FormallyEtale.extendPowerSeries`), by formal smoothness and
the `X`-adic completeness of `B⟦X⟧`.

The motivating case is a coordinate: if `T` is formally étale over `R[X]` through `X ↦ x`, the
substitution `p ↦ p (x + X)` extends to an integral Taylor map `T → T⟦X⟧`. Its coefficients are
integral versions of the divided derivatives `(d / dx)ⁿ / n!`, which are therefore defined without
dividing by factorials; this is how the divided derivatives of an étale coordinate are seen to be
integral.

Let `R` have formally étale coordinates `T_i` over `A`. Then the coordinates can be moved: for power
series `b i ∈ R⟦X⟧` with constant coefficients `T_i` there is a unique automorphism of the
`A⟦X⟧`-algebra `R⟦X⟧` that is the identity modulo `X` and sends `T_i` to `b i`
(`RingHom.FormallyEtale.deformCoordinates`). Scaling one coordinate by `1 + X` gives the
automorphisms underlying the `q`-derivatives of a framed algebra.

## Main declarations

* `Algebra.FormallyUnramified.powerSeries_algHom_ext`: two `R`-algebra maps `T → B⟦X⟧` from a
  formally unramified `S`-algebra that agree on `S` and have the same constant terms are equal.
* `Algebra.FormallyEtale.extendPowerSeries`: the extension of a deformation `S → B⟦X⟧` of the
  composite `S → T → B` to a deformation `T → B⟦X⟧` of `T → B`, for `T` formally étale over `S`,
  with `Algebra.FormallyEtale.extendPowerSeries_algebraMap` and
  `Algebra.FormallyEtale.constantCoeff_extendPowerSeries`.
* `Algebra.FormallyEtale.apply_eq_map_extendPowerSeries`: for a ring homomorphism `h : B → B'`,
  every deformation `T → B'⟦X⟧` of the composite `T → B → B'` which agrees on `S` with the image
  of the deformation of `S` is the image of the extension.
* `RingHom.FormallyUnramified.powerSeries_algHom_ext_aeval`: a homomorphism `R⟦X⟧ → B⟦X⟧` of
  `A⟦X⟧`-algebras is determined modulo `X` and on formally unramified coordinates of `R`.
* `RingHom.FormallyEtale.deformCoordinates`: the automorphism of `R⟦X⟧` moving formally étale
  coordinates, with its uniqueness `RingHom.FormallyEtale.eq_deformCoordinates`.
* `RingHom.FormallyEtale.C_dvd_deformCoordinates_sub`: if it moves every coordinate by a multiple of
  a constant, then it moves every power series by a multiple of that constant.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, for Hasse–Schmidt derivations and their behaviour under étale
  maps.
-/

public section

open PowerSeries

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R T] [Algebra S T]

namespace Algebra.FormallyUnramified

/-- **Deformations of a formally unramified algebra are determined on the base.** If `T` is
formally unramified over `S`, two `R`-algebra maps `T → B⟦X⟧` that agree on the image of `S` and
have the same constant terms are equal. -/
theorem powerSeries_algHom_ext [FormallyUnramified S T] {B : Type*} [CommRing B] [Algebra R B]
    {g₁ g₂ : T →ₐ[R] B⟦X⟧} (hS : ∀ s, g₁ (algebraMap S T s) = g₂ (algebraMap S T s))
    (h₀ : ∀ t, constantCoeff (g₁ t) = constantCoeff (g₂ t)) : g₁ = g₂ :=
  AlgHom.toRingHom_injective <|
    ringHom_ext (K := Ideal.span {X}) (RingHom.ext hS) fun t ↦ mk_span_X_eq_iff.mpr (h₀ t)

end Algebra.FormallyUnramified

namespace Algebra.FormallyEtale

variable [Algebra R S] [IsScalarTower R S T] [FormallyEtale S T]
  {B : Type*} [CommRing B] [Algebra R B] [Algebra T B] (φ : S →ₐ[R] B⟦X⟧)
  (hφ : ∀ s, constantCoeff (φ s) = algebraMap T B (algebraMap S T s))

include hφ in
private theorem exists_extendPowerSeries :
    ∃ θ : T →ₐ[R] B⟦X⟧, (∀ s, θ (algebraMap S T s) = φ s) ∧
      ∀ t, constantCoeff (θ t) = algebraMap T B t := by
  -- View `B⟦X⟧` as an `S`-algebra through `φ`; modulo `X` it is `B` with the `S`-structure
  -- coming from `S → T → B`.
  let : Algebra S B⟦X⟧ := φ.toRingHom.toAlgebra
  have : IsScalarTower R S B⟦X⟧ := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  let f : T →ₐ[S] B⟦X⟧ ⧸ Ideal.span {X} :=
    { (Ideal.Quotient.mk (Ideal.span {X})).comp (C.comp (algebraMap T B)) with
      commutes' := fun s ↦ by
        have hs : algebraMap S (B⟦X⟧ ⧸ Ideal.span {X}) s = Ideal.Quotient.mk _ (φ s) := by
          rw [IsScalarTower.algebraMap_apply S B⟦X⟧, Ideal.Quotient.algebraMap_eq,
            RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        simp [hs, mk_span_X_eq_iff, hφ] }
  obtain ⟨θ, hθ⟩ := FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete f
  refine ⟨θ.restrictScalars R, θ.commutes, fun t ↦ ?_⟩
  have h := mk_span_X_eq_iff.mp (AlgHom.congr_fun hθ t)
  rwa [RingHom.comp_apply, constantCoeff_C] at h

/-- Let `T` be a formally étale `S`-algebra and `B` a `T`-algebra. The extension of a deformation
`φ : S → B⟦X⟧` of the composite `S → T → B` to a deformation of the structure map `T → B`: the
`R`-algebra map `T → B⟦X⟧` with constant term `T → B` which agrees with `φ` on `S`. By
`Algebra.FormallyEtale.eq_extendPowerSeries` it is the only such map. For `B = T` it is a
deformation of the identity of `T`. -/
noncomputable def extendPowerSeries : T →ₐ[R] B⟦X⟧ :=
  (exists_extendPowerSeries φ hφ).choose

/-- The extension of `φ` agrees with `φ` on the image of `S`. -/
@[simp]
theorem extendPowerSeries_algebraMap (s : S) :
    extendPowerSeries φ hφ (algebraMap S T s) = φ s :=
  (exists_extendPowerSeries φ hφ).choose_spec.1 s

/-- The extension of `φ` is a deformation of the structure map `T → B`. -/
@[simp]
theorem constantCoeff_extendPowerSeries (t : T) :
    constantCoeff (extendPowerSeries φ hφ t) = algebraMap T B t :=
  (exists_extendPowerSeries φ hφ).choose_spec.2 t

/-- The extension of `φ` is the only deformation of the structure map `T → B` agreeing with `φ`
on `S`. -/
theorem eq_extendPowerSeries {θ : T →ₐ[R] B⟦X⟧} (hS : ∀ s, θ (algebraMap S T s) = φ s)
    (h₀ : ∀ t, constantCoeff (θ t) = algebraMap T B t) : θ = extendPowerSeries φ hφ :=
  FormallyUnramified.powerSeries_algHom_ext (fun s ↦ by rw [hS, extendPowerSeries_algebraMap])
    fun t ↦ by rw [h₀, constantCoeff_extendPowerSeries]

/-- **Naturality of the extension.** For a ring homomorphism `h : B → B'`, a deformation
`g : T → B'⟦X⟧` of the composite `T → B → B'` which agrees on `S` with the image of `φ` is the
image of the extension of `φ` under `h` applied to the coefficients. -/
theorem apply_eq_map_extendPowerSeries {B' : Type*} [CommRing B'] (h : B →+* B')
    {g : T →+* B'⟦X⟧} (hS : ∀ s, g (algebraMap S T s) = map h (φ s))
    (h₀ : ∀ t, constantCoeff (g t) = h (algebraMap T B t)) (t : T) :
    g t = map h (extendPowerSeries φ hφ t) := by
  have key : g = (map h).comp (extendPowerSeries φ hφ).toRingHom :=
    FormallyUnramified.ringHom_ext (R := S) (K := Ideal.span {X})
      (RingHom.ext fun s ↦ by simp [hS])
      fun t ↦ mk_span_X_eq_iff.mpr <| by
        simp [h₀, ← coeff_zero_eq_constantCoeff_apply (map h _), coeff_map]
  simp [key]

end Algebra.FormallyEtale

/-! ### Moving étale coordinates -/

section Coordinates

variable {A R B ι : Type*} [CommRing A] [CommRing R] [Algebra A R] [CommRing B] [Algebra A B]
  {x : ι → R}

/-- **Homomorphisms of power series rings are determined by coordinates.** If `R` is formally
unramified over `A[T_i]`, two homomorphisms `R⟦X⟧ → B⟦X⟧` of `A⟦X⟧`-algebras that agree modulo `X`
and on the coordinates `T_i` are equal. -/
theorem RingHom.FormallyUnramified.powerSeries_algHom_ext_aeval
    (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyUnramified)
    {f g : R⟦X⟧ →ₐ[A⟦X⟧] B⟦X⟧}
    (h₀ : ∀ r, constantCoeff (f (C r)) = constantCoeff (g (C r)))
    (h : ∀ i, f (C (x i)) = g (C (x i))) : f = g :=
  algHomEquiv.symm.injective <| hx.algHom_ext_aeval_of_iInf (I := Ideal.span {X})
    (by simpa only [Ideal.span_singleton_pow] using iInf_span_X_pow_eq_bot)
    (fun r ↦ mk_span_X_eq_iff.2 <| by simpa using h₀ r) fun i ↦ by simpa using h i

namespace RingHom.FormallyEtale

variable (hx : (MvPolynomial.aeval (R := A) x).toRingHom.FormallyEtale) (b : ι → R⟦X⟧)
  (hb : ∀ i, constantCoeff (b i) = x i)

include hx hb in
private theorem exists_deformCoordinates : ∃ γ : R⟦X⟧ ≃ₐ[A⟦X⟧] R⟦X⟧,
    (∀ r, constantCoeff (γ (C r)) = r) ∧ ∀ i, γ (C (x i)) = b i := by
  algebraize [(MvPolynomial.aeval (R := A) x).toRingHom]
  have : IsScalarTower A (MvPolynomial ι A) R := .of_algHom (MvPolynomial.aeval (R := A) x)
  have hφ (p : MvPolynomial ι A) : constantCoeff (MvPolynomial.aeval (R := A) b p) =
      algebraMap R R (algebraMap (MvPolynomial ι A) R p) := by
    rw [← constantCoeffAlgHom_apply (A := A), ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp [hb, algebraMap_toAlgebra]
  let θ := Algebra.FormallyEtale.extendPowerSeries (T := R) (MvPolynomial.aeval (R := A) b) hφ
  have hθ (r : R) : constantCoeff (θ r) = r := by simp [θ]
  have hbij : Function.Bijective (algHomEquiv θ) := by
    rw [← AlgHom.coe_toLinearMap, bijective_iff_bijective_constantCoeff_apply_C]
    convert Function.bijective_id with r
    rw [AlgHom.toLinearMap_apply, algHomEquiv_apply_C, hθ, id_eq]
  refine ⟨.ofBijective (algHomEquiv θ) hbij,
    fun r ↦ by rw [AlgEquiv.ofBijective_apply, algHomEquiv_apply_C, hθ], fun i ↦ ?_⟩
  rw [AlgEquiv.ofBijective_apply, algHomEquiv_apply_C]
  simpa [RingHom.algebraMap_toAlgebra] using
    Algebra.FormallyEtale.extendPowerSeries_algebraMap (T := R) _ hφ
      (MvPolynomial.X i)

/-- **Moving étale coordinates.** Let `R` be formally étale over `A[T_i]`, and let `b i ∈ R⟦X⟧` be
power series with constant coefficients `T_i`. This is the automorphism of the `A⟦X⟧`-algebra
`R⟦X⟧` that is the identity modulo `X` and sends `T_i` to `b i`. By
`RingHom.FormallyEtale.eq_deformCoordinates` it is the only homomorphism with these properties. -/
noncomputable def deformCoordinates : R⟦X⟧ ≃ₐ[A⟦X⟧] R⟦X⟧ :=
  (exists_deformCoordinates hx b hb).choose

/-- The automorphism `RingHom.FormallyEtale.deformCoordinates` sends the coordinate `T_i` to
`b i`. -/
@[simp]
theorem deformCoordinates_C_coord (i : ι) : hx.deformCoordinates b hb (C (x i)) = b i :=
  (exists_deformCoordinates hx b hb).choose_spec.2 i

/-- The automorphism `RingHom.FormallyEtale.deformCoordinates` is the identity modulo `X`. -/
@[simp]
theorem constantCoeff_deformCoordinates (f : R⟦X⟧) :
    constantCoeff (hx.deformCoordinates b hb f) = constantCoeff f := by
  rw [eq_X_mul_shift_add_const f]
  have hX : hx.deformCoordinates b hb X = X :=
    algHom_X (hx.deformCoordinates b hb : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧)
  have hC : constantCoeff (hx.deformCoordinates b hb (C (constantCoeff f))) = constantCoeff f :=
    (exists_deformCoordinates hx b hb).choose_spec.1 (constantCoeff f)
  simp [hX, hC]

/-- **Uniqueness.** A homomorphism of `A⟦X⟧`-algebras `R⟦X⟧ → R⟦X⟧` which is the identity modulo `X`
and sends the coordinates `T_i` to `b i` is `RingHom.FormallyEtale.deformCoordinates`. -/
theorem eq_deformCoordinates {f : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧} (h₀ : ∀ r, constantCoeff (f (C r)) = r)
    (h : ∀ i, f (C (x i)) = b i) : f = hx.deformCoordinates b hb :=
  hx.formallyUnramified.powerSeries_algHom_ext_aeval (by simp [h₀]) (by simp [h])

/-- If every coordinate moves by a multiple of a constant `t`, then so does every power series. -/
theorem C_dvd_deformCoordinates_sub {t : R} (h : ∀ i, C t ∣ b i - C (x i)) (f : R⟦X⟧) :
    C t ∣ hx.deformCoordinates b hb f - f := by
  -- The automorphism and the identity agree after reducing the coefficients modulo `t`.
  let π := (Ideal.Quotient.mkₐ A (Ideal.span {t})).mapPowerSeries
  have hmk : (Ideal.Quotient.mkₐ A (Ideal.span {t}) : R →+* R ⧸ Ideal.span {t}) =
      Ideal.Quotient.mk _ := RingHom.ext fun _ ↦ by simp
  have hπ : π.comp (hx.deformCoordinates b hb : R⟦X⟧ →ₐ[A⟦X⟧] R⟦X⟧) = π :=
    hx.formallyUnramified.powerSeries_algHom_ext_aeval (by simp [π, constantCoeff_map]) fun i ↦ by
      have := C_dvd_iff_map_mk_eq_zero.1 (h i)
      rw [map_sub, sub_eq_zero] at this
      simpa [π, hmk] using this
  rw [C_dvd_iff_map_mk_eq_zero, map_sub, sub_eq_zero]
  simpa [π, hmk] using AlgHom.congr_fun hπ f

end RingHom.FormallyEtale

end Coordinates
