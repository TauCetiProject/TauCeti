/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Symmetric.Stable.WeightedHallInner
import TauCeti.Algebra.Ring.Parity

/-!
# Macdonald's endomorphism `ω_(q,t)`

Over a field `F` of characteristic zero, with `q, t ∈ F`, Macdonald's endomorphism `ω_(q,t)` of the
ring `Λ_F` of symmetric functions is the algebra endomorphism with

`ω_(q,t)(pᵣ) = (-1)^(r + 1) (1 - qʳ)/(1 - tʳ) pᵣ` for `r ≥ 1`.

It is `ω` composed with the scaling `TauCeti.SymmetricFunction.psumScale` of the power sums by the
weight `(1 - qʳ)/(1 - tʳ)`, that is `ω_(q,t)(f) = ω(f[X(1 - q)/(1 - t)])` in plethystic notation.
When `tʳ = 1` the convention `x / 0 = 0` makes the weight zero, as for
`TauCeti.SymmetricFunction.macdonaldHallInner`.

For generic `q` and `t` it is an automorphism with inverse `ω_(t,q)`, and `ω_(q,q)` is the
involution `ω`. It intertwines the `(q, t)`- and `(t, q)`-scalar products:
`⟨ω_(q,t) f, ω_(q,t) g⟩_(t,q) = ⟨f, g⟩_(q,t)` for all `q` and `t`, and, when neither `q` nor `t` is
a root of unity, `⟨ω_(q,t) f, g⟩_(t,q) = ⟨ω f, g⟩`, the Hall inner product. Macdonald uses these
identities to prove the duality `ω_(q,t) P_λ(q, t) = Q_λ'(t, q)` between the Macdonald functions.

Both identities come from the general behaviour of the weighted Hall inner products under scaling
of the power sums, `⟨psumScale c' f, g⟩_c = ⟨f, g⟩_(c c')`
(`TauCeti.SymmetricFunction.weightedHallInner_psumScale_left`).

## Main definitions

* `TauCeti.SymmetricFunction.macdonaldOmega F q t`: the endomorphism `ω_(q,t)` of `Λ_F`.

## Main results

* `TauCeti.SymmetricFunction.macdonaldOmega_of_stablePsum`,
  `TauCeti.SymmetricFunction.macdonaldOmega_of_stablePsumPart`: the values on the power sums and
  on the power-sum products, `ω_(q,t)(p_μ) = ε_μ ∏ᵢ (1 - q^μᵢ)/(1 - t^μᵢ) p_μ`.
* `TauCeti.SymmetricFunction.macdonaldOmega_self`: `ω_(q,q) = ω` when `q` is not a root of unity.
* `TauCeti.SymmetricFunction.macdonaldOmega_comp_macdonaldOmega`,
  `TauCeti.SymmetricFunction.macdonaldOmega_macdonaldOmega`: `ω_(t,q) ∘ ω_(q,t)` is the
  identity when neither `q` nor `t` is a root of unity.
* `TauCeti.SymmetricFunction.macdonaldHallInner_macdonaldOmega_macdonaldOmega`:
  `⟨ω_(q,t) f, ω_(q,t) g⟩_(t,q) = ⟨f, g⟩_(q,t)`.
* `TauCeti.SymmetricFunction.macdonaldHallInner_macdonaldOmega_left`:
  `⟨ω_(q,t) f, g⟩_(t,q) = ⟨ω f, g⟩` when neither `q` nor `t` is a root of unity.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter VI,
  Section 2: the endomorphism `ω_(q,t)`, its inverse `ω_(t,q)` and its behaviour for the
  scalar products; Section 5: the duality `ω_(q,t) P_λ(q, t) = Q_λ'(t, q)` derived from it.
-/

public section

namespace TauCeti.SymmetricFunction

open DirectSum

/-! ### The endomorphism `ω_(q,t)` -/

section Macdonald

variable (F : Type*) [Field F] [CharZero F]

/-- **Macdonald's endomorphism `ω_(q,t)`** of `Λ_F`, with
`ω_(q,t)(pᵣ) = (-1)^(r + 1) (1 - qʳ)/(1 - tʳ) pᵣ` for `r ≥ 1`
(`TauCeti.SymmetricFunction.macdonaldOmega_of_stablePsum`): the involution `ω` after the scaling of
the power sums by `(1 - qʳ)/(1 - tʳ)`, which is the plethystic substitution `X ↦ X(1 - q)/(1 - t)`.
When neither `q` nor `t` is a root of unity it is an automorphism with inverse `ω_(t,q)`
(`TauCeti.SymmetricFunction.macdonaldOmega_comp_macdonaldOmega`). -/
noncomputable def macdonaldOmega (q t : F) : SymmetricFunction F →ₐ[F] SymmetricFunction F :=
  (omega F).toAlgHom.comp (psumScale fun r => (1 - q ^ r) / (1 - t ^ r))

/-- `ω_(q,t)` is `ω` after the scaling of the power sums by `(1 - qʳ)/(1 - tʳ)`. -/
theorem macdonaldOmega_def (q t : F) :
    macdonaldOmega F q t = (omega F).toAlgHom.comp (psumScale fun r => (1 - q ^ r) / (1 - t ^ r)) :=
  (rfl)

variable {F}

/-- `ω_(q,t)` is the scaling of the power sums by `(-1)^(r + 1) (1 - qʳ)/(1 - tʳ)`. -/
theorem macdonaldOmega_eq_psumScale (q t : F) :
    macdonaldOmega F q t = psumScale fun r => (-1) ^ (r + 1) * ((1 - q ^ r) / (1 - t ^ r)) := by
  rw [macdonaldOmega_def, ← psumScale_neg_one_pow, psumScale_comp_psumScale]
  rfl

/-- Macdonald’s endomorphism preserves homogeneous degree. -/
@[simp]
theorem of_macdonaldOmega_of {n : ℕ} (q t : F) (x : stableSymmetricSubmodule F n) :
    of _ n (macdonaldOmega F q t (of _ n x) n) =
      macdonaldOmega F q t (of _ n x) := by
  rw [macdonaldOmega_eq_psumScale, ← psumScale_of_apply, DirectSum.of_eq_same]

/-- The coefficient of `m_μ` in `ω_(q,t) x` is the Macdonald scalar product
`⟨e_μ, x⟩_(q,t)` for all parameters `q` and `t`. -/
theorem stableMsymmBasis_repr_macdonaldOmega_of {n : ℕ} (q t : F)
    (x : stableSymmetricSubmodule F n) (μ : n.Partition) :
    (stableMsymmBasis F n).repr (macdonaldOmega F q t (of _ n x) n) μ =
      macdonaldHallInner F q t (of _ n (stableEsymmPart F μ)) (of _ n x) := by
  rw [← stableHallInner_stableHsymmPart_left, ← hallInner_of_of, of_macdonaldOmega_of]
  rw [macdonaldOmega_def, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← hallInner_omega_left,
    omega_of_stableHsymmPart, hallInner_psumScale_right, macdonaldHallInner_def]

/-- **The value on `pᵣ`**: `ω_(q,t)(pᵣ) = (-1)^(r + 1) (1 - qʳ)/(1 - tʳ) pᵣ` for `r ≠ 0`. -/
@[simp]
theorem macdonaldOmega_of_stablePsum (q t : F) {r : ℕ} (hr : r ≠ 0) :
    macdonaldOmega F q t (of _ r (stablePsum F hr)) =
      ((-1) ^ (r + 1) * ((1 - q ^ r) / (1 - t ^ r))) • of _ r (stablePsum F hr) := by
  rw [macdonaldOmega_eq_psumScale, psumScale_of_stablePsum]

/-- **The value on `p_μ`**: `ω_(q,t)(p_μ) = ε_μ ∏ᵢ (1 - q^μᵢ)/(1 - t^μᵢ) p_μ` for a partition `μ` of
`n`, where `ε_μ = (-1)^(n - ℓ(μ))` is the sign of a permutation of cycle type `μ`. -/
@[simp]
theorem macdonaldOmega_of_stablePsumPart (q t : F) {n : ℕ} (μ : n.Partition) :
    macdonaldOmega F q t (of _ n (stablePsumPart F μ)) =
      ((-1) ^ (n - μ.parts.card) * (μ.parts.map fun r => (1 - q ^ r) / (1 - t ^ r)).prod) •
        of _ n (stablePsumPart F μ) := by
  rw [macdonaldOmega_def, AlgHom.comp_apply, psumScale_of_stablePsumPart, map_smul,
    AlgEquiv.coe_toAlgHom, omega_of_stablePsumPart]
  simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one]
  ring

/-- **`ω_(q,q)` is the involution `ω`** when `q` is not a root of unity, since then every weight
`(1 - qʳ)/(1 - qʳ)`, `r ≥ 1`, is `1`. -/
theorem macdonaldOmega_self {q : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1) :
    macdonaldOmega F q q = (omega F).toAlgHom := by
  rw [macdonaldOmega_def, psumScale_congr fun r hr => div_self (sub_ne_zero.mpr (hq r hr).symm),
    psumScale_one, AlgHom.comp_id]

/-- **`ω_(t,q)` inverts `ω_(q,t)`** when neither `q` nor `t` is a root of unity. -/
theorem macdonaldOmega_comp_macdonaldOmega {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) :
    (macdonaldOmega F t q).comp (macdonaldOmega F q t) = AlgHom.id F _ := by
  rw [macdonaldOmega_eq_psumScale, macdonaldOmega_eq_psumScale, psumScale_comp_psumScale,
    ← psumScale_one]
  refine psumScale_congr fun r hr => ?_
  have hq' : 1 - q ^ r ≠ 0 := sub_ne_zero.mpr (hq r hr).symm
  have ht' : 1 - t ^ r ≠ 0 := sub_ne_zero.mpr (ht r hr).symm
  rw [Pi.mul_apply, mul_mul_mul_comm, neg_one_pow_mul_neg_one_pow, one_mul]
  field_simp

/-- **`ω_(t,q)` inverts `ω_(q,t)`**, applied to an element: `ω_(t,q)(ω_(q,t) x) = x` when
neither `q` nor `t` is a root of unity. -/
theorem macdonaldOmega_macdonaldOmega {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) (x : SymmetricFunction F) :
    macdonaldOmega F t q (macdonaldOmega F q t x) = x :=
  DFunLike.congr_fun (macdonaldOmega_comp_macdonaldOmega hq ht) x

/-- **`ω_(q,t)` carries the `(q, t)`-scalar product to the `(t, q)`-scalar product**:
`⟨ω_(q,t) x, ω_(q,t) y⟩_(t,q) = ⟨x, y⟩_(q,t)`, for all `q` and `t`. -/
@[simp]
theorem macdonaldHallInner_macdonaldOmega_macdonaldOmega (q t : F) (x y : SymmetricFunction F) :
    macdonaldHallInner F t q (macdonaldOmega F q t x) (macdonaldOmega F q t y) =
      macdonaldHallInner F q t x y := by
  rw [macdonaldHallInner_def, macdonaldHallInner_def, macdonaldOmega_eq_psumScale,
    weightedHallInner_psumScale_left, weightedHallInner_psumScale_right]
  refine LinearMap.congr_fun₂ (weightedHallInner_congr fun r _ => ?_) x y
  -- the signs cancel, and `c⁻¹ c c = c` for `c = (1 - qʳ)/(1 - tʳ)`, also when `c = 0`
  simp only [Pi.mul_apply]
  rw [mul_assoc, mul_mul_mul_comm, neg_one_pow_mul_neg_one_pow, one_mul, ← mul_assoc, ← inv_div]
  exact inv_mul_mul_self _

/-- **`ω_(q,t)` is adjoint to `ω` between the `(t, q)`-scalar product and the Hall inner product**:
`⟨ω_(q,t) x, y⟩_(t,q) = ⟨ω x, y⟩` when neither `q` nor `t` is a root of unity. -/
theorem macdonaldHallInner_macdonaldOmega_left {q t : F} (hq : ∀ r, 0 < r → q ^ r ≠ 1)
    (ht : ∀ r, 0 < r → t ^ r ≠ 1) (x y : SymmetricFunction F) :
    macdonaldHallInner F t q (macdonaldOmega F q t x) y = hallInner F (omega F x) y := by
  rw [macdonaldHallInner_def, ← hallInner_psumScale_left]
  -- `ω` of the first argument is `ω_(t,q) (ω_(q,t) x) = x = ω (ω x)`
  refine congrArg (fun z => hallInner F z y) ((omega F).injective ?_)
  rw [omega_omega, ← AlgEquiv.coe_toAlgHom, ← AlgHom.comp_apply, ← macdonaldOmega_def,
    macdonaldOmega_macdonaldOmega hq ht]

end Macdonald

end TauCeti.SymmetricFunction
