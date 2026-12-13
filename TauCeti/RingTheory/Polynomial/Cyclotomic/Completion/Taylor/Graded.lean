/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Graded
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Finite
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Remainder
public import TauCeti.RingTheory.Polynomial.Cyclotomic.TaylorProduct.Graded
import TauCeti.Algebra.Regular.Basic
import TauCeti.Algebra.Regular.NatCast

/-!
# The graded Taylor map and injectivity of the joint Taylor map

Let `ι : R[q]^{>0} → TaylorProduct R` be the joint Taylor map, and let `H_{R,N}` and `P_{R,N}` be
the factorial and the weighted Taylor filtrations. As `ι` maps `H_{R,N}` into `P_{R,N}` for every
`N`, it induces the graded Taylor map

`H_{R,N} / H_{R,N+1} → P_{R,N} / P_{R,N+1}`.

For `N ≠ 0` both graded pieces have graded equivalences: `R[q]/(q ^ N - 1) ≃ H_{R,N} / H_{R,N+1}`,
`[g] ↦ [P_{N-1} g]`, and `P_{R,N} / P_{R,N+1} ≃ ∏_{m ∣ N} A_m(R)`, reading off the coefficients of
weight `N`. Under them the graded Taylor map is

`[g] ↦ (D_{m,N/m} g(z_m))_{m ∣ N}`,

the simultaneous remainder map `E_N` followed by multiplication by `D_{m,N/m}` in each order `m`.
Indeed, with `N = m l`, `P_{N-1}(z_m (1 - u)) ≡ D_{m,l} u ^ (l - 1) (mod u ^ l)`, so the coefficient
of `u ^ (l - 1)` in `P_{N-1}(z_m (1 - u)) g(z_m (1 - u))` is `D_{m,l} g(z_m)`. No derivative of `g`
occurs.

When `N!` is not a zero divisor of `R`, neither is `N`, so `E_N` is injective, and neither is any
`D_{m,N/m}`, which divides a power of `N!`. Multiplication by `D_{m,N/m}` is then injective on
`A_m(R)`, a free `R`-module (Mathlib's `IsSMulRegular.of_flat`), so the graded Taylor map is
injective. By induction on the precision, when `(N - 1)!` is not a zero divisor, an element of the
completion whose Taylor collection lies in `P_{R,N}` lies in `H_{R,N}`, and the finite Taylor map
`ι_{R,N}` is injective. Over a ring that is torsion-free as a `ℤ`-module this holds at every
precision, and as the factorial ideals meet in zero, the joint Taylor map `ι` is injective.

## Main definitions

* `TauCeti.CycloCompletion.gradedIota R N`: the graded Taylor map
  `H_{R,N} / H_{R,N+1} →ₗ[R] P_{R,N} / P_{R,N+1}`.

## Main results

* `TauCeti.CycloCompletion.weightCoeff_iota_fromPoly_factorialPoly_mul`: the coefficients of
  weight `N` of `ι(P_{N-1} g)` are the `D_{m,N/m} g(z_m)`.
* `TauCeti.CycloCompletion.gradedEquiv_gradedIota_factorialGradedMap`,
  `TauCeti.CycloCompletion.gradedEquiv_gradedIota_factorialGradedEquiv`: the graded comparison
  `[g] ↦ (D_{m,N/m} g(z_m))_{m ∣ N}`, that is, `D_{m,N/m}` times `E_N`.
* `TauCeti.CycloCompletion.gradedIota_injective`: the graded Taylor map is injective when `N!` is
  not a zero divisor.
* `TauCeti.CycloCompletion.iota_mem_weightIdeal_iff`,
  `TauCeti.CycloCompletion.finiteIota_injective`: when `(N - 1)!` is not a zero divisor, `x` lies
  in `H_{R,N}` exactly when `ι(x)` lies in `P_{R,N}`, and the finite Taylor map at precision `N` is
  injective.
* `TauCeti.CycloCompletion.iota_injective`: the joint Taylor map is injective over a ring that is
  torsion-free as a `ℤ`-module.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, (306)–(311) and the discussion after them, pp. 60–61.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

open PolyFamilyLimit TaylorProduct

variable {R : Type*} [CommRing R]

/-- **The leading Taylor coefficients.** For `m ∣ N`, the coefficient of weight `N` in order `m`
of `ι(P_{N-1} g)` is `D_{m,N/m} g(z_m)`. At `N = 0` both sides are `g(z_m)`. -/
theorem weightCoeff_iota_fromPoly_factorialPoly_mul {N : ℕ} (g : R[X])
    (m : {m : ℕ+ // (m : ℕ) ∣ N}) :
    weightCoeff N (iota R (fromPoly R _ (factorialPoly R (N - 1) * g))) m =
      (leadingTaylorFactor m (N / m) : AdjoinRoot (cyclotomic (m : ℕ) R)) *
        AdjoinRoot.mk _ g := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [weightCoeff_apply, iota_fromPoly_eq_polyTaylor, Polynomial.coeff_coe]
    simp [factorialPoly_zero, coeff_zero_polyTaylor, leadingTaylorFactor_zero]
  obtain ⟨S, hS⟩ :=
    X_pow_dvd_polyTaylor_factorialPoly_sub_leadingTaylorFactor_mul (R := R) (m : ℕ) (N / m)
  have hl : N / (m : ℕ) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) m.property) m.val.pos).ne'
  rw [Nat.mul_div_cancel' m.property, sub_eq_iff_eq_add] at hS
  rw [weightCoeff_apply, iota_fromPoly_eq_polyTaylor, Polynomial.coeff_coe, map_mul, hS,
    add_mul, mul_assoc, mul_assoc, coeff_add, coeff_X_pow_mul', ← C_eq_natCast, coeff_C_mul,
    coeff_X_pow_mul']
  generalize N / (m : ℕ) = l at hl ⊢
  simp [show ¬l ≤ l - 1 by omega]

variable (R) in
/-- **The graded Taylor map** `H_{R,N} / H_{R,N+1} → P_{R,N} / P_{R,N+1}`, induced by `ι`, which
maps `H_{R,N}` into `P_{R,N}` and `H_{R,N+1}` into `P_{R,N+1}`. It is first built as a map
semilinear over `ι`, then read as an `R`-linear map, as `ι` is an `R`-algebra map. -/
noncomputable def gradedIota (N : ℕ) :
    (factorialIdeal R N).Subquotient (factorialIdeal R (N + 1)) →ₗ[R]
      (weightIdeal R N).Subquotient (weightIdeal R (N + 1)) where
  toFun := (Submodule.mapQ _ _
    ({ toFun x := ⟨iota R x.val, iota_mem_weightIdeal x.property⟩
       map_add' x y := Subtype.ext (map_add (iota R) x.val y.val)
       map_smul' c x := Subtype.ext (map_mul (iota R) c x.val) } :
        factorialIdeal R N →ₛₗ[(iota R).toRingHom] weightIdeal R N)
    fun _ hx ↦ iota_mem_weightIdeal hx :
      (factorialIdeal R N).Subquotient (factorialIdeal R (N + 1)) →ₛₗ[(iota R).toRingHom]
        (weightIdeal R N).Subquotient (weightIdeal R (N + 1)))
  map_add' := map_add _
  map_smul' r x := by
    have h : (iota R).toRingHom (algebraMap R (CycloCompletion R {n | 0 < n}) r) =
        algebraMap R (TaylorProduct R) r :=
      (iota R).commutes r
    rw [RingHom.id_apply, ← algebraMap_smul (CycloCompletion R {n | 0 < n}) r x,
      LinearMap.map_smulₛₗ, h, algebraMap_smul]

/-- The graded Taylor map sends the class of `x ∈ H_{R,N}` to the class of `ι(x)`. -/
@[simp]
theorem gradedIota_mk (N : ℕ) (x : factorialIdeal R N) :
    gradedIota R N (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨iota R x, iota_mem_weightIdeal x.property⟩ :=
  -- This holds by definition, through `Submodule.mapQ_apply`, which is proved by `rfl`. It cannot
  -- be rewritten with here: the classes are typed at `Submodule.Subquotient`, whose quotient
  -- instances are elaborated over a general ring, and `simp` does not match them with those of
  -- `Submodule.mapQ_apply`.
  (rfl)

/-- **The graded comparison.** Under the graded equivalences, the graded Taylor map sends the
class of `P_{N-1} g` to `(D_{m,N/m} g(z_m))_{m ∣ N}`. -/
theorem gradedEquiv_gradedIota_factorialGradedMap {N : ℕ} [NeZero N] (g : R[X]) :
    gradedEquiv R N (gradedIota R N (factorialGradedMap R N g)) =
      fun m : {m : ℕ+ // (m : ℕ) ∣ N} ↦ (leadingTaylorFactor m (N / m) :
        AdjoinRoot (cyclotomic (m : ℕ) R)) * AdjoinRoot.mk _ g := by
  rw [factorialGradedMap_apply, gradedIota_mk, gradedEquiv_mk]
  exact funext (weightCoeff_iota_fromPoly_factorialPoly_mul g)

/-- **The graded comparison through `E_N`.** Composed with the graded equivalences, the graded
Taylor map is the simultaneous remainder map `E_N` followed by multiplication by `D_{m,N/m}` in
each order `m ∣ N`. -/
theorem gradedEquiv_gradedIota_factorialGradedEquiv {N : ℕ} [NeZero N]
    (y : AdjoinRoot (X ^ N - 1 : R[X])) :
    gradedEquiv R N (gradedIota R N (factorialGradedEquiv R N y)) =
      fun m : {m : ℕ+ // (m : ℕ) ∣ N} ↦ (leadingTaylorFactor m (N / m) :
        AdjoinRoot (cyclotomic (m : ℕ) R)) * simultaneousRemainder R N y m := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [factorialGradedEquiv_mk, gradedEquiv_gradedIota_factorialGradedMap]
  simp

/-- **The graded Taylor map is injective** when `N!` is not a zero divisor of `R`: then `E_N` is
injective, and multiplication by each `D_{m,N/m}`, a divisor of a power of `N!`, is injective on
`A_m(R)`. -/
theorem gradedIota_injective {N : ℕ} (hN : IsLeftRegular (N.factorial : R)) :
    Function.Injective (gradedIota R N) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · -- `H_{R,0}` and `H_{R,1}` are the whole ring, so the source is zero.
    have : Subsingleton ((factorialIdeal R 0).Subquotient (factorialIdeal R (0 + 1))) :=
      Submodule.Quotient.subsingleton_iff.2 <| by
        rw [zero_add, factorialIdeal_one, Submodule.comap_top]
    exact Function.injective_of_subsingleton _
  have : NeZero N := ⟨hN0⟩
  intro a b hab
  obtain ⟨y, rfl⟩ := (factorialGradedEquiv R N).surjective a
  obtain ⟨z, rfl⟩ := (factorialGradedEquiv R N).surjective b
  have h := congrArg (gradedEquiv R N) hab
  rw [gradedEquiv_gradedIota_factorialGradedEquiv, gradedEquiv_gradedIota_factorialGradedEquiv]
    at h
  refine congrArg _ (simultaneousRemainder_injective
    (hN.of_dvd (Nat.cast_dvd_cast (Nat.dvd_factorial (NeZero.pos N) le_rfl)))
    (funext fun m ↦ ?_))
  -- `D_{m,N/m}` divides `N! ^ (2 (N / m))`, so it is not a zero divisor of `R`, nor of the free
  -- `R`-module `A_m(R)`.
  have hD : IsLeftRegular (leadingTaylorFactor m (N / m) : R) := by
    refine (hN.pow (2 * (N / m))).of_dvd ?_
    rw [← Nat.cast_pow]
    refine Nat.cast_dvd_cast ?_
    simpa [Nat.mul_div_cancel' m.property] using
      leadingTaylorFactor_dvd_factorial_pow m.val.pos (N / m)
  have := (cyclotomic.monic (m : ℕ) R).free_adjoinRoot
  exact IsSMulRegular.of_flat (S := AdjoinRoot (cyclotomic (m : ℕ) R)) hD
    (by simpa only [map_natCast, smul_eq_mul] using congrFun h m)

/-- **The filtrations correspond at finite precision.** If `(N - 1)!` is not a zero divisor of `R`,
an element of the completion lies in `H_{R,N}` exactly when its Taylor collection lies in
`P_{R,N}`. -/
theorem iota_mem_weightIdeal_iff {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R))
    {x : CycloCompletion R {n | 0 < n}} :
    iota R x ∈ weightIdeal R N ↔ x ∈ factorialIdeal R N := by
  refine ⟨fun hx ↦ ?_, iota_mem_weightIdeal⟩
  induction N with
  | zero => simp [factorialIdeal_zero]
  | succ N ih =>
    rw [Nat.add_sub_cancel] at hN
    -- By induction `x ∈ H_{R,N}`; its class in `H_{R,N} / H_{R,N+1}` goes to the class of `ι(x)`,
    -- which vanishes, so by injectivity of the graded Taylor map `x ∈ H_{R,N+1}`.
    have hxN : x ∈ factorialIdeal R N :=
      ih (hN.of_dvd (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (Nat.sub_le N 1))))
        (weightIdeal_antitone N.le_succ hx)
    have h0 : gradedIota R N (Submodule.Quotient.mk ⟨x, hxN⟩) = 0 := by
      rw [gradedIota_mk, Submodule.Subquotient.mk_eq_zero_iff]
      exact hx
    exact (Submodule.Subquotient.mk_eq_zero_iff _).1
      (gradedIota_injective hN (h0.trans (map_zero _).symm))

/-- **The finite Taylor maps are injective** when `(N - 1)!` is not a zero divisor of `R`, for
instance over a ring that is torsion-free as a `ℤ`-module. -/
theorem finiteIota_injective {N : ℕ} (hN : IsLeftRegular ((N - 1).factorial : R)) :
    Function.Injective (finiteIota R N) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨z, rfl⟩ := (quotientFactorialIdealAlgEquiv R N).surjective y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [finiteIota_quotientFactorialIdealAlgEquiv_mk, Ideal.Quotient.eq_zero_iff_mem] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem.2 ((iota_mem_weightIdeal_iff hN).1 hy), map_zero]

variable (R) in
/-- **Joint Taylor injectivity.** Over a ring that is torsion-free as a `ℤ`-module, the joint
Taylor map `ι` is injective: every `n!` is then not a zero divisor
(`TauCeti.isRegular_natCast_of_ne_zero`), so an element `x` with `ι(x) = 0` lies in every factorial
ideal `H_{R,N}`, and these meet in zero. -/
theorem iota_injective [Module.IsTorsionFree ℤ R] : Function.Injective (iota R) := by
  have : HasUniqueDiv R := .of_isTorsionFree ℤ R
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [← Ideal.mem_bot, ← iInf_factorialIdeal]
  exact Ideal.mem_iInf.2 fun N ↦ (iota_mem_weightIdeal_iff
    (isRegular_natCast_of_ne_zero (N - 1).factorial_ne_zero).left).1 (hx ▸ Ideal.zero_mem _)

end TauCeti.CycloCompletion
