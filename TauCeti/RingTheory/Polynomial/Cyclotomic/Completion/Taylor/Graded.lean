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
import Mathlib.Data.Nat.Factorial.NatCast
import TauCeti.Algebra.Regular.Basic
import TauCeti.Algebra.Regular.NatCast
import TauCeti.Data.Nat.Cast.IsUnit

/-!
# The graded Taylor map and the rational Taylor isomorphism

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

For `N = 0` both graded pieces are zero, as `H_{R,0}` and `H_{R,1}` are the whole completion and
`P_{R,0}` and `P_{R,1}` are the whole product, so the graded Taylor map is bijective. Let `N ≠ 0`.
When `N!` is not a zero divisor of `R`, neither is `N`, so `E_N` is injective, and neither is any
`D_{m,N/m}`, which divides a power of `N!`. Multiplication by `D_{m,N/m}` is then injective on
`A_m(R)`, a free `R`-module (Mathlib's `IsSMulRegular.of_flat`), so the graded Taylor map is
injective. When `N!` is a unit of `R`, so is `N`, so `E_N` is moreover surjective, and each
`D_{m,N/m}` is a unit, so the graded Taylor map is bijective.

By induction on the precision, when `(N - 1)!` is not a zero divisor, an element of the completion
whose Taylor collection lies in `P_{R,N}` lies in `H_{R,N}`, and the finite Taylor map `ι_{R,N}` is
injective. Over a ring that is torsion-free as a `ℤ`-module this holds at every precision, and as
the factorial ideals meet in zero, the joint Taylor map `ι` is injective.

Likewise, when `(N - 1)!` is a unit, every Taylor collection agrees modulo `P_{R,N}` with the Taylor
collection of an element of the completion, and the finite Taylor map `ι_{R,N}` is bijective. When
every factorial is a unit, for instance over a `ℚ`-algebra, all graded Taylor maps are surjective.
As the factorial filtration is complete
(`TauCeti.CycloCompletion.isCompleteFiltration_factorialIdeal`), successive approximation
(`TauCeti.IsCompleteFiltration.surjOn`) then shows that `ι` is surjective. Hence `ι` is an
isomorphism `R[q]^{>0} ≃ TaylorProduct R`, which maps `H_{R,N}` onto `P_{R,N}`. This is a statement
about the completion over the coefficient ring `R`, not about tensoring an integral completion with
`ℚ`.

The isomorphism is continuous in both directions for the inverse-limit topology on the completion
and the product topology on the coefficients, with discrete `A_m(R)`. Indeed `ι` is continuous
(`TauCeti.CycloCompletion.continuous_iota`), the `H_{R,N}` form a neighborhood basis of zero
(`TauCeti.CycloCompletion.hasBasis_nhds_zero_factorialIdeal`), and the `P_{R,N}` are open
(`TauCeti.PowerSeries.isOpen_weightIdeal`).

## Main definitions

* `TauCeti.CycloCompletion.gradedIota R N`: the graded Taylor map
  `H_{R,N} / H_{R,N+1} →ₗ[R] P_{R,N} / P_{R,N+1}`.
* `TauCeti.CycloCompletion.iotaEquiv R h`: the rational Taylor isomorphism
  `R[q]^{>0} ≃ₐ[R] TaylorProduct R`, when every factorial is a unit of `R`.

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
  torsion-free as a `ℤ`-module. So an element of the completion is determined by its additive Taylor
  expansions at the `z_m` (`TauCeti.CycloCompletion.eq_of_forall_taylorAt_eq`).
* `TauCeti.CycloCompletion.mem_range_iota_iff_forall_exists_sub_mem`: over such a ring, a Taylor
  collection lies in the image of `ι` exactly when it does modulo every `P_{R,N}`.
* `TauCeti.CycloCompletion.gradedIota_surjective`,
  `TauCeti.CycloCompletion.exists_mem_factorialIdeal_sub_iota_mem_weightIdeal`: the graded Taylor
  map is surjective when `N!` is a unit.
* `TauCeti.CycloCompletion.exists_sub_iota_mem_weightIdeal`,
  `TauCeti.CycloCompletion.finiteIota_surjective`, `TauCeti.CycloCompletion.finiteIota_bijective`:
  when `(N - 1)!` is a unit, every Taylor collection is approximated modulo `P_{R,N}` by the Taylor
  collection of an element of the completion, and the finite Taylor map at precision `N` is
  bijective.
* `TauCeti.CycloCompletion.iota_surjective`, `TauCeti.CycloCompletion.iota_bijective`: when every
  factorial is a unit, the joint Taylor map is bijective.
* `TauCeti.CycloCompletion.map_factorialIdeal_iotaEquiv`: the rational Taylor isomorphism maps
  `H_{R,N}` onto `P_{R,N}`.
* `TauCeti.CycloCompletion.continuous_iotaEquiv`,
  `TauCeti.CycloCompletion.continuous_iotaEquiv_symm`: the rational Taylor isomorphism is continuous
  in both directions for the product topology on the coefficients, with discrete `A_m(R)`.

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
  obtain ⟨S, hS, hS0⟩ :=
    exists_polyTaylor_factorialPoly_mul_sub_one_eq_X_pow_mul (R := R) (m : ℕ) (N / m)
  rw [Nat.mul_div_cancel' m.property] at hS
  rw [weightCoeff_apply, iota_fromPoly_eq_polyTaylor, Polynomial.coeff_coe, map_mul, hS,
    mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, mul_coeff_zero, hS0,
    coeff_zero_polyTaylor]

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

/-- **The graded Taylor map is injective** when `N!` is not a zero divisor of `R`. -/
theorem gradedIota_injective {N : ℕ} (hN : IsLeftRegular (N.factorial : R)) :
    Function.Injective (gradedIota R N) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · -- `H_{R,0}` and `H_{R,1}` are the whole ring, so the source is zero.
    have : Subsingleton ((factorialIdeal R 0).Subquotient (factorialIdeal R (0 + 1))) :=
      Submodule.Subquotient.subsingleton_iff.2 <| by
        rw [zero_add, factorialIdeal_one]
        exact le_top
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
    exact Nat.cast_dvd_cast (leadingTaylorFactor_div_dvd_factorial_pow m N)
  have := (cyclotomic.monic (m : ℕ) R).free_adjoinRoot
  exact IsSMulRegular.of_flat (S := AdjoinRoot (cyclotomic (m : ℕ) R)) hD
    (by simpa only [map_natCast, smul_eq_mul] using congrFun h m)

/-- **The graded Taylor map is surjective** when `N!` is a unit of `R`. -/
theorem gradedIota_surjective {N : ℕ} (hN : IsUnit (N.factorial : R)) :
    Function.Surjective (gradedIota R N) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · -- `P_{R,0}` and `P_{R,1}` are the whole product, so the target is zero.
    have : Subsingleton ((weightIdeal R 0).Subquotient (weightIdeal R (0 + 1))) :=
      Submodule.Subquotient.subsingleton_iff.2 <| by
        have h : weightIdeal R 1 = ⊤ := PowerSeries.weightIdeal_one
        rw [zero_add, h]
        exact le_top
    exact Function.surjective_to_subsingleton _
  have : NeZero N := ⟨hN0⟩
  -- `D_{m,N/m}` divides `N! ^ (2 (N / m))`, so it is a unit of `R` and of `A_m(R)`.
  have hD (m : {m : ℕ+ // (m : ℕ) ∣ N}) :
      IsUnit (leadingTaylorFactor m (N / m) : AdjoinRoot (cyclotomic (m : ℕ) R)) := by
    simpa only [map_natCast] using ((hN.natCast_pow _).natCast_of_dvd
      (leadingTaylorFactor_div_dvd_factorial_pow m N)).map
        (algebraMap R (AdjoinRoot (cyclotomic (m : ℕ) R)))
  intro b
  obtain ⟨y, hy⟩ := simultaneousRemainder_surjective
    (hN.natCast_of_dvd (Nat.dvd_factorial (NeZero.pos N) le_rfl))
    fun m ↦ ↑(hD m).unit⁻¹ * gradedEquiv R N b m
  refine ⟨factorialGradedEquiv R N y, (gradedEquiv R N).injective ?_⟩
  rw [gradedEquiv_gradedIota_factorialGradedEquiv, hy]
  exact funext fun m ↦ (hD m).unit.mul_inv_cancel_left _

/-- **Graded surjectivity in elements.** If `N!` is a unit of `R`, every collection of `P_{R,N}`
agrees modulo `P_{R,N+1}` with the Taylor collection of an element of `H_{R,N}`. -/
theorem exists_mem_factorialIdeal_sub_iota_mem_weightIdeal {N : ℕ}
    (hN : IsUnit (N.factorial : R)) {z : TaylorProduct R} (hz : z ∈ weightIdeal R N) :
    ∃ x ∈ factorialIdeal R N, z - iota R x ∈ weightIdeal R (N + 1) := by
  obtain ⟨y, hy⟩ := gradedIota_surjective hN (Submodule.Quotient.mk ⟨z, hz⟩)
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [gradedIota_mk, Submodule.Subquotient.mk_eq_mk_iff] at hy
  exact ⟨x, hx, sub_mem_comm_iff.1 hy⟩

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
        (PowerSeries.weightIdeal_antitone N.le_succ hx)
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

/-- **Approximation at finite precision.** If `(N - 1)!` is a unit of `R`, every Taylor collection
agrees modulo `P_{R,N}` with the Taylor collection of an element of the completion. -/
theorem exists_sub_iota_mem_weightIdeal {N : ℕ} (hN : IsUnit ((N - 1).factorial : R))
    (z : TaylorProduct R) : ∃ x, z - iota R x ∈ weightIdeal R N := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    rw [Nat.add_sub_cancel] at hN
    obtain ⟨x, hx⟩ := ih (hN.natCast_factorial_of_le (Nat.sub_le N 1))
    obtain ⟨y, -, hy⟩ := exists_mem_factorialIdeal_sub_iota_mem_weightIdeal hN hx
    exact ⟨x + y, by rwa [map_add, ← sub_sub]⟩

/-- **The finite Taylor maps are surjective** when `(N - 1)!` is a unit of `R`. -/
theorem finiteIota_surjective {N : ℕ} (hN : IsUnit ((N - 1).factorial : R)) :
    Function.Surjective (finiteIota R N) := by
  intro z
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨x, hx⟩ := exists_sub_iota_mem_weightIdeal hN z
  refine ⟨quotientFactorialIdealAlgEquiv R N (Ideal.Quotient.mk _ x), ?_⟩
  rw [finiteIota_quotientFactorialIdealAlgEquiv_mk, Ideal.Quotient.eq]
  exact sub_mem_comm_iff.1 hx

/-- **The finite Taylor maps are bijective** when `(N - 1)!` is a unit of `R`, for instance over a
`ℚ`-algebra. -/
theorem finiteIota_bijective {N : ℕ} (hN : IsUnit ((N - 1).factorial : R)) :
    Function.Bijective (finiteIota R N) :=
  ⟨finiteIota_injective hN.isRegular.left, finiteIota_surjective hN⟩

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

/-- Over a ring that is torsion-free as a `ℤ`-module, an element of the completion is determined by
its additive Taylor expansions at the universal roots of all orders. -/
theorem eq_of_forall_taylorAt_eq [Module.IsTorsionFree ℤ R] {x y : CycloCompletion R {n | 0 < n}}
    (h : ∀ m : ℕ+, taylorAt m.pos _ (aeval_root_cyclotomic R R m) x =
      taylorAt m.pos _ (aeval_root_cyclotomic R R m) y) : x = y :=
  iota_injective R <| by simp only [iota_eq_multiplicativeCoordinates, h]

/-- **The image is determined at finite precision.** Over a ring that is torsion-free as a
`ℤ`-module, a Taylor collection is the Taylor collection of an element of the completion exactly
when it is one modulo `P_{R,N}` for every `N`. -/
theorem mem_range_iota_iff_forall_exists_sub_mem [Module.IsTorsionFree ℤ R] {z : TaylorProduct R} :
    z ∈ Set.range (iota R) ↔ ∀ N, ∃ x, z - iota R x ∈ weightIdeal R N := by
  have : HasUniqueDiv R := .of_isTorsionFree ℤ R
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩ N
    exact ⟨x, by simp⟩
  choose x hx using h
  -- The difference of `x (N + 1)` and `x N` has its Taylor collection in `P_{R,N}`, so it lies in
  -- `H_{R,N}`, and the sequence has a limit.
  obtain ⟨y, hy⟩ := (isCompleteFiltration_factorialIdeal R).exists_limit x fun N ↦ by
    refine (iota_mem_weightIdeal_iff
      (isRegular_natCast_of_ne_zero (N - 1).factorial_ne_zero).left).1 ?_
    rw [map_sub, ← sub_sub_sub_cancel_left _ _ z]
    exact sub_mem (hx N) (PowerSeries.weightIdeal_antitone N.le_succ (hx (N + 1)))
  refine ⟨y, (sub_eq_zero.1 (PowerSeries.isCompleteFiltration_weightIdeal.eq_zero_of_forall_mem _
    fun N ↦ ?_)).symm⟩
  rw [← sub_sub_sub_cancel_right z (iota R y) (iota R (x N)), ← map_sub]
  exact sub_mem (hx N) (iota_mem_weightIdeal (hy N))

/-- **The joint Taylor map is surjective** when every factorial is a unit of `R`, for instance over
a `ℚ`-algebra (`IsUnit.natCast_factorial_of_algebra`): it is surjective on the graded pieces, and
the factorial filtration is complete. -/
theorem iota_surjective (h : ∀ N : ℕ, IsUnit (N.factorial : R)) : Function.Surjective (iota R) := by
  intro z
  have hz : z ∈ (weightIdeal R 0).restrictScalars R := by simp
  have hW : IsCompleteFiltration (weightIdeal R) := PowerSeries.isCompleteFiltration_weightIdeal
  obtain ⟨x, -, hx⟩ := ((isCompleteFiltration_factorialIdeal R).restrictScalars R).surjOn
    (hW.restrictScalars R).eq_zero_of_forall_mem
    (iota R).toLinearMap (fun _ _ ↦ iota_mem_weightIdeal)
    (fun N _ hw ↦ exists_mem_factorialIdeal_sub_iota_mem_weightIdeal (h N) hw) hz
  exact ⟨x, hx⟩

/-- **The joint Taylor map is bijective** when every factorial is a unit of `R`, for instance over a
`ℚ`-algebra. -/
theorem iota_bijective (h : ∀ N : ℕ, IsUnit (N.factorial : R)) : Function.Bijective (iota R) := by
  -- A nonzero `n` divides `n!`, so it is a unit of `R`, and multiplication by it is injective.
  have : HasUniqueDiv R := ⟨fun n hn a b hab ↦
    ((h n).natCast_of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero hn) le_rfl)).mul_left_cancel
      (by simpa [nsmul_eq_mul] using hab)⟩
  exact ⟨iota_injective R, iota_surjective h⟩

variable (R) in
/-- **The rational Taylor isomorphism.** If every factorial is a unit of `R`, for instance over a
`ℚ`-algebra, the joint Taylor map `ι` is an isomorphism of `R`-algebras
`R[q]^{>0} ≃ TaylorProduct R`. -/
noncomputable def iotaEquiv (h : ∀ N : ℕ, IsUnit (N.factorial : R)) :
    CycloCompletion R {n | 0 < n} ≃ₐ[R] TaylorProduct R :=
  AlgEquiv.ofBijective (iota R) (iota_bijective h)

/-- The rational Taylor isomorphism is the joint Taylor map. -/
@[simp]
theorem iotaEquiv_apply (h : ∀ N : ℕ, IsUnit (N.factorial : R))
    (x : CycloCompletion R {n | 0 < n}) : iotaEquiv R h x = iota R x := by
  simp [iotaEquiv]

/-- The inverse of the rational Taylor isomorphism is a section of the joint Taylor map. -/
@[simp]
theorem iota_iotaEquiv_symm_apply (h : ∀ N : ℕ, IsUnit (N.factorial : R)) (z : TaylorProduct R) :
    iota R ((iotaEquiv R h).symm z) = z := by
  rw [← iotaEquiv_apply h, AlgEquiv.apply_symm_apply]

/-- The inverse of the rational Taylor isomorphism sends the Taylor collection of `x` to `x`. -/
@[simp]
theorem iotaEquiv_symm_iota (h : ∀ N : ℕ, IsUnit (N.factorial : R))
    (x : CycloCompletion R {n | 0 < n}) : (iotaEquiv R h).symm (iota R x) = x := by
  rw [← iotaEquiv_apply h, AlgEquiv.symm_apply_apply]

/-- **The rational Taylor isomorphism respects the filtrations.** It maps the factorial ideal
`H_{R,N}` onto the weighted Taylor ideal `P_{R,N}`. -/
theorem map_factorialIdeal_iotaEquiv (h : ∀ N : ℕ, IsUnit (N.factorial : R)) (N : ℕ) :
    (factorialIdeal R N).map (iotaEquiv R h) = weightIdeal R N := by
  have hcomap : (weightIdeal R N).comap (iotaEquiv R h) = factorialIdeal R N := by
    ext x
    simp [iota_mem_weightIdeal_iff (h (N - 1)).isRegular.left]
  rw [← hcomap]
  exact Ideal.map_comap_of_surjective _ (iotaEquiv R h).surjective _

open scoped PowerSeries.WithPiTopology in
/-- The rational Taylor isomorphism is continuous for the product topology on the coefficients,
whatever the topologies on the `A_m(R)`. -/
@[fun_prop, continuity]
theorem continuous_iotaEquiv [∀ m : ℕ+, TopologicalSpace (AdjoinRoot (cyclotomic (m : ℕ) R))]
    (h : ∀ N : ℕ, IsUnit (N.factorial : R)) : Continuous (iotaEquiv R h) :=
  continuous_iota.congr fun x ↦ (iotaEquiv_apply h x).symm

open scoped PowerSeries.WithPiTopology in
/-- When the `A_m(R)` are discrete, the inverse of the rational Taylor isomorphism is continuous for
the product topology on the coefficients. -/
@[fun_prop, continuity]
theorem continuous_iotaEquiv_symm
    [∀ m : ℕ+, TopologicalSpace (AdjoinRoot (cyclotomic (m : ℕ) R))]
    [∀ m : ℕ+, DiscreteTopology (AdjoinRoot (cyclotomic (m : ℕ) R))]
    (h : ∀ N : ℕ, IsUnit (N.factorial : R)) : Continuous (iotaEquiv R h).symm := by
  refine continuous_of_continuousAt_zero _ ?_
  rw [ContinuousAt, map_zero, (hasBasis_nhds_zero_factorialIdeal R).tendsto_right_iff]
  intro N _
  -- The inverse sends the open ideal `P_{R,N}` into `H_{R,N}`.
  filter_upwards [(PowerSeries.isOpen_weightIdeal N).mem_nhds (zero_mem (weightIdeal R N))]
    with z hz
  refine (iota_mem_weightIdeal_iff (h (N - 1)).isRegular.left).1 ?_
  rwa [iota_iotaEquiv_symm_apply]

end TauCeti.CycloCompletion
