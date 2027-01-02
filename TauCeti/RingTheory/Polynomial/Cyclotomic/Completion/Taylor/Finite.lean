/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Ideal
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Joint
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Factorial.Taylor

/-!
# The finite Taylor maps

Let `ι : R[q]^{>0} → TaylorProduct R` be the joint Taylor map, `ι(h)_m = h(z_m (1 - u))`, and let
`H_{R,N} = TauCeti.CycloCompletion.factorialIdeal R N` and
`P_{R,N} = TauCeti.TaylorProduct.weightIdeal R N` be the factorial and the weighted Taylor
filtrations. On a polynomial `g`, the order-`m` component of `ι(g)` is the polynomial
`g(z_m (1 - u))` of `TauCeti.polyTaylor`. As `H_{R,N}` is the principal ideal of `P_{N-1}`, and
`u ^ ⌊(N - 1) / m⌋` divides `P_{N-1}(z_m (1 - u))`, the map `ι` sends `H_{R,N}` into `P_{R,N}`.
Through `R[q]^{>0} / H_{R,N} ≃ R[q]/(P_{N-1})` it induces the finite Taylor map

`ι_{R,N} : R[q]/(P_{N-1}) → TaylorProduct R / P_{R,N}`.

It sends the class of a polynomial `g` to the class of its polynomial Taylor collection
`(g(z_m (1 - u)))_m`, and the class of an element `x` of the completion to the class of `ι(x)`.
It commutes with the reductions from precision `N` to `M ≤ N` and with coefficient changes.

## Main definitions

* `TauCeti.CycloCompletion.finiteIota R N`: the finite Taylor map
  `R[q]/(P_{N-1}) →ₐ[R] TaylorProduct R ⧸ P_{R,N}`.

## Main results

* `TauCeti.CycloCompletion.iota_fromPoly_eq_polyTaylor`: on a polynomial `g`, the order-`m`
  component of `ι(g)` is the polynomial `g(z_m (1 - u))`, as a power series.
* `TauCeti.CycloCompletion.iota_mem_weightIdeal`,
  `TauCeti.CycloCompletion.factorialIdeal_le_comap_iota`: `ι(H_{R,N}) ⊆ P_{R,N}`.
* `TauCeti.CycloCompletion.coeff_taylorAt_eq_zero_of_mem_factorialIdeal`: the same for the additive
  Taylor expansions.
* `TauCeti.CycloCompletion.finiteIota_mk`, `TauCeti.CycloCompletion.finiteIota_root`: the
  polynomial equation, and the value on `q`.
* `TauCeti.CycloCompletion.finiteIota_quotientFactorialIdealAlgEquiv_mk`: compatibility with `ι` on
  arbitrary elements of the completion.
* `TauCeti.CycloCompletion.factorₐ_finiteIota`: the precision transition square.
* `TauCeti.CycloCompletion.quotientMap_finiteIota`: the coefficient base-change square.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §5.1, before (304) and (306), pp. 60–61.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

open PolyFamilyLimit TaylorProduct

variable {R : Type*} [CommRing R]

/-- On a polynomial `g`, the order-`m` component of `ι(g)` is the polynomial `g(z_m (1 - u))` of
`TauCeti.polyTaylor`, as a power series. -/
theorem iota_fromPoly_eq_polyTaylor (g : R[X]) (m : ℕ+) :
    iota R (fromPoly R _ g) m = (polyTaylor R m g : PowerSeries _) := by
  rw [iota_fromPoly]
  have h : (coeToPowerSeries.ringHom : (AdjoinRoot (cyclotomic (m : ℕ) R))[X] →+* _).comp
      (polyTaylor R (m : ℕ)).toRingHom =
      (aeval (PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X)) :
        R[X] →ₐ[R] _).toRingHom := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        coeToPowerSeries.ringHom_apply, ← Polynomial.algebraMap_eq, AlgHom.commutes]
      simp [Polynomial.algebraMap_apply, PowerSeries.algebraMap_apply]
    · simp
  exact (congr($h g)).symm

/-- **`ι` maps `H_{R,N}` into `P_{R,N}`.** `H_{R,N}` is the principal ideal of `P_{N-1}`, and the
order-`m` component `P_{N-1}(z_m (1 - u))` of `ι(P_{N-1})` is divisible by `u ^ ⌊(N - 1) / m⌋`. -/
theorem iota_mem_weightIdeal {N : ℕ} {x : CycloCompletion R {n | 0 < n}}
    (hx : x ∈ factorialIdeal R N) : iota R x ∈ weightIdeal R N := by
  rw [factorialIdeal_eq_span, Ideal.mem_span_singleton'] at hx
  obtain ⟨h, rfl⟩ := hx
  rw [map_mul]
  refine Ideal.mul_mem_left _ _ (PowerSeries.mem_weightIdeal.2 fun m ↦ ?_)
  rw [iota_fromPoly_eq_polyTaylor]
  simpa using
    _root_.map_dvd coeToPowerSeries.ringHom (X_pow_div_dvd_polyTaylor_factorialPoly (N - 1))

/-- The additive Taylor expansions at the `z_m` of an element of `H_{R,N}` have weight at least
`N`. -/
theorem coeff_taylorAt_eq_zero_of_mem_factorialIdeal {N : ℕ} {x : CycloCompletion R {n | 0 < n}}
    (hx : x ∈ factorialIdeal R N) {m : ℕ+} {k : ℕ} (hk : (m : ℕ) * (k + 1) < N) :
    PowerSeries.coeff k (taylorAt m.pos _ (aeval_root_cyclotomic R R m) x) = 0 := by
  have h := (multiplicativeCoordinates_sub_iota_mem_weightIdeal_iff (f := 0) (x := x)).1
    (by simpa using iota_mem_weightIdeal hx) m k hk
  rw [← h, Pi.zero_apply, map_zero]

/-- `H_{R,N} ⊆ ι⁻¹(P_{R,N})`, the form in which `ι` passes to the quotients. -/
theorem factorialIdeal_le_comap_iota (N : ℕ) :
    factorialIdeal R N ≤ (weightIdeal R N).comap (iota R) :=
  fun _ ↦ iota_mem_weightIdeal

variable (R) in
/-- **The finite Taylor map** `ι_{R,N} : R[q]/(P_{N-1}) → TaylorProduct R / P_{R,N}`, induced by the
joint Taylor map `ι`, as `ι(H_{R,N}) ⊆ P_{R,N}` and `R[q]^{>0} / H_{R,N} ≃ R[q]/(P_{N-1})`. -/
noncomputable def finiteIota (N : ℕ) :
    AdjoinRoot (factorialPoly R (N - 1)) →ₐ[R] TaylorProduct R ⧸ weightIdeal R N :=
  (Ideal.quotientMapₐ _ (iota R) (factorialIdeal_le_comap_iota N)).comp
    (quotientFactorialIdealAlgEquiv R N).symm.toAlgHom

/-- **Compatibility with `ι`.** The finite Taylor map sends the class of `x` modulo `H_{R,N}` to
the class of `ι(x)` modulo `P_{R,N}`. -/
@[simp]
theorem finiteIota_quotientFactorialIdealAlgEquiv_mk (N : ℕ)
    (x : CycloCompletion R {n | 0 < n}) :
    finiteIota R N (quotientFactorialIdealAlgEquiv R N (Ideal.Quotient.mk _ x)) =
      Ideal.Quotient.mk _ (iota R x) := by
  simp [finiteIota]

/-- **The polynomial equation.** The finite Taylor map sends the class of a polynomial `g` to the
class of its polynomial Taylor collection `(g(z_m (1 - u)))_m`. -/
@[simp]
theorem finiteIota_mk (N : ℕ) (g : R[X]) :
    finiteIota R N (AdjoinRoot.mk _ g) =
      Ideal.Quotient.mk (weightIdeal R N) (fun m ↦ (polyTaylor R m g : PowerSeries _)) := by
  rw [← quotientFactorialIdealAlgEquiv_mk_fromPoly, finiteIota_quotientFactorialIdealAlgEquiv_mk]
  exact congrArg _ (funext (iota_fromPoly_eq_polyTaylor g))

/-- The finite Taylor map sends the class of `q` to the class of `(z_m (1 - u))_m`. -/
@[simp]
theorem finiteIota_root (N : ℕ) :
    finiteIota R N (AdjoinRoot.root _) = Ideal.Quotient.mk (weightIdeal R N)
      (fun m ↦ PowerSeries.C (AdjoinRoot.root (cyclotomic (m : ℕ) R)) * (1 - PowerSeries.X)) := by
  rw [← AdjoinRoot.mk_X, finiteIota_mk]
  exact congrArg _ (funext fun m ↦ by simp)

/-- **The precision transition square.** For `M ≤ N`, the reduction modulo `P_{R,M}` of the finite
Taylor map at precision `N` is the finite Taylor map at precision `M` of the reduction modulo
`P_{M-1}`. -/
theorem factorₐ_finiteIota {M N : ℕ} (h : M ≤ N) (y : AdjoinRoot (factorialPoly R (N - 1))) :
    Ideal.Quotient.factorₐ R (PowerSeries.weightIdeal_antitone h) (finiteIota R N y) =
      finiteIota R M (AdjoinRoot.algHomOfDvd R _ _
        (factorialPoly_dvd_factorialPoly (Nat.sub_le_sub_right h 1)) y) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [finiteIota_mk, AdjoinRoot.algHomOfDvd_mk, finiteIota_mk, Ideal.Quotient.factorₐ_apply_mk]

/-- **The coefficient base-change square.** For `φ : R →+* S`, the coefficient change of the finite
Taylor map over `R` is the finite Taylor map over `S` of the coefficient change. -/
theorem quotientMap_finiteIota {S : Type*} [CommRing S] (φ : R →+* S) (N : ℕ)
    (y : AdjoinRoot (factorialPoly R (N - 1))) :
    Ideal.quotientMap (weightIdeal S N) (TaylorProduct.map φ) (weightIdeal_le_comap φ N)
        (finiteIota R N y) =
      finiteIota S N (AdjoinRoot.map φ _ _ (map_factorialPoly φ (N - 1)).symm.dvd y) := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
  rw [finiteIota_mk, Ideal.quotientMap_mk, AdjoinRoot.map_mk, finiteIota_mk]
  refine congrArg _ (funext fun m ↦ ?_)
  rw [TaylorProduct.map_apply, ← Polynomial.polynomial_map_coe, ← polyTaylor_map]

end TauCeti.CycloCompletion
