/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Factorial.Series
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Algebra.Group.Units.Basic

/-!
# The unit `q` and the Laurent map of a cyclotomic completion

Every index of the cyclotomic completion `R[q]^S = CycloCompletion R S` is a product of
cyclotomic polynomials, and every cyclotomic polynomial has a unit constant coefficient
(`TauCeti.isUnit_coeff_zero_of_mem_cycloIndex`). So `q` is a unit modulo every index, hence a
unit of the completion. This holds over every commutative ring and for every set of orders `S`,
including the zero completion, with no hypothesis relating the orders.

The unit `q` gives the Laurent-polynomial map `R[q, q⁻¹] → R[q]^S`, the evaluation of Laurent
polynomials at `q`. It extends the polynomial map, is the only `R`-algebra map that does, commutes
with coefficient change and order restriction, and is injective exactly when the polynomial map
is: when `S` contains a positive order or `R` is the zero ring.

Modulo an index `f` of `R[q]^S`, the Laurent map induces the comparison isomorphism
`R[q, q⁻¹]/(f) ≃ R[q]/(f)`. This gives the *Laurent image criterion* of Habiro's proof of
Proposition 7.3: if `f x` is a Laurent polynomial `g` for some `x ∈ R[q]^S`, then `g` vanishes
modulo `f`, so `f` divides `g` among the Laurent polynomials, and as `f` is a non-zero-divisor
of `R[q]^S`, `x` is the Laurent polynomial `g / f`.

In the full completion `R[q]^{ℕ_{>0}}` the inverse of `q` has the explicit factorial expansion
`q⁻¹ = ∑_{n ≥ 0} q ^ n P_n`, `P_n = (1 - q) ⋯ (1 - q ^ n)`. More generally, dividing `∑ b_n P_n` by
`q` replaces `b_n` by `(b_0 + ⋯ + b_n) q ^ n`. This follows from the polynomial summation by parts
`TauCeti.X_mul_sum_sum_mul_X_pow_mul_factorialPoly`, since `P_N` vanishes modulo `P_N`. As
`deg q ^ n ≤ n`, the normalized factorial digits of `q⁻¹` are the powers `q ^ n`.

The inverse of `q` does not make the cyclotomic factors units: over a nonzero ring the image of
`Φ_n`, `n ∈ S` positive, is never a unit (`TauCeti.CycloCompletion.not_isUnit_fromPoly_cyclotomic`).

## Main definitions

* `TauCeti.CycloCompletion.unitX R S`: the variable `q` as a unit of `R[q]^S`.
* `TauCeti.CycloCompletion.fromLaurent R S`: the Laurent-polynomial map `R[q, q⁻¹] → R[q]^S`.

## Main results

* `TauCeti.CycloCompletion.isUnit_fromPoly_X`: `q` is a unit of the completion.
* `TauCeti.CycloCompletion.fromPoly_X_mul_val_inv_unitX`,
  `TauCeti.CycloCompletion.val_inv_unitX_mul_fromPoly_X`: the inverse identities.
* `TauCeti.CycloCompletion.root_mul_proj_val_inv_unitX`: modulo every index, `q⁻¹` is the
  inverse of the class of `q`.
* `TauCeti.CycloCompletion.map_unitX`, `TauCeti.CycloCompletion.restrict_unitX`: coefficient change
  and order restriction preserve the unit `q`, hence its inverse and its integer powers
  (`TauCeti.CycloCompletion.map_val_unitX_zpow`, `TauCeti.CycloCompletion.restrict_val_unitX_zpow`).
* `TauCeti.CycloCompletion.fromLaurent_toLaurent`, `TauCeti.CycloCompletion.eq_fromLaurent`: the
  Laurent map extends the polynomial map, and is the only `R`-algebra map that does.
* `TauCeti.CycloCompletion.ker_proj_comp_fromLaurent`, `TauCeti.CycloCompletion.proj_fromLaurent`:
  followed by the projection `R[q]^S → R[q]/(f)` to an index `f`, the Laurent map has kernel `(f)`
  and induces the comparison isomorphism `R[T;T⁻¹] ⧸ (f) ≃ R[q]/(f)` of
  `TauCeti.quotientSpanToLaurentAlgEquiv`.
* `TauCeti.CycloCompletion.exists_eq_fromLaurent_of_fromPoly_mul_eq`: the Laurent image criterion,
  if `f x` is a Laurent polynomial `g` for an index `f`, then `f` divides `g` among the Laurent
  polynomials and `x` is the Laurent polynomial `g / f`.
* `TauCeti.CycloCompletion.fromLaurent_injective_iff`: the Laurent map is injective exactly when
  `S` contains a positive order or `R` is the zero ring.
* `TauCeti.CycloCompletion.denseRange_fromLaurent`,
  `TauCeti.CycloCompletion.hasBasis_comap_fromLaurent_nhds_zero`: the Laurent map has dense image,
  and the topology it induces on `R[q, q⁻¹]` is defined by the ideals `(f)`, for the indices `f`.
* `TauCeti.CycloCompletion.existsUnique_continuous_comp_fromLaurent_eq`: the universal property of
  `R[q]^S` for continuous extensions of ring homomorphisms out of `R[q, q⁻¹]`.
* `TauCeti.CycloCompletion.val_inv_unitX_eq_factorialSeries`: in the full completion,
  `q⁻¹ = ∑_{n ≥ 0} q ^ n P_n`. More generally
  `TauCeti.CycloCompletion.val_inv_unitX_mul_factorialSeries` divides any factorial series by `q`.
* `TauCeti.CycloCompletion.factorialDigit_val_inv_unitX`: the `n`th normalized factorial digit of
  `q⁻¹` is `q ^ n`.
* `TauCeti.CycloCompletion.factorialDigit_kontsevich_mul_val_inv_unitX`: the `n`th normalized
  factorial digit of `F q⁻¹`, for Kontsevich's element `F = ∑ P_n`, is `(n + 1) q ^ n`.
* `TauCeti.CycloCompletion.taylorAt_one_val_inv_unitX`: when `1 ∈ S`, the Taylor expansion of
  `q⁻¹` at one is the alternating geometric series `∑ (-1) ^ n X ^ n`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §7.1, Proposition 7.1 and its proof, and §7.2, the proof of Proposition 7.3,
  pp. 1142–1143, for the Laurent image criterion.
-/

public section

open Finset LaurentPolynomial Polynomial
open scoped Topology

namespace TauCeti

namespace CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {R' : Type*} [CommRing R'] {S U : Set ℕ}

/-! ### The unit `q` -/

/-- The image of `q` is a unit of the cyclotomic completion, for every set of orders: modulo every
index `f` the class of `q` is a unit, since `f` has a unit constant coefficient. -/
theorem isUnit_fromPoly_X : IsUnit (fromPoly R S X) :=
  isUnit_iff_forall_isUnit_proj.mpr fun f ↦ by
    rw [proj_fromPoly, AdjoinRoot.mk_X]
    exact AdjoinRoot.isUnit_root_of_isUnit_coeff_zero
      (isUnit_coeff_zero_of_mem_cycloIndex f.property)

variable (R S) in
/-- The variable `q` as a unit of the cyclotomic completion `R[q]^S`; its inverse
`↑(unitX R S)⁻¹` is the inverse of `q`. -/
noncomputable def unitX : (CycloCompletion R S)ˣ :=
  isUnit_fromPoly_X.unit

/-- The unit `unitX R S` is the image of `q`. -/
@[simp]
theorem val_unitX : (unitX R S : CycloCompletion R S) = fromPoly R S X :=
  isUnit_fromPoly_X.unit_spec

/-- The right inverse identity `q q⁻¹ = 1`. -/
@[simp]
theorem fromPoly_X_mul_val_inv_unitX : fromPoly R S X * ↑(unitX R S)⁻¹ = 1 := by
  rw [← val_unitX, Units.mul_inv]

/-- The left inverse identity `q⁻¹ q = 1`. -/
@[simp]
theorem val_inv_unitX_mul_fromPoly_X : ↑(unitX R S)⁻¹ * fromPoly R S X = 1 := by
  rw [← val_unitX, Units.inv_mul]

/-- Modulo each index, the inverse of `q` is the inverse of the class of `q`. -/
theorem root_mul_proj_val_inv_unitX (f : cycloIndex R S) :
    AdjoinRoot.root (f : R[X]) * proj f ↑(unitX R S)⁻¹ = 1 := by
  have h := congrArg (proj f) (fromPoly_X_mul_val_inv_unitX (R := R) (S := S))
  rwa [map_mul, proj_fromPoly, AdjoinRoot.mk_X, map_one] at h

/-- Coefficient change sends the unit `q` to the unit `q`. -/
@[simp]
theorem map_unitX (φ : R →+* R') (S : Set ℕ) :
    Units.map (map φ S : CycloCompletion R S →* CycloCompletion R' S) (unitX R S) = unitX R' S :=
  Units.ext <| by simp

/-- Coefficient change sends the inverse of `q` to the inverse of `q`. -/
@[simp]
theorem map_val_inv_unitX (φ : R →+* R') (S : Set ℕ) :
    map φ S ↑(unitX R S)⁻¹ = ↑(unitX R' S)⁻¹ := by
  rw [← map_unitX φ S, Units.coe_map_inv, MonoidHom.coe_ofClass]

/-- Coefficient change sends `q ^ n` to `q ^ n`, for every integer `n`. -/
@[simp]
theorem map_val_unitX_zpow (φ : R →+* R') (S : Set ℕ) (n : ℤ) :
    map φ S ↑(unitX R S ^ n) = ↑(unitX R' S ^ n) :=
  Units.map_val_zpow (by simp) n

/-- Coefficient change sends the inverse of `q ^ n` to the inverse of `q ^ n`, for every integer
`n`. -/
@[simp]
theorem map_val_inv_unitX_zpow (φ : R →+* R') (S : Set ℕ) (n : ℤ) :
    map φ S ↑(unitX R S ^ n)⁻¹ = ↑(unitX R' S ^ n)⁻¹ := by
  simpa only [zpow_neg] using map_val_unitX_zpow φ S (-n)

/-- Order restriction sends the unit `q` to the unit `q`. -/
@[simp]
theorem restrict_unitX (hUS : U ⊆ S) :
    Units.map (restrict R hUS : CycloCompletion R S →* CycloCompletion R U) (unitX R S) =
      unitX R U :=
  Units.ext <| by simp [restrict_fromPoly]

/-- Order restriction sends the inverse of `q` to the inverse of `q`. -/
@[simp]
theorem restrict_val_inv_unitX (hUS : U ⊆ S) :
    restrict R hUS ↑(unitX R S)⁻¹ = ↑(unitX R U)⁻¹ := by
  rw [← restrict_unitX hUS, Units.coe_map_inv, MonoidHom.coe_ofClass]

/-- Order restriction sends `q ^ n` to `q ^ n`, for every integer `n`. -/
@[simp]
theorem restrict_val_unitX_zpow (hUS : U ⊆ S) (n : ℤ) :
    restrict R hUS ↑(unitX R S ^ n) = ↑(unitX R U ^ n) :=
  Units.map_val_zpow (by simp) n

/-- Order restriction sends the inverse of `q ^ n` to the inverse of `q ^ n`, for every integer
`n`. -/
@[simp]
theorem restrict_val_inv_unitX_zpow (hUS : U ⊆ S) (n : ℤ) :
    restrict R hUS ↑(unitX R S ^ n)⁻¹ = ↑(unitX R U ^ n)⁻¹ := by
  simpa only [zpow_neg] using restrict_val_unitX_zpow hUS (-n)

/-! ### The Laurent-polynomial map -/

variable (R S) in
/-- The Laurent-polynomial map `R[q, q⁻¹] → R[q]^S`: evaluation of Laurent polynomials at the
unit `q`. -/
noncomputable def fromLaurent : R[T;T⁻¹] →ₐ[R] CycloCompletion R S :=
  laurentEval (unitX R S)

/-- The Laurent map is evaluation at the unit `q`. -/
theorem fromLaurent_def : fromLaurent R S = laurentEval (unitX R S) :=
  (rfl)

/-- The Laurent map sends the Laurent monomial `T n` to `q ^ n`, for every integer `n`. -/
@[simp]
theorem fromLaurent_T (n : ℤ) : fromLaurent R S (T n) = ↑(unitX R S ^ n) := by
  rw [fromLaurent_def, laurentEval_T]

/-- The Laurent map extends the polynomial map. -/
@[simp]
theorem fromLaurent_comp_toLaurentAlg : (fromLaurent R S).comp toLaurentAlg = fromPoly R S :=
  Polynomial.algHom_ext <| by simp

/-- The Laurent map extends the polynomial map. -/
@[simp]
theorem fromLaurent_toLaurent (p : R[X]) : fromLaurent R S (toLaurent p) = fromPoly R S p := by
  rw [← toLaurentAlg_apply, ← AlgHom.comp_apply, fromLaurent_comp_toLaurentAlg]

/-- **Uniqueness of the Laurent map.** The Laurent map is the only `R`-algebra map
`R[q, q⁻¹] → R[q]^S` extending the polynomial map. -/
theorem eq_fromLaurent {ψ : R[T;T⁻¹] →ₐ[R] CycloCompletion R S}
    (hψ : ψ.comp toLaurentAlg = fromPoly R S) : ψ = fromLaurent R S :=
  laurentEval_unique _ ψ <| by
    rw [← toLaurent_X, ← toLaurentAlg_apply, ← AlgHom.comp_apply, hψ, val_unitX]

/-- Order restriction commutes with the Laurent maps. -/
@[simp]
theorem restrict_comp_fromLaurent (hUS : U ⊆ S) :
    (restrict R hUS).comp (fromLaurent R S) = fromLaurent R U :=
  eq_fromLaurent <| by rw [AlgHom.comp_assoc, fromLaurent_comp_toLaurentAlg, restrict_comp_fromPoly]

/-- Order restriction commutes with the Laurent maps. -/
@[simp]
theorem restrict_fromLaurent (hUS : U ⊆ S) (p : R[T;T⁻¹]) :
    restrict R hUS (fromLaurent R S p) = fromLaurent R U p := by
  rw [← AlgHom.comp_apply, restrict_comp_fromLaurent]

/-- Coefficient change commutes with the Laurent maps. -/
@[simp]
theorem map_fromLaurent (φ : R →+* R') (S : Set ℕ) (p : R[T;T⁻¹]) :
    map φ S (fromLaurent R S p) = fromLaurent R' S (AddMonoidAlgebra.mapRingHom ℤ φ p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [map_mul, AlgHom.apply_laurentPolynomial_C, mapRingHom_C, map_algebraMap,
      mapRingHom_T, fromLaurent_T]
    rw [map_val_unitX_zpow]

/-- **Finite Laurent comparison.** Modulo an index `f`, the Laurent map is the comparison
isomorphism `R[T;T⁻¹] ⧸ (f) ≃ R[q]/(f)` applied to the class of a Laurent polynomial. -/
theorem proj_fromLaurent (f : cycloIndex R S) (p : R[T;T⁻¹]) :
    proj f (fromLaurent R S p) = quotientSpanToLaurentAlgEquiv
      (isUnit_coeff_zero_of_mem_cycloIndex f.property) (Ideal.Quotient.mk _ p) := by
  rw [fromLaurent_def, ← AlgHom.comp_apply, comp_laurentEval]
  exact (quotientSpanToLaurentAlgEquiv_mk _ (by simp) p).symm

/-- **Finite Laurent comparison.** The kernel of the Laurent map followed by the projection
`R[q]^S → R[q]/(f)` to an index `f` is the ideal generated by `f`, so this composite induces an
injection `R[T;T⁻¹] ⧸ (f) → R[q]/(f)`, the comparison isomorphism of `proj_fromLaurent`. -/
theorem ker_proj_comp_fromLaurent (f : cycloIndex R S) :
    RingHom.ker ((proj f).comp (fromLaurent R S) : R[T;T⁻¹] →+* AdjoinRoot (f : R[X])) =
      Ideal.span {toLaurent (f : R[X])} := by
  rw [fromLaurent_def, comp_laurentEval]
  exact ker_laurentEval_eq_span_toLaurent (by simp)

/-- **The Laurent image criterion** (Habiro, proof of Proposition 7.3). If an index multiple `f x`
of `x ∈ R[q]^S` is a Laurent polynomial `g`, then `f` divides `g` among the Laurent polynomials,
and `x` is the Laurent polynomial `g / f`. -/
theorem exists_eq_fromLaurent_of_fromPoly_mul_eq {f : R[X]} (hf : f ∈ cycloIndex R S)
    {x : CycloCompletion R S} {g : R[T;T⁻¹]} (h : fromPoly R S f * x = fromLaurent R S g) :
    ∃ p : R[T;T⁻¹], g = toLaurent f * p ∧ x = fromLaurent R S p := by
  have hg : g ∈ RingHom.ker ((proj (⟨f, hf⟩ : cycloIndex R S)).comp (fromLaurent R S) :
      R[T;T⁻¹] →+* AdjoinRoot f) := by
    rw [RingHom.mem_ker, AlgHom.coe_toRingHom, AlgHom.comp_apply, ← h, map_mul, proj_fromPoly,
      AdjoinRoot.mk_self, zero_mul]
  rw [ker_proj_comp_fromLaurent, Ideal.mem_span_singleton'] at hg
  obtain ⟨p, rfl⟩ := hg
  refine ⟨p, mul_comm _ _, fromPoly_mul_injective ⟨f, hf⟩ ?_⟩
  simp only [h, map_mul, fromLaurent_toLaurent, mul_comm]

/-- The Laurent map is injective exactly when the polynomial map is, that is, when `S` contains
a positive order or `R` is the zero ring. -/
theorem fromLaurent_injective_iff :
    Function.Injective (fromLaurent R S) ↔ (∃ n ∈ S, 0 < n) ∨ Subsingleton R := by
  rw [← fromPoly_injective_iff]
  rw [← AlgHom.coe_toRingHom, IsLocalization.injective_iff_map_algebraMap_eq (.powers (X : R[X]))]
  simp only [algebraMap_eq_toLaurent, AlgHom.coe_toRingHom, fromLaurent_toLaurent, toLaurent_inj]
  exact ⟨fun h p q ↦ (h p q).mpr, fun h p q ↦ ⟨congrArg _, @h p q⟩⟩

/-- If `S` contains a positive order, the Laurent map is injective. -/
theorem fromLaurent_injective {n : ℕ} (hn : n ∈ S) (hpos : 0 < n) :
    Function.Injective (fromLaurent R S) :=
  fromLaurent_injective_iff.mpr (.inl ⟨n, hn, hpos⟩)

/-! ### Density and the universal property -/

variable (R S) in
/-- The Laurent map `R[q, q⁻¹] → R[q]^S` has dense image. -/
theorem denseRange_fromLaurent : DenseRange (fromLaurent R S) :=
  (denseRange_fromPoly R S).mono <| by
    rintro _ ⟨p, rfl⟩
    exact ⟨toLaurent p, fromLaurent_toLaurent p⟩

variable (R S) in
/-- The ideals `(f)` of `R[q, q⁻¹]`, for the indices `f` of `R[q]^S`, form a basis of the
neighborhoods of zero for the topology induced from `R[q]^S` by the Laurent map. -/
theorem hasBasis_comap_fromLaurent_nhds_zero :
    ((𝓝 (0 : CycloCompletion R S)).comap (fromLaurent R S)).HasBasis
      (fun _ : cycloIndex R S ↦ True)
      fun f ↦ (Ideal.span {toLaurent (f : R[X])} : Set R[T;T⁻¹]) := by
  convert (hasBasis_nhds_zero R S).comap (fromLaurent R S) using 2 with f
  rw [← ker_proj_comp_fromLaurent]
  -- Both sides are the set of all `p` with `proj f (fromLaurent R S p) = 0`.
  rfl

/-- **Universal property for Laurent polynomials.** A ring homomorphism `ψ : R[q, q⁻¹] → B` into a
complete Hausdorff topological ring whose restriction to `R[q]` is `S`-cyclotomically continuous
extends uniquely along the Laurent map to a continuous ring homomorphism `R[q]^S → B`. -/
theorem existsUnique_continuous_comp_fromLaurent_eq {B : Type*} [Ring B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [T2Space B] [CompleteSpace B]
    {ψ : R[T;T⁻¹] →+* B} (hψ : IsCycloContinuous S (ψ.comp toLaurent)) :
    ∃! φ : CycloCompletion R S →+* B,
      Continuous φ ∧ φ.comp (fromLaurent R S : R[T;T⁻¹] →+* CycloCompletion R S) = ψ := by
  have hcomp : (fromLaurent R S : R[T;T⁻¹] →+* CycloCompletion R S).comp toLaurent = fromPoly R S :=
    RingHom.ext fromLaurent_toLaurent
  have h (φ : CycloCompletion R S →+* B) :
      φ.comp (fromLaurent R S : R[T;T⁻¹] →+* CycloCompletion R S) = ψ ↔
        φ.comp (fromPoly R S : R[X] →+* CycloCompletion R S) = ψ.comp toLaurent := by
    rw [← hcomp, ← RingHom.comp_assoc]
    exact ⟨fun h ↦ by rw [h], fun h ↦ IsLocalization.ringHom_ext (.powers (X : R[X])) h⟩
  simpa only [h] using existsUnique_continuous_comp_fromPoly_eq R S _ hψ

/-! ### The factorial expansion of `q⁻¹` in the full completion -/

/-- **Division of a factorial series by `q`.** `q⁻¹ ∑_{n ≥ 0} b_n P_n = ∑_{n ≥ 0} s_n q ^ n P_n`
with the partial sums `s_n = ∑_{m ≤ n} b_m`, by summation by parts. -/
theorem val_inv_unitX_mul_factorialSeries (b : ℕ → R[X]) :
    (↑(unitX R {n | 0 < n})⁻¹ : CycloCompletion R {n | 0 < n}) * factorialSeries b =
      factorialSeries fun n ↦ (∑ m ∈ range (n + 1), b m) * X ^ n := by
  rw [Units.inv_mul_eq_iff_eq_mul, val_unitX, fromPoly_mul_factorialSeries]
  refine ext_factorialIndex fun N ↦ ?_
  simp only [proj_factorialIndex_factorialSeries, AdjoinRoot.mk_eq_mk, factorialIndex_dvd_iff]
  simp only [mul_assoc X, ← mul_sum, X_mul_sum_sum_mul_X_pow_mul_factorialPoly, sub_sub_cancel,
    dvd_mul_left]

/-- **The inverse of `q` in the full completion.** `q⁻¹ = ∑_{n ≥ 0} q ^ n P_n`: this is
`TauCeti.CycloCompletion.val_inv_unitX_mul_factorialSeries` for the series `1 = P_0`. -/
theorem val_inv_unitX_eq_factorialSeries :
    (↑(unitX R {n | 0 < n})⁻¹ : CycloCompletion R {n | 0 < n}) =
      factorialSeries fun n ↦ X ^ n := by
  simpa using val_inv_unitX_mul_factorialSeries (R := R) (Pi.single 0 1)

/-- **Normalized factorial digits of `q⁻¹`.** The `n`th digit of the inverse of `q` in the full
completion is `q ^ n`. -/
@[simp]
theorem factorialDigit_val_inv_unitX (n : ℕ) :
    (↑(unitX R {n | 0 < n})⁻¹ : CycloCompletion R {n | 0 < n}).factorialDigit n = X ^ n := by
  rw [val_inv_unitX_eq_factorialSeries, factorialDigit_factorialSeries fun _ ↦ degree_X_pow_le _]

/-- Modulo `P_N`, the inverse of `q` is `∑_{n < N} q ^ n P_n`. -/
theorem proj_factorialIndex_val_inv_unitX (N : ℕ) :
    proj (factorialIndex R N) (↑(unitX R {n | 0 < n})⁻¹ : CycloCompletion R {n | 0 < n}) =
      AdjoinRoot.mk _ (∑ n ∈ range N, X ^ n * factorialPoly R n) := by
  rw [val_inv_unitX_eq_factorialSeries, proj_factorialIndex_factorialSeries]

/-- **Kontsevich's element divided by `q`.** `F q⁻¹ = ∑_{n ≥ 0} (n + 1) q ^ n P_n`. -/
theorem kontsevich_mul_val_inv_unitX :
    kontsevich R * (↑(unitX R {n | 0 < n})⁻¹ : CycloCompletion R {n | 0 < n}) =
      factorialSeries fun n ↦ ((n : R[X]) + 1) * X ^ n := by
  rw [mul_comm, kontsevich_def, val_inv_unitX_mul_factorialSeries]
  simp

/-- **Normalized factorial digits of `F q⁻¹`.** The `n`th digit of Kontsevich's element divided by
`q` is `(n + 1) q ^ n`. -/
@[simp]
theorem factorialDigit_kontsevich_mul_val_inv_unitX (n : ℕ) :
    (kontsevich R * (↑(unitX R {n | 0 < n})⁻¹ : CycloCompletion R {n | 0 < n})).factorialDigit n =
      ((n : R[X]) + 1) * X ^ n := by
  rw [kontsevich_mul_val_inv_unitX, factorialDigit_factorialSeries fun n ↦ ?_]
  simpa using degree_C_mul_X_pow_le n ((n : R) + 1)

/-! ### The Taylor expansion of `q⁻¹` at one -/

/-- **The Taylor expansion of `q⁻¹` at one.** When `1 ∈ S`, the expansion at the root one of
`Φ_1` of the inverse of `q` is the alternating geometric series `∑ (-1) ^ n X ^ n`, the inverse of
the expansion `1 + X` of `q`. -/
@[simp]
theorem taylorAt_one_val_inv_unitX {B : Type*} [CommRing B] [Algebra R B] (h1 : 1 ∈ S) :
    taylorAt h1 (1 : B) (by simp) (↑(unitX R S)⁻¹ : CycloCompletion R S) =
      PowerSeries.mk fun n ↦ (-1 : B) ^ n := by
  refine left_inv_eq_right_inv (a := taylorAt h1 (1 : B) (by simp) (fromPoly R S X)) ?_ ?_
  · rw [← map_mul, val_inv_unitX_mul_fromPoly_X, map_one]
  · rw [mul_comm, ← PowerSeries.mk_neg_one_pow_mul_one_add_eq_one B]
    simp [taylorAt_fromPoly, add_comm]

end CycloCompletion

/-! ### Reference values -/

open CycloCompletion PolyFamilyLimit

/-- Modulo `P_3`, the inverse of `q` is represented by `1 + q - q ^ 3 - q ^ 4 + q ^ 5`. -/
example : proj (factorialIndex ℤ 3) (↑(unitX ℤ {n | 0 < n})⁻¹ : CycloCompletion ℤ {n | 0 < n}) =
    AdjoinRoot.mk _ (1 + X - X ^ 3 - X ^ 4 + X ^ 5) := by
  rw [proj_factorialIndex_val_inv_unitX]
  congr 1
  simp only [sum_range_succ, sum_range_zero, factorialPoly_succ, factorialPoly_zero]
  ring

/-- In the order-two completion, where order one is absent, `q` is still invertible; modulo
`Φ_2 = q + 1` its inverse is `-1`. -/
example : proj (⟨cyclotomic 2 ℤ, cyclotomic_mem_cycloIndex rfl⟩ : cycloIndex ℤ {2})
    (↑(unitX ℤ {2})⁻¹ : CycloCompletion ℤ {2}) = -1 := by
  have h := root_mul_proj_val_inv_unitX (⟨cyclotomic 2 ℤ, cyclotomic_mem_cycloIndex rfl⟩ :
    cycloIndex ℤ {2})
  have hroot : AdjoinRoot.root (cyclotomic 2 ℤ) = -1 := by
    rw [eq_neg_iff_add_eq_zero, ← AdjoinRoot.mk_X, ← map_one (AdjoinRoot.mk _), ← map_add,
      AdjoinRoot.mk_eq_zero, cyclotomic_two]
  rw [hroot, neg_one_mul, neg_eq_iff_eq_neg] at h
  exact h

/-- At a root `ζ` of `Φ_n` in a field, the inverse of `q` takes the value `ζ⁻¹`. -/
example {K : Type*} [Field K] (S : Set ℕ) {n : ℕ} (hn : n ∈ S) (ζ : K)
    (hζ : aeval ζ (cyclotomic n ℤ) = 0) :
    evalRoot hn ζ hζ (↑(unitX ℤ S)⁻¹ : CycloCompletion ℤ S) = ζ⁻¹ := by
  simp

/-- The first normalized factorial digits of `q⁻¹` are `1, q, q ^ 2`. -/
example : (↑(unitX ℤ {n | 0 < n})⁻¹ : CycloCompletion ℤ {n | 0 < n}).factorialDigit 0 = 1 ∧
    (↑(unitX ℤ {n | 0 < n})⁻¹ : CycloCompletion ℤ {n | 0 < n}).factorialDigit 2 = X ^ 2 := by
  simp

/-- The Laurent monomial `T (-1)` maps to the inverse of `q`. -/
example (S : Set ℕ) : fromLaurent ℤ S (T (-1)) = ↑(unitX ℤ S)⁻¹ := by
  simp

/-- The finite Laurent comparison modulo `Φ_3 = q ^ 2 + q + 1` sends the Laurent monomial `q ^ 2`
to the class of `-1 - q`. -/
example : quotientSpanToLaurentAlgEquiv
    (isUnit_coeff_zero_of_mem_cycloIndex (cyclotomic_mem_cycloIndex (Set.mem_singleton 3)))
    (Ideal.Quotient.mk _ (T 2)) = AdjoinRoot.mk (cyclotomic 3 ℤ) (-1 - X) := by
  have h : (T 2 : ℤ[T;T⁻¹]) = toLaurent (X ^ 2) := by simp [toLaurent_X_pow]
  rw [h, quotientSpanToLaurentAlgEquiv_mk_toLaurent, AdjoinRoot.mk_eq_mk, cyclotomic_three]
  exact dvd_of_eq (by ring)

/-- The empty completion is zero, while a completion with a positive order embeds the Laurent
polynomials. -/
example : Subsingleton (CycloCompletion ℤ ∅) ∧ Function.Injective (fromLaurent ℤ {1}) :=
  ⟨inferInstance, fromLaurent_injective rfl one_pos⟩

end TauCeti
