/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-!
# Multiplicative indicators on finite adeles

A multiplicative indicator keeps the components on a set of places and replaces all other
components by one. The set need not be finite: replacing components by one preserves the
restricted product condition. Applied to a diagonal idele, this gives a principal component on a
chosen set of primes without introducing any new denominators elsewhere.

Applied to `0` on the complement of a set `S` of places, it gives the idempotent
`IsDedekindDomain.FiniteAdeleRing.indicatorOne S`, with component `1` at the places of `S` and `0`
elsewhere. Multiplying by it keeps the components on `S` and kills the others, so it cuts objects
over the finite adeles (for instance invertible matrices, through `IsIdempotentElem.cutGL`) into
their parts at the places of `S` and away from `S`.

On a module over the integral finite adeles, the indicator of `S` fixes every vector that the
indicator of `Sᶜ` kills (`IsDedekindDomain.FiniteAdeleRing.indicatorOne_smul_eq_self`). On a
module on which `indicatorOne {v}ᶜ` acts by zero, so that the module lives at the single place
`v`, every element of the Dedekind domain outside `v` acts bijectively
(`IsDedekindDomain.FiniteAdeleRing.algebraMap_smul_bijective`).
-/

public noncomputable section

namespace IsDedekindDomain.FiniteAdeleRing

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

open scoped FiniteAdeleRing

/-- Keep the components of a finite adele in `S` and replace the rest by one. -/
def mulIndicator (S : Set (HeightOneSpectrum R)) : 𝔸ᶠ[R, K] →* 𝔸ᶠ[R, K] := by
  classical
  let f (a : 𝔸ᶠ[R, K]) : 𝔸ᶠ[R, K] := ⟨fun v ↦ if v ∈ S then a v else 1, by
    filter_upwards [a.cofinite_mem_adicCompletionIntegers] with v hv
    by_cases h : v ∈ S <;> simp [h, hv]⟩
  exact {
    toFun := f
    map_one' := ext K fun v ↦ by
      -- Evaluate the dependent tuple at `v` before simplifying the indicator.
      change (if v ∈ S then (1 : 𝔸ᶠ[R, K]) v else 1) = (1 : 𝔸ᶠ[R, K]) v
      simp
    map_mul' := fun a b ↦ ext K fun v ↦ by
      -- The two sides are coordinatewise products by definition of the restricted product.
      change (if v ∈ S then (a * b) v else 1) =
        (if v ∈ S then a v else 1) * (if v ∈ S then b v else 1)
      by_cases h : v ∈ S <;> simp [h] }

open Classical in
/-- The coordinate of a multiplicative indicator is the original coordinate on `S`, and one
elsewhere. -/
theorem mulIndicator_apply (S : Set (HeightOneSpectrum R)) (a : 𝔸ᶠ[R, K])
    (v : HeightOneSpectrum R) : mulIndicator S a v = if v ∈ S then a v else 1 := (rfl)

/-- On the selected places the multiplicative indicator keeps the original component. -/
@[simp] theorem mulIndicator_apply_of_mem {S : Set (HeightOneSpectrum R)} (a : 𝔸ᶠ[R, K])
    {v : HeightOneSpectrum R} (hv : v ∈ S) : mulIndicator S a v = a v := by
  classical
  rw [mulIndicator_apply, ite_eq_left hv]

/-- Off the selected places the multiplicative indicator has component one. -/
@[simp] theorem mulIndicator_apply_of_notMem {S : Set (HeightOneSpectrum R)} (a : 𝔸ᶠ[R, K])
    {v : HeightOneSpectrum R} (hv : v ∉ S) : mulIndicator S a v = 1 := by
  classical
  rw [mulIndicator_apply, ite_eq_right hv]

/-- The indicator is integral exactly when the selected components are integral. -/
theorem mulIndicator_mem_integralAdeles {S : Set (HeightOneSpectrum R)}
    {a : 𝔸ᶠ[R, K]} : mulIndicator S a ∈ integralAdeles R K ↔
      ∀ v ∈ S, a v ∈ v.adicCompletionIntegers K := by
  rw [mem_integralAdeles]
  refine ⟨fun h v hv ↦ by simpa [hv] using h v, fun h v ↦ ?_⟩
  by_cases hv : v ∈ S
  · simpa [hv] using h v hv
  · simp [hv]

/-- The **indicator of a set `S` of places**: the finite adele with component `1` at the places of
`S` and `0` elsewhere. It is the multiplicative indicator of the complement of `S` applied to `0`.
-/
def indicatorOne (S : Set (HeightOneSpectrum R)) : 𝔸ᶠ[R, K] :=
  mulIndicator Sᶜ 0

open Classical in
/-- The component of the indicator of `S` is `1` on `S` and `0` elsewhere. -/
theorem indicatorOne_apply (S : Set (HeightOneSpectrum R)) (v : HeightOneSpectrum R) :
    indicatorOne (K := K) S v = if v ∈ S then 1 else 0 := by
  by_cases hv : v ∈ S
  · rw [indicatorOne, mulIndicator_apply_of_notMem _ (Set.notMem_compl_iff.2 hv), ite_eq_left hv]
  · rw [indicatorOne, mulIndicator_apply_of_mem _ (Set.mem_compl hv), ite_eq_right hv,
      zero_apply]

/-- The indicator of `S` has component `1` at the places of `S`. -/
@[simp]
theorem indicatorOne_apply_of_mem {S : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
    (hv : v ∈ S) : indicatorOne (K := K) S v = 1 := by
  classical
  rw [indicatorOne_apply, ite_eq_left hv]

/-- The indicator of `S` has component `0` away from `S`. -/
@[simp]
theorem indicatorOne_apply_of_notMem {S : Set (HeightOneSpectrum R)} {v : HeightOneSpectrum R}
    (hv : v ∉ S) : indicatorOne (K := K) S v = 0 := by
  classical
  rw [indicatorOne_apply, ite_eq_right hv]

/-- If a finite adele has component `1` at every place of `S`, then multiplying the indicator of
`S` by it leaves the indicator unchanged. -/
theorem mul_indicatorOne_eq_of_forall {S : Set (HeightOneSpectrum R)} {a : 𝔸ᶠ[R, K]}
    (ha : ∀ v ∈ S, a v = 1) :
    a * indicatorOne (K := K) S = indicatorOne (K := K) S :=
  ext K fun v ↦ by
    rw [mul_apply]
    by_cases hv : v ∈ S
    · rw [indicatorOne_apply_of_mem hv, ha v hv, one_mul]
    · rw [indicatorOne_apply_of_notMem hv, mul_zero]

/-- If a finite adele vanishes at every place outside `S`, then multiplying it by the indicator of
`S` leaves it unchanged. -/
theorem indicatorOne_mul_eq_of_forall {S : Set (HeightOneSpectrum R)} {a : 𝔸ᶠ[R, K]}
    (ha : ∀ v ∉ S, a v = 0) :
    indicatorOne (K := K) S * a = a :=
  ext K fun v ↦ by
    rw [mul_apply]
    by_cases hv : v ∈ S
    · rw [indicatorOne_apply_of_mem hv, one_mul]
    · rw [indicatorOne_apply_of_notMem hv, zero_mul, ha v hv]

/-- The indicator of the empty set of places is `0`. -/
@[simp]
theorem indicatorOne_empty : indicatorOne (K := K) (∅ : Set (HeightOneSpectrum R)) = 0 :=
  ext K fun _ ↦ indicatorOne_apply_of_notMem (Set.notMem_empty _)

/-- The indicator of the set of all finite places is `1`. -/
@[simp]
theorem indicatorOne_univ : indicatorOne (K := K) (Set.univ : Set (HeightOneSpectrum R)) = 1 :=
  ext K fun _ ↦ indicatorOne_apply_of_mem (Set.mem_univ _)

/-- The indicator of `S` times the indicator of `T` is the indicator of `S ∩ T`. -/
@[simp]
theorem indicatorOne_mul_indicatorOne (S T : Set (HeightOneSpectrum R)) :
    indicatorOne (K := K) S * indicatorOne T = indicatorOne (S ∩ T) := by
  classical
  refine ext K fun v ↦ ?_
  simpa [indicatorOne_apply, Set.indicator_apply] using
    (congrFun (Set.inter_indicator_one (M₀ := v.adicCompletion K) (s := S) (t := T)) v).symm

/-- The indicators of disjoint sets of places are orthogonal: `e_S e_T = 0`. -/
theorem indicatorOne_mul_indicatorOne_of_disjoint {S T : Set (HeightOneSpectrum R)}
    (h : Disjoint S T) : indicatorOne (K := K) S * indicatorOne T = 0 := by
  rw [indicatorOne_mul_indicatorOne, h.inter_eq, indicatorOne_empty]

/-- The indicator of the union of disjoint sets of places is the sum of their indicators. -/
theorem indicatorOne_union_of_disjoint {S T : Set (HeightOneSpectrum R)} (h : Disjoint S T) :
    indicatorOne (K := K) (S ∪ T) = indicatorOne S + indicatorOne T := by
  refine ext K fun v ↦ ?_
  by_cases hv : v ∈ S
  · simp [hv, Set.disjoint_left.1 h hv]
  · by_cases hv' : v ∈ T <;> simp [hv, hv']

/-- The indicator of a set of places is idempotent. -/
@[simp]
theorem isIdempotentElem_indicatorOne (S : Set (HeightOneSpectrum R)) :
    IsIdempotentElem (indicatorOne (K := K) S) := by
  rw [IsIdempotentElem, indicatorOne_mul_indicatorOne, Set.inter_self]

/-- `1` minus the indicator of `S` is the indicator of the complement of `S`. -/
@[simp]
theorem one_sub_indicatorOne (S : Set (HeightOneSpectrum R)) :
    1 - indicatorOne (K := K) S = indicatorOne Sᶜ := by
  classical
  refine ext K fun v ↦ ?_
  simpa [indicatorOne_apply, Set.indicator_apply] using
    (congrFun (Set.indicator_compl S (1 : HeightOneSpectrum R → v.adicCompletion K)) v).symm

/-- The indicator of a set of places is an integral finite adele. It takes priority over the
place-by-place unfolding `IsDedekindDomain.FiniteAdeleRing.mem_integralAdeles` as a `simp` lemma.
-/
@[simp high]
theorem indicatorOne_mem_integralAdeles (S : Set (HeightOneSpectrum R)) :
    indicatorOne (K := K) S ∈ integralAdeles R K :=
  mulIndicator_mem_integralAdeles.2 fun _ _ ↦ zero_mem _

/-- Cutting an adele to `S` is integral exactly when its components on `S` are integral. -/
theorem indicatorOne_mul_mem_integralAdeles_iff (S : Set (HeightOneSpectrum R))
    (a : 𝔸ᶠ[R, K]) : indicatorOne S * a ∈ integralAdeles R K ↔
      ∀ v ∈ S, a v ∈ v.adicCompletionIntegers K := by
  have h : indicatorOne S * a + indicatorOne Sᶜ = mulIndicator S a := by
    refine ext K fun v ↦ ?_
    by_cases hv : v ∈ S <;> simp [hv, add_apply, mul_apply]
  rw [← mulIndicator_mem_integralAdeles, ← h]
  exact ⟨fun ha ↦ add_mem ha (indicatorOne_mem_integralAdeles _), fun ha ↦ by
    simpa only [add_sub_cancel_right] using sub_mem ha (indicatorOne_mem_integralAdeles Sᶜ)⟩

/-- Cutting an adele to `S` is integral exactly when the adele is integral at the places of `S`,
that is, `Sᶜ`-integral. -/
theorem indicatorOne_mul_mem_integralAdeles_iff_mem_sIntegralAdeles
    (S : Set (HeightOneSpectrum R)) (a : 𝔸ᶠ[R, K]) :
    indicatorOne S * a ∈ integralAdeles R K ↔ a ∈ sIntegralAdeles R K Sᶜ := by
  simp only [indicatorOne_mul_mem_integralAdeles_iff, mem_sIntegralAdeles, Set.mem_compl_iff,
    not_not]

/-- **Membership splits along a set of places.** A vector of a module over the finite adeles lies
in a submodule over the integral finite adeles if and only if its part `e_S • y` at the places of
`S` and its part `e_{Sᶜ} • y` away from `S` do. -/
theorem mem_iff_indicatorOne_smul_mem_and_indicatorOne_compl_smul_mem
    {M : Type*} [AddCommMonoid M] [Module (FiniteAdeleRing R K) M]
    (S : Set (HeightOneSpectrum R)) {L : Submodule (integralAdeles R K) M} {y : M} :
    y ∈ L ↔ indicatorOne (K := K) S • y ∈ L ∧ indicatorOne (K := K) Sᶜ • y ∈ L := by
  simpa only [Subalgebra.smul_def, Subalgebra.coe_sub, Subalgebra.coe_one,
    one_sub_indicatorOne] using
    L.mem_iff_smul_mem_and_one_sub_smul_mem
      (⟨_, indicatorOne_mem_integralAdeles S⟩ : integralAdeles R K)

section Module

variable {Q : Type*} [AddCommMonoid Q] [Module (integralAdeles R K) Q]

/-- On a module `Q` over the integral finite adeles `Ô`, the indicator of a set `S` of places
fixes every `q` that the indicator of `Sᶜ` kills. -/
theorem indicatorOne_smul_eq_self {S : Set (HeightOneSpectrum R)} {q : Q}
    (h_kill : (⟨indicatorOne Sᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) • q = 0) :
    (⟨indicatorOne S, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) • q = q := by
  -- `e_{Sᶜ} = 1 - e_S` in `Ô`, so `e_S q = e_S q + (1 - e_S) q = q`.
  have h_compl : (⟨indicatorOne Sᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) =
      1 - ⟨indicatorOne S, indicatorOne_mem_integralAdeles _⟩ :=
    Subtype.ext (one_sub_indicatorOne (K := K) S).symm
  rw [h_compl] at h_kill
  rw [← add_zero (_ • q), ← h_kill, smul_add_one_sub_smul]

/-- On a module `Q` over the integral finite adeles `Ô` on which the indicator of the places other
than `v` acts by zero, every `r ∉ v` acts bijectively. -/
theorem algebraMap_smul_bijective {v : HeightOneSpectrum R} {r : R} (hr : r ∉ v.asIdeal)
    (h_kill : ∀ q : Q,
      (⟨indicatorOne {v}ᶜ, indicatorOne_mem_integralAdeles _⟩ : integralAdeles R K) • q = 0) :
    Function.Bijective fun q : Q ↦ algebraMap R (integralAdeles R K) r • q := by
  have hrK : algebraMap R K r ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 fun h ↦ hr (h ▸ v.asIdeal.zero_mem)
  -- `x` has component `r⁻¹` at `v` and `0` elsewhere; it is integral as `r` is a unit at `v`.
  set x := indicatorOne (K := K) {v} * algebraMap K (FiniteAdeleRing R K) (algebraMap R K r)⁻¹
    with hx_def
  have hx : x ∈ integralAdeles R K := by
    refine mem_integralAdeles.2 fun w ↦ ?_
    obtain rfl | hw := eq_or_ne w v
    · rw [mul_apply, indicatorOne_apply_of_mem rfl, one_mul]
      refine (HeightOneSpectrum.algebraMap_mem_adicCompletionIntegers_iff _ _).2
        ((map_inv₀ (w.valuation K) _).trans ?_).le
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff.2 hr, inv_one]
    · rw [mul_apply, indicatorOne_apply_of_notMem hw, zero_mul]
      exact zero_mem _
  have hx_mul : (⟨x, hx⟩ : integralAdeles R K) * algebraMap R _ r =
      ⟨indicatorOne {v}, indicatorOne_mem_integralAdeles _⟩ :=
    Subtype.ext <| by
      simp [hx_def, IsScalarTower.algebraMap_apply R K 𝔸ᶠ[R, K], mul_assoc, ← map_mul, hrK]
  -- Every `q` equals its part at `v`, which is `x (r q) = r (x q)`.
  have h_self (q : Q) :
      (⟨x, hx⟩ : integralAdeles R K) • algebraMap R (integralAdeles R K) r • q = q := by
    rw [← mul_smul, hx_mul, indicatorOne_smul_eq_self (h_kill q)]
  refine ⟨fun q₁ q₂ h ↦ ?_, fun q ↦ ⟨(⟨x, hx⟩ : integralAdeles R K) • q, ?_⟩⟩
  · rw [← h_self q₁, ← h_self q₂]
    exact congrArg ((⟨x, hx⟩ : integralAdeles R K) • ·) h
  · dsimp only
    rw [smul_comm]
    exact h_self q

end Module

end IsDedekindDomain.FiniteAdeleRing
