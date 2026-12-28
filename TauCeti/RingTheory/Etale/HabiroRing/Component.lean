/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Etale.HabiroRing.Orders
public import TauCeti.RingTheory.Polynomial.Cyclotomic.OrderComponent
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.NumberTheory.Cyclotomic.DistributionRelation
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# The component decomposition of the arithmetic Habiro ring

Let `R` be a formally étale `ℤ`-algebra in which the natural number `Δ` is invertible, such as
`𝓞_K[1/Δ]`. In the arithmetic Habiro ring of `R` the primes dividing `Δ` impose no gluing condition,
so two components `f_m` and `f_n` are related only if the orders `m` and `n` have the same
`Δ`-primary part. Hence, for `Δ ≠ 0`, the arithmetic Habiro ring is the product, over the orders `d`
all of whose prime factors divide `Δ`, of the rings of glued families on the orders `d * k` with `k`
coprime to `Δ` (`TauCeti.arithmeticHabiroRing.componentProductEquiv`). If `Δ` has a prime factor
this product has infinitely many factors, and the arithmetic Habiro ring of a nonzero `R` has
idempotents other than `0` and `1`.

A single factor can still have nontrivial idempotents. Suppose that `R` is étale over `ℤ` and
`p`-adically separated for all primes `p ∤ Δ`. Then an element of the factor of `d` is determined
by its component of order `d`, a power series over `A_d(R) = R[X]/(Φ_d)`
(`TauCeti.arithmeticHabiroRingOn.taylor_injective_of_mem_primaryOrders`). So the factor is a domain
if `A_d(R)` is one, for example if `R` is contained in a field over which `Φ_d` is irreducible. For
`d = 1` this always holds when `R` is a domain. In general `A_d(R)` is not a domain: for
`R = ℤ[i, 1/2]` and `d = 4` it contains the idempotent `(1 - i ζ_4) / 2`.

## Main definitions

* `TauCeti.arithmeticHabiroRing.componentProductEquiv`: the arithmetic Habiro ring as the product of
  the arithmetic Habiro rings on the components of the orders.

## Main results

* `TauCeti.isGluingClosed_orderComponent`: if `Δ` is invertible in `R`, the components of the orders
  are gluing-closed.
* `TauCeti.arithmeticHabiroRing.orthogonalIdempotents_orderComponent`: the indicator families of the
  components are orthogonal idempotents.
* `TauCeti.arithmeticHabiroRing.exists_isIdempotentElem_ne_zero_ne_one`: there are nontrivial
  idempotents if `Δ` has a prime factor.
* `TauCeti.arithmeticHabiroRingOn.taylor_injective_of_mem_primaryOrders`: on the component of `d`,
  the Taylor expansion at `ζ_d` is injective.
* `TauCeti.arithmeticHabiroRingOn.isDomain_orderComponent`,
  `TauCeti.arithmeticHabiroRingOn.isDomain_orderComponent_one`: sufficient conditions for the factor
  of a component to be a domain.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), Remark 1.2, p. 7. The remark calls the factors domains without a
  condition on `d`. The case `R = ℤ[i, 1/2]`, `Δ = 4`, `d = 4` shows that one is needed.
-/

public section

open Polynomial Ideal

namespace TauCeti

open DeltaRing

variable {Δ : ℕ}

/-- If `Δ` is invertible in `R`, the components of the orders with respect to `Δ` are
gluing-closed. -/
theorem isGluingClosed_orderComponent {R : Type*} [CommRing R] (hΔ : IsUnit (Δ : R)) (d : ℕ+) :
    IsGluingClosed R (orderComponent Δ d) :=
  isGluingClosed_iff.mpr fun _ hp hu _ _ h ↦ mem_orderComponent_iff_of_eq_mul
    (hp.coprime_iff_not_dvd.mpr fun hpΔ ↦ hu (isUnit_of_dvd_unit (Nat.cast_dvd_cast hpΔ) hΔ)) h

namespace arithmeticHabiroRing

variable (R : Type*) [CommRing R] [Algebra.FormallyEtale ℤ R]

/-- **The component decomposition.** If `Δ` is invertible in `R`, the arithmetic Habiro ring of `R`
is the product of the arithmetic Habiro rings on the components of the orders. The components are
indexed by `primaryOrders Δ`, for `Δ ≠ 0` the orders `d` all of whose prime factors divide `Δ`. -/
noncomputable def componentProductEquiv (hΔ : IsUnit (Δ : R)) :
    arithmeticHabiroRing R ≃+*
      ∀ d : primaryOrders Δ, arithmeticHabiroRingOn R (orderComponent Δ (d : ℕ+)) :=
  piEquivOfPartition (orderComponentPartition Δ) fun d ↦ isGluingClosed_orderComponent hΔ d

variable {R}

/-- The factor of `componentProductEquiv` at `d` is restriction to the component of `d`. -/
@[simp]
theorem componentProductEquiv_apply (hΔ : IsUnit (Δ : R)) (f : arithmeticHabiroRing R)
    (d : primaryOrders Δ) :
    componentProductEquiv R hΔ f d = restrictOrders R (orderComponent Δ (d : ℕ+)) f :=
  piEquivOfPartition_apply ..

/-- The inverse of `componentProductEquiv` takes the component of order `m` from the factor at the
`Δ`-primary part of `m`. -/
@[simp]
theorem componentProductEquiv_symm_apply (hΔ : IsUnit (Δ : R))
    (f : ∀ d : primaryOrders Δ, arithmeticHabiroRingOn R (orderComponent Δ (d : ℕ+))) (m : ℕ+) :
    ((componentProductEquiv R hΔ).symm f).val m =
      (f (primaryOrder Δ m)).val ⟨m, mem_orderComponent_primaryOrder Δ m⟩ := by
  obtain ⟨g, rfl⟩ := (componentProductEquiv R hΔ).surjective f
  rw [RingEquiv.symm_apply_apply, componentProductEquiv_apply, restrictOrders_apply]

/-- The indicator families of the components are orthogonal idempotents of the arithmetic Habiro
ring. -/
theorem orthogonalIdempotents_orderComponent (hΔ : IsUnit (Δ : R)) :
    OrthogonalIdempotents fun d : primaryOrders Δ ↦
      orderIndicator (isGluingClosed_orderComponent hΔ (d : ℕ+)) :=
  orthogonalIdempotents_orderIndicator (orderComponentPartition Δ).disjoint _

/-- If a natural number `Δ` with a prime factor is invertible in the nonzero ring `R`, the
arithmetic Habiro ring of `R` has an idempotent other than `0` and `1`, for example the indicator
family of the orders coprime to `Δ`. -/
theorem exists_isIdempotentElem_ne_zero_ne_one [Nontrivial R] (hΔ : IsUnit (Δ : R))
    (h : Δ.primeFactors.Nonempty) :
    ∃ e : arithmeticHabiroRing R, IsIdempotentElem e ∧ e ≠ 0 ∧ e ≠ 1 := by
  have hcl := isGluingClosed_orderComponent hΔ 1
  refine ⟨orderIndicator hcl, isIdempotentElem_orderIndicator hcl, ?_, ?_⟩
  · rw [Ne, orderIndicator_eq_zero_iff, ← Ne, Set.ne_empty_iff_nonempty]
    exact ⟨1, self_mem_orderComponent Δ 1⟩
  · rw [Ne, orderIndicator_eq_one_iff]
    obtain ⟨p, hp⟩ := h
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hΔ0 : Δ ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
    intro huniv
    have h1 : (⟨p, hp'.pos⟩ : ℕ+) ∈ orderComponent Δ 1 := huniv ▸ Set.mem_univ _
    exact hp'.coprime_iff_not_dvd.mp ((mem_orderComponent_one_iff hΔ0).mp h1)
      (Nat.dvd_of_mem_primeFactors hp)

end arithmeticHabiroRing

namespace arithmeticHabiroRingOn

variable {R : Type*} [CommRing R] [Algebra.Etale ℤ R] {d : ℕ+}

/-- **The Taylor expansion of minimal order determines a component.** Let `R` be étale over `ℤ` and
`p`-adically separated for every prime `p` not dividing `Δ ≠ 0`. On the component of an order `d`
all of whose prime factors divide `Δ`, a glued family is determined by its expansion at `ζ_d`. -/
theorem taylor_injective_of_mem_primaryOrders (hΔ : Δ ≠ 0)
    (hR : ∀ p : ℕ, p.Prime → ¬p ∣ Δ → IsHausdorff (span {(p : R)}) R) (hd : d ∈ primaryOrders Δ) :
    Function.Injective
      (taylor (R := R) (⟨d, self_mem_orderComponent Δ d⟩ : orderComponent Δ d)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  -- Vanishing propagates along the edges `l → m = p * l`, which reach every order from `d`.
  suffices h : ∀ (m : ℕ+) (hm : m ∈ orderComponent Δ d), f.val ⟨m, hm⟩ = 0 from
    ext fun m ↦ by simpa using h m m.prop
  intro m hm
  induction hm using orderComponent_induction hΔ hd with
  | self => exact (taylor_apply _ f).symm.trans hf
  | prime_mul p l m hl hm hp hpΔ hml ih => ?_
  have : Fact p.Prime := ⟨hp⟩
  have := hR p hp hpΔ
  have key := mem_arithmeticHabiroRingOn_iff.mp f.prop p (m := ⟨l, hl⟩) (n := ⟨m, hm⟩) hml
  rw [ih, map_zero, map_zero, eq_comm] at key
  -- The Frobenius and the completion map are injective.
  have hφ := (IsFrobeniusLift.completedEtaleFrobenius_bijective_of_etale_int p R).injective
  have hι : Function.Injective (algebraMap R (AdicCompletion (span {(p : R)}) R)) :=
    AdicCompletion.of_injective _ R
  refine PowerSeries.map_injective _ (AdjoinRoot.map_injective hι (cyclotomic.monic _ R)
    (map_cyclotomic (m : ℕ) _).symm) ?_
  refine PowerSeries.map_injective _ (AdjoinRoot.map_injective hφ (cyclotomic.monic _ _)
    (map_cyclotomic (m : ℕ) _).symm) ?_
  rw [key, map_zero, map_zero]

/-- Let `R` be étale over `ℤ` and a subring of a field `K` over which `Φ_d` is irreducible, and let
`Δ ≠ 0`. If no prime `p ∤ Δ` is invertible in `R`, the arithmetic Habiro ring on the component of
`d` is a domain. -/
theorem isDomain_orderComponent {K : Type*} [Field K] [Algebra R K] [FaithfulSMul R K]
    (hΔ : Δ ≠ 0) (hR : ∀ p : ℕ, p.Prime → ¬p ∣ Δ → ¬IsUnit (p : R))
    (hirr : Irreducible (cyclotomic (d : ℕ) K)) :
    IsDomain (arithmeticHabiroRingOn R (orderComponent Δ d)) := by
  have hK := FaithfulSMul.algebraMap_injective R K
  have : IsDomain R := hK.isDomain _
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  -- `R` is flat over `ℤ`, so `K` has characteristic zero.
  have : CharZero R := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ R)
  have : CharZero K := Algebra.charZero_of_charZero R K
  -- The component of `d` is that of the `Δ`-primary part of `d`.
  obtain ⟨e, he⟩ : ∃ e, primaryOrder Δ d = e := ⟨_, rfl⟩
  have hde : orderComponent Δ d = orderComponent Δ e :=
    orderComponent_eq_iff.mpr (mem_orderComponent_iff_primaryOrder_eq.mpr he)
  have hdvd : ((e : ℕ+) : ℕ) ∣ d := by
    rw [← he, coe_primaryOrder]
    exact Nat.isExactDivisor_prodPrimePow.dvd
  have : NeZero ((d : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr d.ne_zero⟩
  replace hirr := irreducible_cyclotomic_of_dvd hirr hdvd
  rw [hde]
  -- `A_d(R)` is a subring of the field `A_d(K)`.
  have : Fact (Irreducible (cyclotomic ((e : ℕ+) : ℕ) K)) := ⟨hirr⟩
  have : IsDomain (AdjoinRoot (cyclotomic ((e : ℕ+) : ℕ) R)) :=
    (AdjoinRoot.map_injective hK (cyclotomic.monic _ R) (map_cyclotomic _ _).symm).isDomain _
  exact (taylor_injective_of_mem_primaryOrders hΔ (fun p hp hpΔ ↦
    IsHausdorff.of_isDomain _ (mt span_singleton_eq_top.mp (hR p hp hpΔ))) e.prop).isDomain _

/-- Let `R` be a domain étale over `ℤ` in which no prime `p ∤ Δ` is invertible, for `Δ ≠ 0`. Then
the arithmetic Habiro ring on the orders coprime to `Δ` is a domain. -/
theorem isDomain_orderComponent_one [IsDomain R] (hΔ : Δ ≠ 0)
    (hR : ∀ p : ℕ, p.Prime → ¬p ∣ Δ → ¬IsUnit (p : R)) :
    IsDomain (arithmeticHabiroRingOn R (orderComponent Δ 1)) :=
  isDomain_orderComponent (K := FractionRing R) hΔ hR <| by
    simpa using irreducible_X_sub_C (1 : FractionRing R)

end arithmeticHabiroRingOn

end TauCeti
