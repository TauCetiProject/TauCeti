/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.ValuationClass
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.Localization.Away.FractionRing
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective

/-!
# Taylor expansions and valuation classes: the domain factors over `ℤ[1/Δ]`

If `Δ` is a unit of `R`, Habiro's completion of `R[q]` at the positive orders is the product of the
completions `R[q]^{S_a}` at the valuation classes `S_a = TauCeti.valuationOrders Δ a`
(`TauCeti.CycloCompletion.valuationOrdersEquiv`). For `R = ℤ[1/Δ]` with `Δ ≠ 0` every factor is a
domain, and the Taylor expansion at a root of `Φ_n`, for any single order `n` of the class, embeds
it in a power series ring. So the completion over `ℤ[1/Δ]`, which is not a domain for `Δ > 1`, is a
product of domains.

This includes the orders `n` divisible by a prime factor `p` of `Δ`. There `ℤ[1/Δ]` is not
`p`-adically separated, and Habiro's rigidity theorem
`TauCeti.CycloCompletion.taylorAt_injective` does not apply. Over `ℤ[1/Δ, ζ_n]` the completion at
the order `n` can indeed split into several factors, one for each class of close roots of `Φ_n`.
These factors are conjugate, as `Φ_n` is irreducible over `ℚ`, so an element with coefficients in
`ℤ[1/Δ]` that vanishes in one of them vanishes in all
(`TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`).

Consequently the Taylor expansion of an element of the full completion over `ℤ[1/Δ]` at a root of
`Φ_n`, `n ∈ S_a`, sees exactly its component at `S_a`: it depends only on that component, and it
vanishes only if that component does. So for `Δ > 1` one such expansion does not determine the
elements of the full completion, while for `Δ = 1` it does
(`TauCeti.CycloCompletion.taylorAt_pos_injective`).

## Main results

* `TauCeti.CycloCompletion.taylorAt_valuationOrdersEquiv_symm`: the expansion at an order of `S_a`
  of the element with components `y` is the expansion of `y a`.
* `TauCeti.CycloCompletion.taylorAt_eq_zero_iff_restrict_valuationOrders_eq_zero`: if `S_a`
  is connected over `R`, the expansion of an element of the full completion at an order `n` of
  `S_a` with `Φ_n` irreducible vanishes exactly when its component at `S_a` does.
* `TauCeti.CycloCompletion.taylorAt_pos_not_injective_of_isUnit`: if `Δ ≠ 1` is a unit of a
  nontrivial ring, the expansion of the full completion at one root is not injective.
* `TauCeti.CycloCompletion.taylorAt_localizationAway_injective`: over `ℤ[1/Δ]`, the expansion of
  the completion at a valuation class at any one root is injective.
* `TauCeti.CycloCompletion.taylorAt_localizationAway_eq_zero_iff`: over `ℤ[1/Δ]`, the expansion of
  an element of the full completion at an order of `S_a` vanishes exactly when its component at
  `S_a` does.
* `TauCeti.CycloCompletion.isDomain_localizationAway_valuationOrders`: over `ℤ[1/Δ]` with `Δ ≠ 0`,
  the completion at a valuation class is a domain, as an instance.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 5.2 and Corollary 5.1, p. 1138, for the separated case.
* S. Garoufalidis, P. Scholze, C. Wheeler, D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2, §1.4, Remark 1.2, p. 7, for the decomposition after inverting `Δ`.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

/-! ### The expansion at an order of a class sees the component at that class -/

variable {R : Type*} [CommRing R] {B : Type*} [CommRing B] [Algebra R B] {Δ n : ℕ}
  {a : Δ.primeFactors → ℕ} {ζ : B}

/-- Let `Δ` be a unit of `R`, and let `n` lie in the valuation class of `a`. The Taylor expansion at
a root of `Φ_n` of the element of `R[q]^{n > 0}` with components `y` is the expansion of `y a`: the
other components do not contribute. -/
theorem taylorAt_valuationOrdersEquiv_symm (hΔ : IsUnit (Δ : R)) (hn : n ∈ valuationOrders Δ a)
    (hζ : aeval ζ (cyclotomic n R) = 0) (y : ∀ b, CycloCompletion R (valuationOrders Δ b)) :
    taylorAt (valuationOrders_subset a hn) ζ hζ ((valuationOrdersEquiv hΔ).symm y) =
      taylorAt hn ζ hζ (y a) := by
  rw [← taylorAt_restrict (hn := hn) (hTS := valuationOrders_subset a),
    restrict_valuationOrdersEquiv_symm]

/-- Let the valuation class of `a` be connected over `R`, and let `n` be an order of that class such
that `Φ_n` is irreducible over a field containing `R`. An element of `R[q]^{n > 0}` has zero Taylor
expansion at a root of `Φ_n`, in an algebra on which `R` acts faithfully, exactly when it restricts
to `0` on the class of `a`. For `Δ ≠ 0` the class is connected exactly when `R` is `p`-adically
separated for every prime `p` not dividing `Δ` (`TauCeti.isCycloAdjConnected_valuationOrders_iff`).
-/
theorem taylorAt_eq_zero_iff_restrict_valuationOrders_eq_zero [FaithfulSMul R B] {F : Type*}
    [Field F] [Algebra R F] [FaithfulSMul R F]
    (hS : IsCycloAdjConnected R (valuationOrders Δ a))
    (hn : n ∈ valuationOrders Δ a) (hirr : Irreducible (cyclotomic n F))
    (hζ : aeval ζ (cyclotomic n R) = 0) {x : CycloCompletion R {n | 0 < n}} :
    taylorAt (valuationOrders_subset a hn) ζ hζ x = 0 ↔
      restrict R (valuationOrders_subset a) x = 0 := by
  rw [← taylorAt_restrict (hn := hn) (hTS := valuationOrders_subset a),
    map_eq_zero_iff _ (taylorAt_injective_of_irreducible hS hn hirr hζ)]

/-- Let `Δ ≠ 1` be a unit of a nontrivial ring `R`. The Taylor expansion of `R[q]^{n > 0}` at one
root of a cyclotomic polynomial is not injective: it kills the idempotents of the classes not
containing its order. -/
theorem taylorAt_pos_not_injective_of_isUnit [Nontrivial R] (hΔ : IsUnit (Δ : R)) (h1 : Δ ≠ 1)
    (hn : 0 < n) (hζ : aeval ζ (cyclotomic n R) = 0) :
    ¬Function.Injective (taylorAt (S := {m | 0 < m}) hn ζ hζ) := by
  obtain ⟨a, hna, -⟩ := existsUnique_mem_valuationOrders (Δ := Δ) hn
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 (by omega : 1 < Δ)
  have ha : a ≠ a + 1 := fun h ↦ by simpa using congrFun h ⟨p, hp⟩
  refine fun h ↦ valuationOrdersEquiv_symm_single_ne_zero hΔ (a + 1) (h ?_)
  rw [map_zero, taylorAt_valuationOrdersEquiv_symm hΔ hna, Pi.single_eq_of_ne ha, map_zero]

/-! ### The factors over `ℤ[1/Δ]` -/

/-- **Taylor rigidity over `ℤ[1/Δ]`.** Let `n` lie in the valuation class of `a`. The Taylor
expansion of the completion of `ℤ[1/Δ][q]` at that class at any one root of `Φ_n`, in any algebra
containing `ℤ[1/Δ]`, is injective. The order `n` may be divisible by primes inverted in
`ℤ[1/Δ]`. -/
theorem taylorAt_localizationAway_injective (hn : n ∈ valuationOrders Δ a)
    [Algebra (Localization.Away (Δ : ℤ)) B] [FaithfulSMul (Localization.Away (Δ : ℤ)) B]
    (hζ : aeval ζ (cyclotomic n (Localization.Away (Δ : ℤ))) = 0) :
    Function.Injective (taylorAt hn ζ hζ) := by
  rcases eq_or_ne Δ 0 with rfl | hΔ
  · -- `ℤ[1/0]` is the zero ring.
    have : Subsingleton (Localization.Away ((0 : ℕ) : ℤ)) :=
      IsLocalization.subsingleton (M := Submonoid.powers ((0 : ℕ) : ℤ)) (Submonoid.mem_powers _)
    exact Function.injective_of_subsingleton _
  have hΔ' : (Δ : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hΔ)
  let := Localization.Away.algebraOfIsFractionRing ℚ hΔ'
  have := Localization.Away.isFractionRing ℚ hΔ'
  exact taylorAt_injective_of_irreducible
    (isCycloAdjConnected_localizationAway_valuationOrders a) hn
    (cyclotomic.irreducible_rat (valuationOrders_subset a hn)) hζ

/-- Let `n` lie in the valuation class of `a`. An element of the full completion over `ℤ[1/Δ]` has
zero Taylor expansion at a root of `Φ_n`, in any algebra containing `ℤ[1/Δ]`, exactly when it
restricts to `0` on the class of `a`. -/
theorem taylorAt_localizationAway_eq_zero_iff (hn : n ∈ valuationOrders Δ a)
    [Algebra (Localization.Away (Δ : ℤ)) B] [FaithfulSMul (Localization.Away (Δ : ℤ)) B]
    (hζ : aeval ζ (cyclotomic n (Localization.Away (Δ : ℤ))) = 0)
    {x : CycloCompletion (Localization.Away (Δ : ℤ)) {n | 0 < n}} :
    taylorAt (valuationOrders_subset a hn) ζ hζ x = 0 ↔
      restrict _ (valuationOrders_subset a) x = 0 := by
  rw [← taylorAt_restrict (hn := hn) (hTS := valuationOrders_subset a),
    map_eq_zero_iff _ (taylorAt_localizationAway_injective hn hζ)]

/-- **The factors over `ℤ[1/Δ]` are domains.** For `Δ ≠ 0`, the completion of `ℤ[1/Δ][q]` at a
valuation class is a domain. -/
instance isDomain_localizationAway_valuationOrders [NeZero Δ] (a : Δ.primeFactors → ℕ) :
    IsDomain (CycloCompletion (Localization.Away (Δ : ℤ)) (valuationOrders Δ a)) := by
  have hΔ' : (Δ : ℤ) ∈ nonZeroDivisors ℤ :=
    mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast NeZero.ne Δ)
  let := Localization.Away.algebraOfIsFractionRing ℚ hΔ'
  have := Localization.Away.isFractionRing ℚ hΔ'
  have hn := prod_pow_mem_valuationOrders a
  exact isDomain_of_isCycloAdjConnected_of_irreducible
    (isCycloAdjConnected_localizationAway_valuationOrders a) hn
    (cyclotomic.irreducible_rat (valuationOrders_subset a hn))

end TauCeti.CycloCompletion
