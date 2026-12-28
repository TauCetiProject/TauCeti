/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Domain
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Injective
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective

/-!
# Connected sets of orders, Taylor expansions and domains

Habiro showed that for a set of orders `S` connected over `R`, under further hypotheses on `R`, the
Taylor expansion of `R[q]^S` at a root of a single `Φ_n`, `n ∈ S`, is injective, and that `R[q]^S`
is then a domain. If `R[q]^{n}` is a domain with injective expansion and `0 ∉ S`, both statements
are equivalences: if the expansion of `R[q]^S` is injective, then `R[q]^S` embeds in `R[q]^{n}`, and
if `R[q]^S` is a domain, then `S` is connected
(`TauCeti.CycloCompletion.isCycloAdjConnected_of_isDomain`). The assumptions on the single order `n`
hold if `Φ_n` is irreducible over a field containing `R`
(`TauCeti.CycloCompletion.taylorAt_injective_of_irreducible`), and for `n > 0` if `R` is a domain
separated at the primes dividing `n` (`TauCeti.CycloCompletion.taylorAt_injective`).

Over `ℤ` all `Φ_n`, `n > 0`, are irreducible, so for `0 ∉ S` the ring `ℤ[q]^S` is a domain exactly
when `S` is connected. For every set `S` of positive orders, the decomposition of `ℤ[q]^S` along the
comaximal classes of `S` (`TauCeti.CycloCompletion.comaximalComponentEquiv`) is therefore a
decomposition into domains.

## Main results

* `TauCeti.CycloCompletion.isDomain_iff_isCycloAdjConnected`,
  `TauCeti.CycloCompletion.taylorAt_injective_iff_isCycloAdjConnected`: if `0 ∉ S` and
  `R[q]^{n}` is a domain for some `n ∈ S`, then being a domain, and injectivity of the expansion at
  a root of `Φ_n` if it is injective on `R[q]^{n}`, are each equivalent to connectedness of `S`.
* `TauCeti.CycloCompletion.isDomain_int_iff_isCycloAdjConnected`: for `0 ∉ S`, the case `R = ℤ`.
* `TauCeti.CycloCompletion.isDomain_cycloComaximalClass`,
  `TauCeti.CycloCompletion.isDomain_int_cycloComaximalClass`: if `R` is separated at every prime
  that is not a unit, the completion at the comaximal class of an order `n` is a domain if
  `R[q]^{n}` is; over `ℤ`, this holds for the class of any positive order.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 5.2 and Corollary 5.1, p. 1138, for the implications from
  connectedness.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ}

/-- Let `0 ∉ S`, and suppose that `R[q]^{n}` is a domain for some `n ∈ S`, for instance that `Φ_n`
is irreducible over a field containing `R`. Then `R[q]^S` is a domain exactly when the set of orders
`S` is connected. -/
theorem isDomain_iff_isCycloAdjConnected (h0 : 0 ∉ S) (hn : n ∈ S)
    [IsDomain (CycloCompletion R {n})] :
    IsDomain (CycloCompletion R S) ↔ IsCycloAdjConnected R S :=
  ⟨fun _ ↦ isCycloAdjConnected_of_isDomain h0, fun hS ↦
    (restrict_injective_of_isCycloAdjConnected hS (Set.singleton_nonempty n)
      (Set.singleton_subset_iff.2 hn)).isDomain _⟩

/-- Let `0 ∉ S`, and let `n ∈ S` be such that `R[q]^{n}` is a domain whose Taylor expansion at a
root `ζ` of `Φ_n` is injective, for instance such that `Φ_n` is irreducible over a field containing
`R`, with `ζ` in an algebra containing `R`. The Taylor expansion of `R[q]^S` at `ζ` is injective
exactly when the set of orders `S` is connected. -/
theorem taylorAt_injective_iff_isCycloAdjConnected (h0 : 0 ∉ S) (hn : n ∈ S)
    [IsDomain (CycloCompletion R {n})] {B : Type*} [CommRing B] [Algebra R B] {ζ : B}
    (hζ : aeval ζ (cyclotomic n R) = 0)
    (hinj : Function.Injective (taylorAt (Set.mem_singleton n) ζ hζ)) :
    Function.Injective (taylorAt hn ζ hζ) ↔ IsCycloAdjConnected R S := by
  have hnS : {n} ⊆ S := Set.singleton_subset_iff.2 hn
  -- The expansion factors through the restriction to `{n}`, whose target is a domain.
  refine ⟨fun h ↦ (isDomain_iff_isCycloAdjConnected h0 hn).1 <|
    Function.Injective.isDomain (restrict R hnS) fun x y hxy ↦ h ?_, fun hS x y hxy ↦
    restrict_injective_of_isCycloAdjConnected hS (Set.singleton_nonempty n) hnS (hinj ?_)⟩
  · rw [← taylorAt_restrict hnS (Set.mem_singleton n), hxy, taylorAt_restrict]
  · rwa [taylorAt_restrict, taylorAt_restrict]

/-- For `0 ∉ S`, the completion `ℤ[q]^S` is a domain exactly when the set of orders `S` is
connected. -/
theorem isDomain_int_iff_isCycloAdjConnected (h0 : 0 ∉ S) :
    IsDomain (CycloCompletion ℤ S) ↔ IsCycloAdjConnected ℤ S := by
  refine ⟨fun _ ↦ isCycloAdjConnected_of_isDomain h0, fun hS ↦ ?_⟩
  obtain ⟨n, hn⟩ := hS.nonempty
  exact isDomain_int_of_isCycloAdjConnected hS hn (Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hn))

/-- Let `R` be `p`-adically separated for every prime `p` that is not a unit of `R`, for instance a
Noetherian domain. The completion at the comaximal class of an order `n` is a domain if `R[q]^{n}`
is, for instance if `Φ_n` is irreducible over a field containing `R`. -/
theorem isDomain_cycloComaximalClass
    (hR : ∀ p : ℕ, p.Prime → ¬IsUnit (p : R) → IsHausdorff (Ideal.span {(p : R)}) R)
    {c : Quotient (cycloComaximalSetoid R S)} (hn : n ∈ cycloComaximalClass R S c)
    [IsDomain (CycloCompletion R {n})] : IsDomain (CycloCompletion R (cycloComaximalClass R S c)) :=
  (restrict_injective_of_isCycloAdjConnected (isCycloAdjConnected_cycloComaximalClass hR c)
    (Set.singleton_nonempty n) (Set.singleton_subset_iff.2 hn)).isDomain _

/-- Over `ℤ`, the completion at a comaximal class with a positive order is a domain. -/
theorem isDomain_int_cycloComaximalClass {c : Quotient (cycloComaximalSetoid ℤ S)}
    (hn : n ∈ cycloComaximalClass ℤ S c) (hn0 : 0 < n) :
    IsDomain (CycloCompletion ℤ (cycloComaximalClass ℤ S c)) :=
  have := isDomain_int_of_isCycloAdjConnected (Relation.isChainConnectedOn_singleton n)
    (Set.mem_singleton n) hn0
  isDomain_cycloComaximalClass (fun _ hp _ ↦ hp.isHausdorff_int_span_singleton) hn

end TauCeti.CycloCompletion
