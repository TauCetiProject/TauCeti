/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Comaximal
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.AdicCompletion.Noetherian
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Component
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Injective

/-!
# Connected sets of orders, Taylor expansions and domains

Habiro showed that for a set of orders `S` connected over `R`, under further hypotheses on `R`, the
Taylor expansion of `R[q]^S` at a root of a single `Φ_n`, `n ∈ S`, is injective, and that `R[q]^S`
is then a domain. If `Φ_n` is irreducible over a field containing `R` and `0 ∉ S`, both statements
are equivalences: if the expansion is injective, then `R[q]^S` embeds in `R[q]^{n}`, which is a
domain, and if `R[q]^S` is a domain, then `S` is connected
(`TauCeti.CycloCompletion.isCycloAdjConnected_of_isDomain`).

Over `ℤ` all `Φ_n`, `n > 0`, are irreducible, so for `0 ∉ S` the ring `ℤ[q]^S` is a domain exactly
when `S` is connected. For every set `S` of positive orders, the decomposition of `ℤ[q]^S` along the
comaximal classes of `S` (`TauCeti.CycloCompletion.comaximalComponentEquiv`) is therefore a
decomposition into domains.

## Main results

* `TauCeti.CycloCompletion.isDomain_iff_isCycloAdjConnected`,
  `TauCeti.CycloCompletion.taylorAt_injective_iff_isCycloAdjConnected`: if some `Φ_n`, `n ∈ S`, is
  irreducible over a field containing `R`, then being a domain, and injectivity of the expansion at
  a root of `Φ_n`, are each equivalent to connectedness of `S`.
* `TauCeti.CycloCompletion.isDomain_int_iff_isCycloAdjConnected`: the case `R = ℤ`.
* `TauCeti.CycloCompletion.isDomain_int_cycloComaximalClass`: over `ℤ`, the completion at the
  comaximal class of a positive order is a domain.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, Theorem 5.2 and Corollary 5.1, p. 1138, for the implications from
  connectedness.
-/

public section

open Polynomial

namespace TauCeti.CycloCompletion

variable {R : Type*} [CommRing R] {S : Set ℕ} {n : ℕ}

/-- Let `0 ∉ S`, and suppose that some `Φ_n`, `n ∈ S`, is irreducible over a field containing `R`.
Then `R[q]^S` is a domain exactly when the set of orders `S` is connected. -/
theorem isDomain_iff_isCycloAdjConnected (h0 : 0 ∉ S) (hn : n ∈ S) {F : Type*} [Field F]
    [Algebra R F] [FaithfulSMul R F] (hirr : Irreducible (cyclotomic n F)) :
    IsDomain (CycloCompletion R S) ↔ IsCycloAdjConnected R S :=
  ⟨fun _ ↦ isCycloAdjConnected_of_isDomain h0,
    fun hS ↦ isDomain_of_isCycloAdjConnected_of_irreducible hS hn hirr⟩

/-- Let `0 ∉ S`, and let `n ∈ S` be such that `Φ_n` is irreducible over a field containing `R`. The
Taylor expansion of `R[q]^S` at a root of `Φ_n` in an algebra containing `R` is injective exactly
when the set of orders `S` is connected. -/
theorem taylorAt_injective_iff_isCycloAdjConnected (h0 : 0 ∉ S) (hn : n ∈ S) {F : Type*} [Field F]
    [Algebra R F] [FaithfulSMul R F] (hirr : Irreducible (cyclotomic n F)) {B : Type*} [CommRing B]
    [Algebra R B] [FaithfulSMul R B] {ζ : B} (hζ : aeval ζ (cyclotomic n R) = 0) :
    Function.Injective (taylorAt hn ζ hζ) ↔ IsCycloAdjConnected R S := by
  refine ⟨fun h ↦ (isDomain_iff_isCycloAdjConnected h0 hn hirr).1 ?_,
    fun hS ↦ taylorAt_injective_of_irreducible hS hn hirr hζ⟩
  -- The expansion factors through the restriction to `{n}`, whose target is a domain.
  have := isDomain_of_isCycloAdjConnected_of_irreducible (R := R)
    (Relation.isChainConnectedOn_singleton n) (Set.mem_singleton n) hirr
  refine Function.Injective.isDomain (restrict R (Set.singleton_subset_iff.2 hn)) fun x y hxy ↦
    h ?_
  rw [← taylorAt_restrict (Set.singleton_subset_iff.2 hn) (Set.mem_singleton n), hxy,
    taylorAt_restrict]

/-- For `0 ∉ S`, the completion `ℤ[q]^S` is a domain exactly when the set of orders `S` is
connected. -/
theorem isDomain_int_iff_isCycloAdjConnected (h0 : 0 ∉ S) :
    IsDomain (CycloCompletion ℤ S) ↔ IsCycloAdjConnected ℤ S := by
  refine ⟨fun _ ↦ isCycloAdjConnected_of_isDomain h0, fun hS ↦ ?_⟩
  obtain ⟨n, hn⟩ := hS.nonempty
  exact isDomain_int_of_isCycloAdjConnected hS hn (Nat.pos_of_ne_zero fun h ↦ h0 (h ▸ hn))

/-- Over `ℤ`, the completion at a comaximal class with a positive order is a domain. -/
theorem isDomain_int_cycloComaximalClass {c : Quotient (cycloComaximalSetoid ℤ S)}
    (hn : n ∈ cycloComaximalClass ℤ S c) (hn0 : 0 < n) :
    IsDomain (CycloCompletion ℤ (cycloComaximalClass ℤ S c)) :=
  isDomain_int_of_isCycloAdjConnected (isCycloAdjConnected_cycloComaximalClass
    (fun _ hp _ ↦ hp.isHausdorff_int_span_singleton) c) hn hn0

end TauCeti.CycloCompletion
