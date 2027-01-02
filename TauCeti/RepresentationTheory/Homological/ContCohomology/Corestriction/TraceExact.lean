/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Coinduced.Trace.ShortExact
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.AllDegrees
public import TauCeti.RepresentationTheory.Homological.ContCohomology.HomologySequence

/-!
# The image and the kernel of corestriction

Let `U` be an open subgroup of a profinite group `G` and `M` a discrete `G`-module. Corestriction
`cor : Hⁿ(U, M) ⟶ Hⁿ(G, M)` is the inverse of Shapiro's isomorphism
`Hⁿ(G, Coind_U^G M) ≅ Hⁿ(U, M)` followed by the coefficient map of the trace `Coind_U^G M → M`.
The trace is the surjection of the trace short exact sequence

```text
0 → traceKer G U M → Coind_U^G M → M → 0
```

(`TauCeti.DiscreteCoind.traceShortExact`), so its long exact sequence describes the image and
the kernel of corestriction: the sequence

```text
Hⁿ(U, M) --cor--> Hⁿ(G, M) --δ--> Hⁿ⁺¹(G, traceKer G U M)
```

is exact, and, under Shapiro's isomorphism, the kernel of corestriction is the image of
`Hⁿ(G, traceKer G U M)`. A class of `Hⁿ(G, M)` is therefore a corestriction exactly when its
connecting image vanishes. This is the first step of the proof that, for a group of strict
cohomological dimension `n`, corestriction onto the `p`-primary part of `Hⁿ` is surjective (NSW
(3.3.11)).

## Main results

* `TauCeti.ContinuousCohomology.exact_corestriction_delta`: corestriction followed by the
  connecting map of the trace short exact sequence is exact.
* `TauCeti.ContinuousCohomology.corestriction_surjective_of_subsingleton`: corestriction is
  surjective in degree `n` if `Hⁿ⁺¹(G, traceKer G U M)` vanishes.
* `TauCeti.ContinuousCohomology.corestriction_eq_zero_iff`: the classes with trivial corestriction
  are the Shapiro images of the classes of `Hⁿ(G, traceKer G U M)`.

## References

* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.6.4) and the
  proof of (3.3.11).
-/

public section

namespace TauCeti.ContinuousCohomology

open CategoryTheory TauCeti.ContCohomology

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] (U : Subgroup G) [U.FiniteIndex] (M : Type u) [AddCommGroup M]
  [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]
  (hU : IsOpen (U : Set G))

/-- **The image of corestriction is the kernel of the trace connecting map.** For an open subgroup
`U` of a profinite group `G` and a discrete `G`-module `M`, the sequence
`Hⁿ(U, M) ⟶ Hⁿ(G, M) ⟶ Hⁿ⁺¹(G, traceKer G U M)` formed by corestriction and the connecting map of
the trace short exact sequence `0 → traceKer G U M → Coind_U^G M → M → 0` is exact. -/
theorem exact_corestriction_delta (n : ℕ) :
    Function.Exact (corestriction U M hU n) ((DiscreteCoind.traceShortExact G U M hU).delta n) := by
  intro x
  rw [(DiscreteCoind.traceShortExact G U M hU).longExact_exact₃ n x]
  -- the second map of the trace short exact sequence is the trace
  have hτ : ofDiscreteModuleMap (DiscreteCoind.traceShortExact G U M hU).proj.toIntLinearMap
        (DiscreteCoind.traceShortExact G U M hU).proj_equivariant =
      ofDiscreteModuleMap (DiscreteCoind.trace G U M).toAddMonoidHom.toIntLinearMap
        fun g f => _root_.map_smul (DiscreteCoind.trace G U M) g f := by
    simp only [DiscreteCoind.traceShortExact_proj]
  rw [hτ]
  -- the coefficient map of the trace and corestriction differ by the Shapiro isomorphism
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨shapiroMap U M n z,
      ConcreteCategory.congr_hom (shapiroMap_comp_corestriction U M hU n) z⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(shapiroIso U (U.isClosed_of_isOpen hU) M n).inv y,
      (ConcreteCategory.congr_hom (corestriction_def U M hU n) y).symm⟩

/-- **Corestriction is surjective** in degree `n` if the kernel of the trace has no cohomology in
degree `n + 1`. -/
theorem corestriction_surjective_of_subsingleton (n : ℕ)
    [Subsingleton
      (continuousCohomology (n + 1) (ofDiscreteModule ℤ G (DiscreteCoind.traceKer G U M)))] :
    Function.Surjective (corestriction U M hU n) := fun x ↦
  (exact_corestriction_delta U M hU n x).1 (Subsingleton.elim _ _)

/-- **The kernel of corestriction**: a class of `Hⁿ(U, M)` has trivial corestriction exactly when
it is the Shapiro image of a class of the kernel of the trace. -/
theorem corestriction_eq_zero_iff (n : ℕ) {y : continuousCohomology n (ofDiscreteModule ℤ U M)} :
    corestriction U M hU n y = 0 ↔
      ∃ b : continuousCohomology n (ofDiscreteModule ℤ G (DiscreteCoind.traceKer G U M)),
        shapiroMap U M n ((continuousCohomologyFunctor _ _ n).map
          (ofDiscreteModuleMap (DiscreteCoind.traceShortExact G U M hU).incl.toIntLinearMap
            (DiscreteCoind.traceShortExact G U M hU).incl_equivariant) b) = y := by
  have hsh := bijective_shapiroMap U (U.isClosed_of_isOpen hU) M n
  obtain ⟨c, rfl⟩ := hsh.2 y
  have hcor : corestriction U M hU n (shapiroMap U M n c) =
      (continuousCohomologyFunctor _ _ n).map
        (ofDiscreteModuleMap (DiscreteCoind.traceShortExact G U M hU).proj.toIntLinearMap
          (DiscreteCoind.traceShortExact G U M hU).proj_equivariant) c := by
    simp only [DiscreteCoind.traceShortExact_proj]
    exact ConcreteCategory.congr_hom (shapiroMap_comp_corestriction U M hU n) c
  rw [hcor, (DiscreteCoind.traceShortExact G U M hU).longExact_exact₂ n c]
  exact ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg _ hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, hsh.1 hb⟩⟩

end TauCeti.ContinuousCohomology
