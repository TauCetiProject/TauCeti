/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Pure.Basic
import TauCeti.RingTheory.Almost.Pure.FinitePresentation

/-!
# Pure maps and finitely presented modules

Let `M → N → P → 0` be an exact sequence of modules over a commutative ring `R`. This file
characterises purity of `f : M → N` (`LinearMap.IsPure`) through linear maps out of finitely
presented modules.

* *The lifting criterion*: if `f` is injective, it is pure exactly when every linear map from a
  finitely presented module to `P` lifts to `N`.
* *The splitting criterion*: if `P` is finitely presented, `f` is pure exactly when it is a split
  injection, that is, when it has a linear left inverse.

The consequences for algebras that are finitely presented as modules are in
`TauCeti.RingTheory.SplitAlgebra.FinitePresentation`.

## Main results

* `LinearMap.IsPure.exists_comp_eq`, `LinearMap.isPure_iff_forall_exists_comp_eq`: the lifting
  criterion.
* `LinearMap.isPure_iff_exists_retraction`, `LinearMap.isPure_iff_exists_section`: for a
  finitely presented cokernel, purity of `f` means that `f` has a linear left inverse, or for
  injective `f`, that `N → P` has a linear right inverse.

## Implementation notes

All results are the classical case `(R, R)` of the corresponding results on almost pure maps in
`TauCeti.RingTheory.Almost.Pure.FinitePresentation`.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A,
  Lemmes A.1.1 and A.2.1.
* H. Matsumura, *Commutative ring theory*, Appendix to §7 (pure submodules).
* The Stacks Project, Section *Universally injective module maps*.
-/

public section

universe u

namespace LinearMap

variable {R : Type u} [CommRing R] {M N P : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

/-- **Lifting along a pure map.** Let `M → N → P → 0` be exact with `M → N` pure. Then every linear
map from a finitely presented module to `P` lifts to `N`. -/
theorem IsPure.exists_comp_eq (hf : f.IsPure) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) {Q : Type*} [AddCommGroup Q] [Module R Q]
    [Module.FinitePresentation R Q] (φ : Q →ₗ[R] P) : ∃ ψ : Q →ₗ[R] N, g ∘ₗ ψ = φ := by
  simpa using (TauCeti.Almost.BasicSetup.isAlmostPure_classical_iff.mpr hf).exists_comp_eq_smul
    hfg hg φ (ε := 1) (by simp)

/-- **The lifting criterion.** Let `0 → M → N → P → 0` be exact. Then `M → N` is pure if and only
if every linear map from a finitely presented module to `P` lifts to `N`. -/
theorem isPure_iff_forall_exists_comp_eq (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    f.IsPure ↔ ∀ (Q : Type u) [AddCommGroup Q] [Module R Q] [Module.FinitePresentation R Q]
      (φ : Q →ₗ[R] P), ∃ ψ : Q →ₗ[R] N, g ∘ₗ ψ = φ := by
  rw [← TauCeti.Almost.BasicSetup.isAlmostPure_classical_iff,
    TauCeti.Almost.BasicSetup.isAlmostPure_iff_forall_exists_comp_eq_smul hf hfg hg]
  exact ⟨fun h Q _ _ _ φ ↦ by simpa using h 1 (by simp) Q φ, fun h ε _ Q _ _ _ φ ↦ h Q (ε • φ)⟩

section Splitting

variable [Module.FinitePresentation R P]

/-- **Pure maps with finitely presented cokernel split.** Let `M → N → P → 0` be exact with `P`
finitely presented. Then `M → N` is pure if and only if it has a linear left inverse. -/
theorem isPure_iff_exists_retraction (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    f.IsPure ↔ ∃ r : N →ₗ[R] M, r ∘ₗ f = LinearMap.id := by
  refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ ↦ isPure_of_comp_eq_id hr⟩
  simpa using (TauCeti.Almost.BasicSetup.isAlmostPure_iff_forall_exists_retraction hfg hg).mp
    (TauCeti.Almost.BasicSetup.isAlmostPure_classical_iff.mpr h) 1 (by simp)

/-- Let `0 → M → N → P → 0` be exact with `P` finitely presented. Then `M → N` is pure if and only
if `N → P` has a linear right inverse. -/
theorem isPure_iff_exists_section (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) : f.IsPure ↔ ∃ s : P →ₗ[R] N, g ∘ₗ s = LinearMap.id := by
  rw [← TauCeti.Almost.BasicSetup.isAlmostPure_classical_iff,
    TauCeti.Almost.BasicSetup.isAlmostPure_iff_forall_exists_section hf hfg hg]
  refine ⟨fun h ↦ by simpa using h 1 (by simp), fun ⟨s, hs⟩ ε _ ↦ ?_⟩
  exact ⟨ε • s, by rw [comp_smul, hs]⟩

end Splitting

end LinearMap
