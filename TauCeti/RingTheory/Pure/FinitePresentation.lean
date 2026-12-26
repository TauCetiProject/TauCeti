/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.Pure.FinitePresentation
public import TauCeti.RingTheory.SplitAlgebra.Basic
import TauCeti.Algebra.Module.FinitePresentation
import TauCeti.LinearAlgebra.TensorProduct.Dual

/-!
# Pure maps and finitely presented modules

Let `M → N → P → 0` be an exact sequence of modules over a commutative ring `R`. This file
characterises purity of `f : M → N` (`LinearMap.IsPure`) through linear maps out of finitely
presented modules.

* *The lifting criterion*: if `f` is injective, it is pure exactly when every linear map from a
  finitely presented module to `P` lifts to `N`.
* *The splitting criterion*: if `P` is finitely presented, `f` is pure exactly when it is a split
  injection, that is, when it has a linear left inverse.
* *Algebras*: for an `R`-algebra `S` that is finitely presented as an `R`-module, the structure map
  `R → S` is pure exactly when `S` is split over `R` (`TauCeti.SplitAlgebra`: some `R`-linear form
  on `S` takes `1` to `1`), and exactly when `S` is a generator of the category of `R`-modules
  (`TauCeti.Module.IsGenerator`).

## Main results

* `LinearMap.IsPure.exists_comp_eq`, `LinearMap.isPure_iff_forall_exists_comp_eq`: the lifting
  criterion.
* `LinearMap.isPure_iff_exists_retraction`, `LinearMap.isPure_iff_exists_section`: for a
  finitely presented cokernel, purity of `f` means that `f` has a linear left inverse, or for
  injective `f`, that `N → P` has a linear right inverse.
* `TauCeti.splitAlgebra_iff_isPure_of_finitePresentation`,
  `RingHom.isPure_algebraMap_iff_isGenerator`: the retraction and generator criteria for algebras
  that are finitely presented modules.

## Implementation notes

The forward directions are the classical case `(R, R)` of the corresponding results on almost pure
maps. The converse of the lifting criterion goes through the equational form of purity: under
`Rᵏ ⊗ X ≃ (Dual Rᵏ →ₗ X)` (`TauCeti.tensorEquivDualHom`), for a finite presentation
`Rᵐ → Rⁿ → Q → 0`, an element of `Rⁿ ⊗ X` vanishes in `Q ⊗ X` exactly when the corresponding map
`Dual Rⁿ → X` extends along the dual map `Dual Rⁿ → Dual Rᵐ`. Such extension problems with values
in `M` that are solvable in `N` become solvable in `M` once maps from the finitely presented
cokernel of the dual map lift to `N`.

## References

* Y. André, *La conjecture du facteur direct*, Publ. Math. IHÉS 127 (2018), Annexe A,
  Lemmes A.1.1 and A.2.1.
* H. Matsumura, *Commutative ring theory*, Appendix to §7 (pure submodules).
* The Stacks Project, Section *Universally injective module maps*.
-/

public section

open TensorProduct Module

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
  refine ⟨fun h Q _ _ _ φ ↦ h.exists_comp_eq hfg hg φ, fun H ↦ ?_⟩
  rw [isPure_iff_forall_finitePresentation]
  intro T _ _ _
  obtain ⟨n, m, π, b, hπ, hbπ⟩ := Module.FinitePresentation.exists_fin' R T
  rw [injective_iff_map_eq_zero]
  intro w hw
  obtain ⟨w, rfl⟩ := rTensor_surjective M hπ w
  rw [lTensor_rTensor_comm] at hw
  obtain ⟨v, hv⟩ := (rTensor_exact N hbπ hπ _).mp hw
  -- Through `Rᵏ ⊗ X ≃ (Dual Rᵏ →ₗ X)`, `w` and `v` become maps `χ : Dual Rⁿ → M` and
  -- `ψ : Dual Rᵐ → N` with `f ∘ χ = ψ ∘ a`, where `a` is the dual map of `b`.
  set a := b.dualMap
  set χ := TauCeti.tensorEquivDualHom R _ M w
  set ψ := TauCeti.tensorEquivDualHom R _ N v
  have h : f ∘ₗ χ = ψ ∘ₗ a := by
    rw [← TauCeti.tensorEquivDualHom_lTensor, ← hv, TauCeti.tensorEquivDualHom_rTensor]
  -- The map `g ∘ ψ` kills the range of `a`, so it descends to the finitely presented cokernel of
  -- `a`, and the descended map lifts to some `ψ'` with values in `N`.
  have ha : range a ≤ ker (g ∘ₗ ψ) := by
    rw [range_le_ker_iff, comp_assoc, ← h, ← comp_assoc, hfg.linearMap_comp_eq_zero, zero_comp]
  have : Module.FinitePresentation R (Dual R (Fin m → R)) :=
    Module.finitePresentation_of_projective R _
  have : Module.FinitePresentation R (Dual R (Fin m → R) ⧸ range a) :=
    Module.FinitePresentation.quotient (Submodule.fg_range a)
  obtain ⟨ψ', hψ'⟩ := H _ ((range a).liftQ _ ha)
  -- Then `ψ - ψ' ∘ mkQ` takes values in `M` and extends `χ` along `a`.
  have hr (x : Dual R (Fin m → R)) : (ψ - ψ' ∘ₗ (range a).mkQ) x ∈ range f := (hfg _).mp <| by
    simp [← comp_apply g ψ', hψ']
  set θ := (ψ - ψ' ∘ₗ (range a).mkQ).codRestrictOfInjective f hf hr
  have hθ : θ ∘ₗ a = χ := by
    ext x
    apply hf
    simpa [θ, (Submodule.Quotient.mk_eq_zero _).mpr (mem_range_self a x)] using
      (LinearMap.congr_fun h x).symm
  -- So `w` comes from `Rᵐ ⊗ M`, and its image in `T ⊗ M` vanishes.
  obtain ⟨u, hu⟩ := (TauCeti.tensorEquivDualHom R (Fin m → R) M).surjective θ
  obtain rfl : b.rTensor M u = w := (TauCeti.tensorEquivDualHom R _ M).injective <| by
    rw [TauCeti.tensorEquivDualHom_rTensor, hu, hθ]
  exact (rTensor_exact M hbπ hπ).apply_apply_eq_zero u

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

namespace TauCeti

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FinitePresentation R S]

/-- An `R`-algebra `S` that is finitely presented as an `R`-module is split over `R`, that is,
`R → S` has an `R`-linear retraction, if and only if its structure map is pure. -/
theorem splitAlgebra_iff_isPure_of_finitePresentation :
    SplitAlgebra R S ↔ (algebraMap R S).IsPure := by
  refine ⟨SplitAlgebra.isPure_algebraMap, fun h ↦ ?_⟩
  have : Module.FinitePresentation R (S ⧸ LinearMap.range (Algebra.linearMap R S)) :=
    Module.FinitePresentation.quotient (Submodule.fg_range _)
  obtain ⟨ρ, hρ⟩ := (LinearMap.isPure_iff_exists_retraction (LinearMap.exact_map_mkQ_range _)
    (Submodule.mkQ_surjective _)).mp (RingHom.isPure_algebraMap_iff.mp h)
  exact SplitAlgebra.of_map_one ρ (by simpa using LinearMap.congr_fun hρ 1)

end TauCeti

namespace RingHom

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.FinitePresentation R S]

/-- **The generator criterion.** For an `R`-algebra `S` that is finitely presented as an
`R`-module, the structure map `R → S` is pure if and only if `S` is a generator of the category of
`R`-modules: finitely many linear forms `φᵢ` on `S` and elements `sᵢ` satisfy `∑ᵢ φᵢ(sᵢ) = 1`. -/
theorem isPure_algebraMap_iff_isGenerator :
    (algebraMap R S).IsPure ↔ TauCeti.Module.IsGenerator R S := by
  rw [← TauCeti.splitAlgebra_iff_isPure_of_finitePresentation, TauCeti.isGenerator_iff_splitAlgebra]

end RingHom
