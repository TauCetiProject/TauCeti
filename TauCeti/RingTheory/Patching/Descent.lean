/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.BeauvilleLaszlo
import TauCeti.RingTheory.FormalGlueing.Detection

/-!
# Descent of finite projectivity along a glueing pair

Let `R → R'` be a map of commutative rings and `f ∈ R`, write `f'` for the image of `f` in `R'`
and `R_f` for a localization of `R` away from `f`. This file shows that, for a glueing pair
`(R → R', f)` (`TauCeti.GlueingPair`), an arbitrary `R`-module `M` is finite projective if and
only if `R' ⊗[R] M` and `R_f ⊗[R] M` are finite projective over `R'` and `R_f` (Stacks,
Lemma 15.92.19). No noetherian hypothesis and no flatness of `R → R'` is needed, so this applies
to the `f`-adic completion of any ring in which `f` is a nonzerodivisor.

The Beauville–Laszlo theorem (`TauCeti.GlueingPair.bijective_compareLeft`) glues finite
projective pieces over `R'` and `R_f` to the module of sections of their patching datum, which is
finite projective over `R` (`TauCeti.GlueingPair.projective_sections`). The converse direction
proved here starts from an arbitrary `R`-module `M`, not assumed glueable, whose canonical datum
`Can M = (R' ⊗[R] M, R_f ⊗[R] M, can)` has finite projective pieces: then the unit
`M → sections (Can M)` is bijective, so `M` is finite projective and recovered from its canonical
datum.

The argument needs only that `R → R'` induces isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for all `n`,
before the Beauville–Laszlo theorem is applied. Then:

* extension of scalars to `R'` does not change an `f`-power torsion module `X`: `x ↦ 1 ⊗ x` is a
  bijection `X → R' ⊗[R] X` (`TauCeti.tensorProduct_mk_bijective_of_isTorsion'`);
* hence a module `X` with `R' ⊗[R] X = 0` and `R_f ⊗[R] X = 0` vanishes, since the second
  condition says that `X` is `f`-power torsion
  (`TauCeti.subsingleton_of_baseChange_and_localized_of_quotientMap_bijective`);
* hence a linear map `g : M → N` to a flat module is bijective as soon as its two scalar
  extensions are, since these vanishing conditions hold for its cokernel and, `N` being flat,
  for its kernel (`LinearMap.bijective_of_baseChange_and_localized_of_quotientMap_bijective`).

These two detection steps live in `TauCeti.RingTheory.FormalGlueing.Detection`, beside their
flat-base-change versions.

The unit `M → sections (Can M)` has bijective scalar extensions by the Beauville–Laszlo theorem,
and its target is finite projective when the two pieces are.

## Main results

* `TauCeti.GlueingPair.bijective_canUnit_of_finite_projective_baseChange`: for a glueing pair, a
  module with finite projective extensions to `R'` and `R_f` is recovered from its canonical datum.
* `TauCeti.GlueingPair.finite_and_projective_iff`: for a glueing pair, a module is finite
  projective if and only if its extensions to `R'` and `R_f` are (Stacks, Lemma 15.92.19).

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), Lemma 15.92.19.
-/

public section

open TensorProduct

namespace TauCeti

section GlueingPair

universe u

variable {R R' R₂ : Type u} [CommRing R] [CommRing R'] [CommRing R₂] [Algebra R R']
  [Algebra R R₂] {f : R} [IsLocalization.Away f R₂] (h : GlueingPair R' f)
  (M : Type u) [AddCommGroup M] [Module R M]
include h

variable (R₂)

/-- **Finite projective modules are recovered from their canonical data.** For a glueing pair
`(R → R', f)` and an `R`-module `M` whose extensions of scalars to `R'` and `R_f` are finite
projective, the unit `M → sections (Can M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is bijective. In particular
`M` is glueable (`TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`). -/
theorem GlueingPair.bijective_canUnit_of_finite_projective_baseChange (L : Type u)
    [CommRing L] [Algebra R L] [Algebra R' L] [Algebra R₂ L] [IsScalarTower R R' L]
    [IsScalarTower R R₂ L]
    [IsLocalization.Away (algebraMap R R' f) L]
    [Module.Finite R' (R' ⊗[R] M)] [Module.Projective R' (R' ⊗[R] M)]
    [Module.Finite R₂ (R₂ ⊗[R] M)] [Module.Projective R₂ (R₂ ⊗[R] M)] :
    Function.Bijective (PatchingData.canUnit R R' R₂ L M) := by
  have := h.projective_sections (PatchingData.can R R' R₂ L M)
  refine LinearMap.bijective_of_baseChange_and_localized_of_quotientMap_bijective (R₂ := R₂)
    (N := (PatchingData.can R R' R₂ L M).sections)
    (PatchingData.canUnit R R' R₂ L M) h.quotientMap_bijective ?_ ?_
  · rw [← (h.bijective_compareLeft _).of_comp_iff', ← LinearMap.coe_comp,
      PatchingData.compareLeft_can_comp_baseChange_canUnit]
    exact Function.bijective_id
  · rw [← ((PatchingData.can R R' R₂ L M).bijective_compareRight f).of_comp_iff',
      ← LinearMap.coe_comp, PatchingData.compareRight_can_comp_baseChange_canUnit]
    exact Function.bijective_id

/-- **Finite projectivity descends along a glueing pair** (Stacks, Lemma 15.92.19). For a glueing
pair `(R → R', f)`, an arbitrary `R`-module `M` is finite projective if and only if `R' ⊗[R] M`
is finite projective over `R'` and `R_f ⊗[R] M` is finite projective over `R_f`. -/
theorem GlueingPair.finite_and_projective_iff :
    Module.Finite R M ∧ Module.Projective R M ↔
      (Module.Finite R' (R' ⊗[R] M) ∧ Module.Projective R' (R' ⊗[R] M)) ∧
        (Module.Finite R₂ (R₂ ⊗[R] M) ∧ Module.Projective R₂ (R₂ ⊗[R] M)) := by
  refine ⟨fun ⟨_, _⟩ ↦ ⟨⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩,
    fun ⟨⟨_, _⟩, _, _⟩ ↦ ?_⟩
  obtain ⟨L, _, _, _, _, _, _, _, -⟩ := h.exists_exactSquare R₂
  let e := LinearEquiv.ofBijective _
    (h.bijective_canUnit_of_finite_projective_baseChange R₂ M L)
  have := h.finite_sections (PatchingData.can R R' R₂ L M)
  have := h.projective_sections (PatchingData.can R R' R₂ L M)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

end GlueingPair

end TauCeti
