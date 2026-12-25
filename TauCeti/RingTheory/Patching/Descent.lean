/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.BeauvilleLaszlo
import TauCeti.RingTheory.FormalGlueing.Torsion
import Mathlib.RingTheory.Flat.Equalizer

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
  condition says that `X` is `f`-power torsion;
* hence a linear map `g : M → N` to a flat module is bijective as soon as its two scalar
  extensions are, since these vanishing conditions hold for its cokernel and, `N` being flat,
  for its kernel.

The unit `M → sections (Can M)` has bijective scalar extensions by the Beauville–Laszlo theorem,
and its target is finite projective when the two pieces are.

## Main results

* `TauCeti.subsingleton_of_subsingleton_tensorProduct`: a module whose extensions to `R'` and
  `R_f` vanish is zero.
* `TauCeti.bijective_of_bijective_baseChange`: a linear map to a flat module is bijective as soon
  as its extensions to `R'` and `R_f` are.
* `TauCeti.GlueingPair.bijective_canUnit_of_finite_projective`: for a glueing pair, a module with
  finite projective extensions to `R'` and `R_f` is recovered from its canonical datum.
* `TauCeti.GlueingPair.finite_and_projective_iff`: for a glueing pair, a module is finite
  projective if and only if its extensions to `R'` and `R_f` are (Stacks, Lemma 15.92.19).

## References

* [The Stacks Project, Section 15.92](https://stacks.math.columbia.edu/tag/0BNI), Lemma 15.92.19.
-/

public section

open TensorProduct

namespace TauCeti

section Torsion

variable {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R'] {f : R}
  {X : Type*} [AddCommGroup X] [Module R X]

variable (hq : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
  ((Ideal.span {f ^ n}).map (algebraMap R R')) (algebraMap R R') Ideal.le_comap_map))
include hq

variable {R₂ : Type*} [CommRing R₂] [Algebra R R₂] [IsLocalization.Away f R₂]

/-- If `R → R'` induces isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for every `n`, for instance for a
glueing pair, then a module whose extensions of scalars to `R'` and to `R_f` vanish is zero. -/
theorem subsingleton_of_subsingleton_tensorProduct (h' : Subsingleton (R' ⊗[R] X))
    (h₂ : Subsingleton (R₂ ⊗[R] X)) : Subsingleton X := by
  have hX : Module.IsTorsion' X (Submonoid.powers f) := fun x ↦ by
    have h0 : TensorProduct.mk R R₂ X 1 x = TensorProduct.mk R R₂ X 1 0 := Subsingleton.elim _ _
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) h0
    exact ⟨c, by simpa using hc⟩
  exact ⟨fun x y ↦ (tensorProduct_mk_bijective_of_isTorsion' hq hX).1 (Subsingleton.elim _ _)⟩

/-- If `R → R'` induces isomorphisms `R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for every `n`, for instance for a
glueing pair, then an `R`-linear map `g : M → N` to a flat module is bijective as soon as its
extensions of scalars `R' ⊗[R] M → R' ⊗[R] N` and `R_f ⊗[R] M → R_f ⊗[R] N` are. -/
theorem bijective_of_bijective_baseChange {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Flat R N] (g : M →ₗ[R] N)
    (h' : Function.Bijective (g.baseChange R')) (h₂ : Function.Bijective (g.baseChange R₂)) :
    Function.Bijective g := by
  rw [LinearMap.baseChange_eq_lTensor] at h' h₂
  -- By right exactness, both extensions of the cokernel of `g` vanish.
  have hs : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, ← Submodule.Quotient.subsingleton_iff]
    refine subsingleton_of_subsingleton_tensorProduct hq (R₂ := R₂) ?_ ?_ <;>
    · rw [← (lTensor.equiv _ (LinearMap.exact_map_mkQ_range g)
          (Submodule.mkQ_surjective _)).toEquiv.subsingleton_congr,
        Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
      first | exact h'.2 | exact h₂.2
  -- Since `N` is flat, both extensions of the kernel of `g` inject into those of `M`, where
  -- they are killed by the injective extensions of `g`.
  refine ⟨?_, hs⟩
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  refine subsingleton_of_subsingleton_tensorProduct hq (R₂ := R₂) ?_ ?_ <;>
  · refine subsingleton_of_forall_eq 0 fun y ↦ LinearMap.lTensor_injective_of_exact_of_flat g hs _
      Subtype.val_injective (LinearMap.exact_subtype_ker_map g) _ ?_
    refine (show Function.Injective (g.lTensor _) by first | exact h'.1 | exact h₂.1) ?_
    rw [← LinearMap.lTensor_comp_apply, LinearMap.comp_ker_subtype, LinearMap.lTensor_zero,
      LinearMap.zero_apply, map_zero, map_zero]

end Torsion

section GlueingPair

universe u

variable {R R' R₂ : Type u} [CommRing R] [CommRing R'] [CommRing R₂] [Algebra R R']
  [Algebra R R₂] {f : R} [IsLocalization.Away f R₂] (h : GlueingPair R' f)
  (M : Type u) [AddCommGroup M] [Module R M]
include h

/-- **Finite projective modules are recovered from their canonical data.** For a glueing pair
`(R → R', f)` and an `R`-module `M` whose extensions of scalars to `R'` and `R_f` are finite
projective, the unit `M → sections (Can M)`, `m ↦ (1 ⊗ m, 1 ⊗ m)`, is bijective. In particular
`M` is glueable (`TauCeti.ExactSquare.isGlueable_iff_bijective_canUnit`). -/
theorem GlueingPair.bijective_canUnit_of_finite_projective (L : Type u) [CommRing L]
    [Algebra R L] [Algebra R' L] [Algebra R₂ L] [IsScalarTower R R' L] [IsScalarTower R R₂ L]
    [IsLocalization.Away (algebraMap R R' f) L]
    [Module.Finite R' (R' ⊗[R] M)] [Module.Projective R' (R' ⊗[R] M)]
    [Module.Finite R₂ (R₂ ⊗[R] M)] [Module.Projective R₂ (R₂ ⊗[R] M)] :
    Function.Bijective (PatchingData.canUnit R R' R₂ L M) := by
  have := h.projective_sections (PatchingData.can R R' R₂ L M)
  refine bijective_of_bijective_baseChange h.quotientMap_bijective (R₂ := R₂)
    (N := (PatchingData.can R R' R₂ L M).sections)
    (PatchingData.canUnit R R' R₂ L M) ?_ ?_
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
  let e := LinearEquiv.ofBijective _ (h.bijective_canUnit_of_finite_projective (R₂ := R₂) M L)
  have := h.finite_sections (PatchingData.can R R' R₂ L M)
  have := h.projective_sections (PatchingData.can R R' R₂ L M)
  exact ⟨Module.Finite.equiv e.symm, Module.Projective.of_equiv e.symm⟩

end GlueingPair

end TauCeti
