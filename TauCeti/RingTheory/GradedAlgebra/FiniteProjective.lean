/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Module.Projective
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Finite projectivity of a graded component from a partition of unity

Let `A` be a commutative `R`-algebra graded by an additive group `G`. A grading is a family of
submodules `𝒜 g` of `A` whose products add their degrees. Suppose that `algebraMap R A` is
injective and that every element of degree zero is in its image. Let finitely many elements `e j`
of degree `g` and `f j` of degree `-g` satisfy `∑ j, f j * e j = 1`. Then the degree-`g` component
is a finite projective `R`-module. The map `x ↦ (f j * x)_j` is a split injection into a finite
free module, and `(a j)_j ↦ ∑ j, a j • e j` is a retraction.

## Main definitions

None.

## Main results

* `TauCeti.finite_projective_of_sum_mul_eq_one`: the component is finite and projective.

## References

The statement is elementary commutative algebra. It needs no external reference.
-/

public section

namespace TauCeti

variable {R A G : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup G]

/-- Let `𝒜` be a multiplicative grading of `A` by `G` (`SetLike.GradedMonoid`).
Suppose that `algebraMap R A` is injective and that every element of degree zero
is in its image. If `e j ∈ 𝒜 g` and `f j ∈ 𝒜 (-g)` satisfy `∑ j, f j * e j = 1`,
then `𝒜 g` is a finite projective `R`-module. -/
theorem finite_projective_of_sum_mul_eq_one (𝒜 : G → Submodule R A) [SetLike.GradedMonoid 𝒜]
    (hinj : Function.Injective (algebraMap R A))
    (hsurj : ∀ x ∈ 𝒜 0, ∃ r : R, algebraMap R A r = x)
    {ι : Type*} [Fintype ι] (g : G) (e f : ι → A) (he : ∀ j, e j ∈ 𝒜 g)
    (hf : ∀ j, f j ∈ 𝒜 (-g)) (hef : ∑ j, f j * e j = 1) :
    Module.Finite R (𝒜 g) ∧ Module.Projective R (𝒜 g) := by
  have hdeg : ∀ (x : 𝒜 g) (j : ι), f j * (x : A) ∈ 𝒜 0 := by
    intro x j
    have h := SetLike.mul_mem_graded (hf j) x.property
    rwa [neg_add_cancel] at h
  have hr : ∀ (x : 𝒜 g) (j : ι), ∃ r : R, algebraMap R A r = f j * (x : A) :=
    fun x j => hsurj _ (hdeg x j)
  choose r hr using hr
  -- The coordinates `r x j` are chosen by `hsurj`; `Φ x j` unfolds to `r x j` by definition.
  let Φ : 𝒜 g →ₗ[R] (ι → R) :=
    { toFun := fun x j => r x j
      map_add' := fun x y => by
        funext j
        apply hinj
        simp only [Pi.add_apply, map_add, hr, Submodule.coe_add, mul_add]
      map_smul' := fun c x => by
        funext j
        apply hinj
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, hr,
          Submodule.coe_smul, Algebra.smul_def]
        ring }
  -- The map `Ψ` sends coordinates `a` to `∑ j, a j • e j`.
  let Ψ : (ι → R) →ₗ[R] 𝒜 g :=
    ∑ j, (LinearMap.proj j : (ι → R) →ₗ[R] R).smulRight (⟨e j, he j⟩ : 𝒜 g)
  have hΨ : ∀ a : ι → R, ((Ψ a : 𝒜 g) : A) = ∑ j, a j • e j := by
    intro a
    simp [Ψ, LinearMap.sum_apply, LinearMap.smulRight_apply]
  have hΨΦ : Ψ.comp Φ = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.id_apply, hΨ]
    change ∑ j, r x j • e j = (x : A)
    calc ∑ j, r x j • e j = ∑ j, f j * (x : A) * e j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Algebra.smul_def, hr]
      _ = (∑ j, f j * e j) * (x : A) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = (x : A) := by rw [hef, one_mul]
  exact ⟨Module.Finite.of_surjective Ψ fun x => ⟨Φ x, LinearMap.congr_fun hΨΦ x⟩,
    Module.Projective.of_split Φ Ψ hΨΦ⟩

end TauCeti

end
