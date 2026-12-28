/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Extension.ExtendScalars
import Mathlib.RingTheory.Smooth.Kaehler
import TauCeti.RingTheory.Ideal.Cotangent.Smooth

/-!
# Conormal modules of a quotient of a smooth algebra over a ring with the same quotient

Let `A → P → B` be ring homomorphisms such that `A → B` is surjective, with kernels
`I = ker (A → B)` and `J = ker (P → B)`. The sequence

`0 → I/I² → J/J² → B ⊗[P] Ω[P⁄A] → 0`,

whose first map is induced by `A → P` and whose second map sends the class of `x` to `1 ⊗ dx`, is
right exact, and it is exact when `P` is formally smooth over `A`. Geometrically, `B` is a closed
subscheme of `Spec A` which lifts to a closed subscheme of the smooth `Spec A`-scheme `Spec P`. This
file states the three parts of the exactness for elements of the ideals `I` and `J`.

Exactness on the left is `Ideal.mapCotangent_injective_of_formallySmooth` for the lift
`P → B ≅ A ⧸ I`. Exactness in the middle is deduced from Mathlib's results on the first homology
`H¹` of the naive cotangent complex, for the extensions `A → B` and `P → B` of the `A`-algebra `B`:
that of `A → B` is `I/I²`, and that of `P → B` is the kernel of `J/J² → B ⊗[P] Ω[P⁄A]`.

## Main results

* `KaehlerDifferential.mem_ker_sq_of_algebraMap_mem_ker_sq`: exactness on the left, for `P` formally
  smooth over `A`;
* `KaehlerDifferential.exists_mem_ker_sub_algebraMap_mem_ker_sq`: exactness in the middle;
* `KaehlerDifferential.exists_mem_ker_one_tmul_D_eq`: exactness on the right.

## References

* [The Stacks Project, Tag 06AB](https://stacks.math.columbia.edu/tag/06AB)
-/

public section

open TensorProduct Algebra Algebra.Extension

namespace KaehlerDifferential

variable {A P B : Type*} [CommRing A] [CommRing P] [CommRing B] [Algebra A P] [Algebra P B]
  [Algebra A B] [IsScalarTower A P B]

variable (P) in
private theorem surjective_algebraMap_of_tower (hf : Function.Surjective (algebraMap A B)) :
    Function.Surjective (algebraMap P B) :=
  .of_comp (g := algebraMap A P) <| by rwa [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]

variable (A) in
/-- A surjection `P → B` of `A`-algebras as an extension of `B`. Unlike `Extension.ofSurjective`, it
keeps the given `P`-algebra structure of `B`. -/
private noncomputable abbrev extension (h : Function.Surjective (algebraMap P B)) :
    Extension A B where
  Ring := P
  σ := Function.surjInv h
  algebraMap_σ := Function.surjInv_eq h

variable (P) in
/-- The map from the extension `A → B` to the extension `P → B`. -/
private noncomputable def extensionHom (hf : Function.Surjective (algebraMap A B))
    (hfP : Function.Surjective (algebraMap P B)) : (extension A hf).Hom (extension A hfP) :=
  .ofAlgHom (Algebra.ofId A P) (Subsingleton.elim (α := A →ₐ[A] B) _ _)

/-- Let `A → P → B` with `P` formally smooth over `A` and `A → B` surjective. If `a` lies in
`I = ker (A → B)` and its image in `P` lies in the square of `ker (P → B)`, then `a` lies in `I²`:
the map from the conormal module of `A → B` to that of `P → B` is injective. -/
theorem mem_ker_sq_of_algebraMap_mem_ker_sq [Algebra.FormallySmooth A P]
    (hf : Function.Surjective (algebraMap A B)) {a : A}
    (ha : algebraMap A P a ∈ RingHom.ker (algebraMap P B) ^ 2) :
    a ∈ RingHom.ker (algebraMap A B) ^ 2 := by
  have hle : RingHom.ker (algebraMap A B) ≤
      (RingHom.ker (algebraMap P B)).comap (Algebra.ofId A P) := fun x hx ↦ by
    rwa [Ideal.mem_comap, RingHom.coe_coe, Algebra.ofId_apply, RingHom.mem_ker,
      ← IsScalarTower.algebraMap_apply]
  have haI : a ∈ RingHom.ker (algebraMap A B) := by
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply A P B]
    exact Ideal.pow_le_self two_ne_zero ha
  -- `P → B ≅ A ⧸ I` lifts the closed immersion `Spec (A ⧸ I) → Spec A` to `Spec P`.
  let e := RingHom.quotientKerEquivOfSurjective hf
  have hσ : (e.symm.toRingHom.comp (algebraMap P B)).comp (algebraMap A P) =
      Ideal.Quotient.mk (RingHom.ker (algebraMap A B)) := by
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq]
    exact RingHom.quotientKerEquivOfSurjective_symm_comp hf
  have h := Ideal.mapCotangent_injective_of_formallySmooth (Algebra.ofId A P)
    (RingHom.formallySmooth_algebraMap.mpr ‹_›) hle _ hσ fun x hx ↦ by
      rw [RingHom.mem_ker, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]
  rw [← Ideal.toCotangent_eq_zero _ ⟨a, haI⟩]
  refine h ?_
  rw [map_zero, Ideal.mapCotangent_toCotangent, Ideal.toCotangent_eq_zero]
  exact ha

/-- Let `A → P → B` with `A → B` surjective. If `x` lies in `J = ker (P → B)` and
`1 ⊗ dx = 0` in `B ⊗[P] Ω[P⁄A]`, then `x` is congruent modulo `J²` to the image of an element of
`ker (A → B)`. -/
theorem exists_mem_ker_sub_algebraMap_mem_ker_sq (hf : Function.Surjective (algebraMap A B))
    {x : P} (hx : x ∈ RingHom.ker (algebraMap P B)) (hd : (1 : B) ⊗ₜ[P] D A P x = 0) :
    ∃ a ∈ RingHom.ker (algebraMap A B),
      x - algebraMap A P a ∈ RingHom.ker (algebraMap P B) ^ 2 := by
  have hfP := surjective_algebraMap_of_tower P hf
  let f := extensionHom P hf hfP
  -- The class of `x` lies in `H¹` of `P → B`, onto which `H¹` of the standard extension of `B` by a
  -- polynomial ring surjects. This surjection factors through `H¹` of `A → B`.
  obtain ⟨y, hy⟩ := H1Cotangent.map_defaultHom_surjective (extension A hfP)
    ⟨.mk ⟨x, hx⟩, (cotangentComplex_mk (P := extension A hfP) ⟨x, hx⟩).trans hd⟩
  rw [H1Cotangent.map_eq _ (f.comp (extension A hf).defaultHom), H1Cotangent.map_comp_apply] at hy
  obtain ⟨⟨a, ha⟩, hz⟩ :=
    Cotangent.mk_surjective (H1Cotangent.map (extension A hf).defaultHom y).val
  have hxa : Cotangent.mk (P := extension A hfP) ⟨x, hx⟩ = Cotangent.map f (.mk ⟨a, ha⟩) :=
    (congrArg Subtype.val hy).symm.trans (congrArg (Cotangent.map f) hz.symm)
  exact ⟨a, ha, (Cotangent.mk_eq_mk_iff_sub_mem (P := extension A hfP) ⟨x, hx⟩ _).mp hxa⟩

/-- Let `A → P → B` with `A → B` surjective. Every element of `B ⊗[P] Ω[P⁄A]` is `1 ⊗ dx` for an
element `x` of `ker (P → B)`. -/
theorem exists_mem_ker_one_tmul_D_eq (hf : Function.Surjective (algebraMap A B))
    (y : B ⊗[P] Ω[P⁄A]) :
    ∃ x ∈ RingHom.ker (algebraMap P B), (1 : B) ⊗ₜ[P] D A P x = y := by
  have hfP : Function.Surjective (algebraMap P B) := surjective_algebraMap_of_tower P hf
  have := subsingleton_of_surjective A B hf
  obtain ⟨z, rfl⟩ : y ∈ LinearMap.range (kerCotangentToTensor A P B) := by
    rw [range_kerCotangentToTensor A P B hfP]
    exact Subsingleton.elim (α := Ω[B⁄A]) _ _
  obtain ⟨x, rfl⟩ := Ideal.toCotangent_surjective _ z
  exact ⟨x, x.property, (kerCotangentToTensor_toCotangent A P B x).symm⟩

end KaehlerDifferential
