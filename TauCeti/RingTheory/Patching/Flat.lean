/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.RingTheory.Patching.Glueable
import TauCeti.Algebra.Module.Torsion.PrimaryComponent
import TauCeti.RingTheory.FormalGlueing.Torsion

/-!
# Glueing pairs along flat ring maps

Let `R → R'` be a map of commutative rings and `f ∈ R`, and write `f'` for the image of `f` in
`R'` and `M[f^∞]` for the `f`-power torsion of an `R`-module `M`. Besides the isomorphisms
`R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)`, a glueing pair (`TauCeti.GlueingPair`) asks for a bijection
`R[f^∞] → R'[f^∞]`, and this can fail even for the `f`-adic completion `R → R̂` (Stacks,
Example 15.93.9). This file shows that, when `R → R'` is flat, both conditions follow from the
single isomorphism `R ⧸ (f) ≃ R' ⧸ (f')`.

This is a consequence of formal glueing for flat maps (Stacks, Lemmas 15.91.2 and 15.91.3), which
is `TauCeti.RingTheory.FormalGlueing.Torsion`: a flat map inducing `R ⧸ (f) ≃ R' ⧸ (f')` induces
`R ⧸ (fⁿ) ≃ R' ⧸ (f'ⁿ)` for every `n` (`Ideal.quotientMap_bijective_of_primaryComponent_eq_top`),
and `m ↦ 1 ⊗ m` identifies `M[f^∞]` with `(R' ⊗[R] M)[f^∞]` for *every* `R`-module `M`
(`TauCeti.primaryComponentEquivTensorProduct`). For `M = R` this is the torsion condition of a
glueing pair; in general it says that every `R`-module is glueable (`TauCeti.IsGlueable`), so the
Beauville–Laszlo theorem then applies to all `R`-modules.

The main example is the `f`-adic completion of a noetherian ring, which is flat; see
`AdicCompletion.glueingPair_of_flat` in `TauCeti.RingTheory.AdicCompletion.Fracture`.

## Main results

* `TauCeti.glueingPair_iff_of_flat`: for flat `R → R'`, `(R → R', f)` is a glueing pair if and
  only if `R ⧸ (f) → R' ⧸ (f')` is bijective.
* `TauCeti.GlueingPair.isGlueable_of_flat_algebra`: if `(R → R', f)` is a glueing pair and `R'`
  is flat over `R`, then every `R`-module is glueable.

## References

* [The Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/0BNI), glueing pairs:
  Remark 15.93.8 (Tag 0BNT) for the flat completion and Remark 15.93.11(3) (Tag 0BNX) for the
  glueability of all modules along a flat map.
-/

public section

open TensorProduct

namespace TauCeti

universe u v

variable {R : Type u} {R' : Type v} [CommRing R] [CommRing R'] [Algebra R R'] [Module.Flat R R']
  {f : R}

/-- Over a flat map inducing `R ⧸ (f) ≃ R' ⧸ (f')`, the map `m ↦ 1 ⊗ m` restricts to a bijection
from the `f`-power torsion of `M` onto the `f`-power torsion of `R' ⊗[R] M`. This restates
`TauCeti.primaryComponentEquivTensorProduct` for `I = (f)` in terms of `Submodule.torsion'`. -/
private theorem bijOn_torsion'_of_flat
    (hq : Function.Bijective (Ideal.quotientMap ((Ideal.span {f}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map))
    (M : Type*) [AddCommGroup M] [Module R M] :
    Set.BijOn (TensorProduct.mk R R' M 1) (Submodule.torsion' R M (Submonoid.powers f))
      (Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f)) := by
  have hM (m : M) : m ∈ Submodule.torsion' R M (Submonoid.powers f) ↔
      m ∈ (Ideal.span {f}).primaryComponent M := by
    simp
  have hT (x : R' ⊗[R] M) : x ∈ Submodule.torsion' R (R' ⊗[R] M) (Submonoid.powers f) ↔
      x ∈ ((Ideal.span {f}).map (algebraMap R R')).primaryComponent (R' ⊗[R] M) := by
    simp [Ideal.map_span, ← map_pow]
  let e := primaryComponentEquivTensorProduct (M := M) hq (Submodule.fg_span_singleton f)
  have he (m) : (e m : R' ⊗[R] M) = 1 ⊗ₜ (m : M) := coe_primaryComponentEquivTensorProduct_apply ..
  refine ⟨fun m hm ↦ (hT _).mpr ?_, fun m hm n hn h ↦ ?_, fun x hx ↦ ?_⟩
  · have := (e ⟨m, (hM m).mp hm⟩).property
    rwa [Submodule.restrictScalars_mem, he] at this
  · have := e.injective (a₁ := ⟨m, (hM m).mp hm⟩) (a₂ := ⟨n, (hM n).mp hn⟩)
      (Subtype.ext (by rw [he, he]; simpa using h))
    exact congr(Subtype.val $this)
  · obtain ⟨⟨m, hm⟩, h⟩ := e.surjective ⟨x, (hT x).mp hx⟩
    exact ⟨m, (hM m).mpr hm, (he _).symm.trans congr(Subtype.val $h)⟩

/-- **Flat glueing pairs.** If `R → R'` is flat, then `(R → R', f)` is a glueing pair if and only
if `R → R'` induces an isomorphism `R ⧸ (f) ≃ R' ⧸ (f')`: the isomorphisms modulo the higher powers
of `f` and the bijection between the `f`-power torsion of `R` and of `R'` are then automatic. For
the `f`-adic completion this is Stacks, Remark 15.93.8 (Tag 0BNT). -/
theorem glueingPair_iff_of_flat : GlueingPair R' f ↔
    Function.Bijective (Ideal.quotientMap ((Ideal.span {f}).map (algebraMap R R'))
      (algebraMap R R') Ideal.le_comap_map) := by
  refine ⟨fun h ↦ pow_one f ▸ h.quotientMap_bijective 1, fun hq ↦ glueingPair_iff.mpr
    ⟨fun n ↦ Ideal.quotientMap_bijective_of_primaryComponent_eq_top _ _ hq ?_, ?_⟩⟩
  · -- `R ⧸ (fⁿ)` is killed by `fⁿ`.
    refine Submodule.eq_top_iff'.mpr fun x ↦
      (Ideal.mem_primaryComponent_span_singleton_iff f).mpr ⟨n, ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · -- Transport the bijection for `M = R` along `R' ⊗[R] R ≃ R'`, `y ⊗ r ↦ r • y`.
    let e := TensorProduct.rid R R'
    have he : ⇑e ∘ TensorProduct.mk R R' R 1 = algebraMap R R' := funext fun r ↦ by
      simp [e, Algebra.algebraMap_eq_smul_one]
    have himage : ⇑e '' Submodule.torsion' R (R' ⊗[R] R) (Submonoid.powers f) =
        Submodule.torsion' R' R' (Submonoid.powers (algebraMap R R' f)) := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_torsion'_iff, Submonoid.smul_def,
        Subtype.exists, Submonoid.mem_powers_iff, exists_prop, exists_exists_eq_and, smul_eq_mul]
      refine ⟨fun ⟨x, ⟨n, hn⟩, hx⟩ ↦ ⟨n, ?_⟩,
        fun ⟨n, hn⟩ ↦ ⟨e.symm y, ⟨n, ?_⟩, e.apply_symm_apply y⟩⟩
      · rw [← hx, ← map_pow, ← Algebra.smul_def, ← map_smul, hn, map_zero]
      · rw [← map_smul, Algebra.smul_def, map_pow, hn, map_zero]
    rw [← himage, ← he]
    exact (e.bijective.injective.injOn.bijOn_image).comp (bijOn_torsion'_of_flat hq R)

/-- If `(R → R', f)` is a glueing pair and `R'` is flat over `R`, then every `R`-module is
glueable (Stacks, Remark 15.93.11(3), Tag 0BNX). Hence the Beauville–Laszlo theorem identifies all
`R`-modules with patching data over the square of the pair. -/
theorem GlueingPair.isGlueable_of_flat_algebra (h : GlueingPair R' f) (M : Type*)
    [AddCommGroup M] [Module R M] : IsGlueable R' f M :=
  isGlueable_iff.mpr fun m hm h0 ↦
    (bijOn_torsion'_of_flat (glueingPair_iff_of_flat.mp h) M).injOn hm (zero_mem _)
      (by simpa using h0)

end TauCeti
