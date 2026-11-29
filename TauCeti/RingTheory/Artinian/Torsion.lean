/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Artinian.Ring

/-!
# Torsion of Artinian modules

Let `R` be a commutative ring and `M` an Artinian `R`-module. For any ideal `I` contained in the
Jacobson radical of `R`, every element `x ∈ M` gives an `R`-linear embedding of `R ⧸ Ann(x)` into
`M`, so `R ⧸ Ann(x)` is a commutative Artinian ring whose Jacobson radical is nilpotent. Since
`I ≤ Ring.jacobson R`, `I` maps into the Jacobson radical of `R ⧸ Ann(x)`, so a power of `I`
annihilates `x` (`Ideal.primaryComponent_eq_top_of_isArtinian`). No Noetherian, finitely-generated
ideal, or local hypothesis on `R` is needed.

## Main results

* `Ideal.primaryComponent_eq_top_of_isArtinian`: over any commutative ring, an Artinian module is
  `I`-power torsion for every ideal `I ≤ Ring.jacobson R`.

## References

* [Stacks Project, Section 47.7](https://stacks.math.columbia.edu/tag/08Z1) and
  [Proposition 47.7.8](https://stacks.math.columbia.edu/tag/08Z9).
* W. Bruns, J. Herzog, *Cohen–Macaulay rings*, Section 3.2.
-/

public section

namespace Ideal

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Over any commutative ring, an Artinian module is `I`-power torsion for every ideal `I`
contained in the Jacobson radical. Neither a Noetherian, finitely-generated ideal, nor local
hypothesis is needed. -/
theorem primaryComponent_eq_top_of_isArtinian (I : Ideal R) [IsArtinian R M]
    (hJ : I ≤ Ring.jacobson R) :
    I.primaryComponent M = ⊤ := by
  refine top_unique fun x _ ↦ ?_
  let f := LinearMap.toSpanSingleton R M x
  let K : Ideal R := LinearMap.ker f
  have : IsArtinian R (R ⧸ K) :=
    isArtinian_of_injective ((LinearMap.range f).subtype.comp f.quotKerEquivRange.toLinearMap)
      (Subtype.val_injective.comp f.quotKerEquivRange.injective)
  have : IsArtinianRing (R ⧸ K) := isArtinian_of_tower R ‹IsArtinian R (R ⧸ K)›
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_jacobson (R ⧸ K)
  have hle : I.map (Ideal.Quotient.mk K) ≤ Ring.jacobson (R ⧸ K) := by
    rw [Ideal.map_le_iff_le_comap]
    exact hJ.trans (Ring.le_comap_jacobson (Ideal.Quotient.mk K))
  refine (I.primaryComponent_mem M x).mpr ⟨n, ?_⟩
  rw [Submodule.mem_torsionBySet_iff]
  rintro ⟨r, hr⟩
  have hr' : Ideal.Quotient.mk K r ∈ Ring.jacobson (R ⧸ K) ^ n :=
    pow_le_pow_left' hle n
      (Ideal.map_pow (Ideal.Quotient.mk K) I n ▸ Ideal.mem_map_of_mem _ hr)
  rw [hn, Ideal.zero_eq_bot, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hr'
  simpa [K, f] using hr'

end Ideal
