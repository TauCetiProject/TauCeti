/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PicardGroup
import TauCeti.Algebra.Module.Projective.Reduction.Basic
import TauCeti.RingTheory.PicardGroup.AdicComplete
import TauCeti.RingTheory.PowerSeries.Ideal

/-!
# Invertible modules over a power series ring

Let `R` be any commutative ring. Since `R⟦X⟧` is `X`-adically complete, `X` lies in its Jacobson
radical, so a finite projective `R⟦X⟧`-module is determined by its fibre `P ⧸ X P` at `X = 0`,
an `R`-module through the constant coefficient. In particular a finite projective (for instance
invertible) `R⟦X⟧`-module whose fibre is isomorphic to `R` is free of rank one
(`PowerSeries.nonempty_linearEquiv_of_quotient_smul_top`). No locality or Noetherian hypothesis
on `R` is needed, and the isomorphism is not canonical: over `R = ℤ`, the lifts `1` and `1 + X`
of the generator of the fibre of `R⟦X⟧` give two different bases.

On Picard groups, the constant coefficient `R⟦X⟧ → R` induces an isomorphism
`Pic R⟦X⟧ ≃* Pic R` (`CommRing.Pic.powerSeriesEquiv`), whose inverse is base change along the
inclusion `C : R → R⟦X⟧` of constants. Thus an invertible `R⟦X⟧`-module is trivial as soon as its
fibre at `X = 0` is, which is how triviality of a line over a power series ring is checked on the
constant term.

## Main results

* `PowerSeries.nonempty_linearEquiv_of_quotient_smul_top`: a finite projective `R⟦X⟧`-module `P`
  with `P ⧸ X P ≃ R` is isomorphic to `R⟦X⟧`.
* `CommRing.Pic.mapRingHom_constantCoeff_bijective`: the constant coefficient induces a bijection
  `Pic R⟦X⟧ → Pic R`.
* `CommRing.Pic.powerSeriesEquiv`: the resulting isomorphism `Pic R⟦X⟧ ≃* Pic R`, with inverse
  induced by `PowerSeries.C` (`CommRing.Pic.powerSeriesEquiv_symm_apply`).

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, Proposition 1.5(f) and §3.3, and F. Wagner, *q-Hodge complexes over the Habiro
  ring*, arXiv:2510.04782, §1.1, Paragraph 1.4, for line bundles over Habiro rings and their
  restriction to the completion at `q - 1`, the setting this result serves.
-/

public section

open PowerSeries

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- `R` as an `R⟦X⟧`-algebra through the constant coefficient, so that `X` acts on `R` as zero. It
is used as a local instance to view `R` as the fibre of `R⟦X⟧` at `X = 0`. -/
noncomputable abbrev constantCoeffAlgebra : Algebra R⟦X⟧ R :=
  constantCoeff.toAlgebra

attribute [local instance] constantCoeffAlgebra

/-- **A finite projective module over `R⟦X⟧` with trivial fibre is free of rank one.** If the fibre
`P ⧸ X P` of a finite projective `R⟦X⟧`-module `P` is isomorphic to `R`, on which `R⟦X⟧` acts
through the constant coefficient, then `P` is isomorphic to `R⟦X⟧`. This applies to every invertible
`R⟦X⟧`-module. The ring `R` is arbitrary: `X` lies in the Jacobson radical of `R⟦X⟧` without any
locality or Noetherian hypothesis. -/
theorem nonempty_linearEquiv_of_quotient_smul_top {P : Type*} [AddCommGroup P] [Module R⟦X⟧ P]
    [Module.Finite R⟦X⟧ P] [Module.Projective R⟦X⟧ P]
    (h : Nonempty ((P ⧸ (Ideal.span {(X : R⟦X⟧)} • ⊤ : Submodule R⟦X⟧ P)) ≃ₗ[R⟦X⟧] R)) :
    Nonempty (P ≃ₗ[R⟦X⟧] R⟦X⟧) := by
  have hker : (Ideal.span {(X : R⟦X⟧)} • ⊤ : Submodule R⟦X⟧ R⟦X⟧) =
      RingHom.ker (Algebra.ofId R⟦X⟧ R : R⟦X⟧ →+* R) := by
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    exact ker_constantCoeff.symm
  -- The fibre of `R⟦X⟧` itself is `R`, through the constant coefficient.
  let e : (R⟦X⟧ ⧸ (Ideal.span {(X : R⟦X⟧)} • ⊤ : Submodule R⟦X⟧ R⟦X⟧)) ≃ₗ[R⟦X⟧] R :=
    (Submodule.quotEquivOfEq _ _ hker).trans
      (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R⟦X⟧ R)
        constantCoeff_surj).toLinearEquiv
  exact Ideal.nonempty_linearEquiv_of_quotient_smul_top _ P R⟦X⟧
    (IsAdicComplete.le_jacobson _) ⟨h.some.trans e.symm⟩

end PowerSeries

namespace CommRing.Pic

variable {R : Type*} [CommRing R]

/-- The constant coefficient `R⟦X⟧ → R` induces a bijection on Picard groups: an invertible
`R⟦X⟧`-module is determined up to isomorphism by its fibre at `X = 0`, and every invertible
`R`-module arises as such a fibre. -/
theorem mapRingHom_constantCoeff_bijective :
    Function.Bijective (mapRingHom (constantCoeff : R⟦X⟧ →+* R)) := by
  have : IsAdicComplete (RingHom.ker (constantCoeff : R⟦X⟧ →+* R)) R⟦X⟧ := by
    rw [ker_constantCoeff]
    infer_instance
  exact mapRingHom_bijective_of_isAdicComplete_ker _ constantCoeff_surj

/-- The isomorphism `Pic R⟦X⟧ ≃* Pic R` induced by the constant coefficient. Its inverse is
induced by the inclusion of constants `PowerSeries.C` (`CommRing.Pic.powerSeriesEquiv_symm_apply`).
-/
noncomputable def powerSeriesEquiv : Pic R⟦X⟧ ≃* Pic R :=
  MulEquiv.ofBijective (mapRingHom (constantCoeff : R⟦X⟧ →+* R)) mapRingHom_constantCoeff_bijective

/-- `powerSeriesEquiv` is base change along the constant coefficient. -/
@[simp]
theorem powerSeriesEquiv_apply (M : Pic R⟦X⟧) :
    powerSeriesEquiv M = mapRingHom (constantCoeff : R⟦X⟧ →+* R) M :=
  (rfl)

/-- The inverse of `powerSeriesEquiv` is base change along the inclusion of constants. -/
@[simp]
theorem powerSeriesEquiv_symm_apply (M : Pic R) :
    powerSeriesEquiv.symm M = mapRingHom (C : R →+* R⟦X⟧) M := by
  rw [MulEquiv.symm_apply_eq, powerSeriesEquiv_apply, mapRingHom_mapRingHom,
    constantCoeff_comp_C, mapRingHom_id_apply]

end CommRing.Pic
