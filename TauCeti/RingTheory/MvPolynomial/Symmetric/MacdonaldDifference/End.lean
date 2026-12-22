/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.MacdonaldDifference
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

/-!
# Macdonald's difference operators as endomorphisms

Let `R` be a commutative domain and `q t : R`. Macdonald's difference operators `D_N^r` send
symmetric polynomials of degree `n` in `N` variables to symmetric polynomials of degree `n`
(`TauCeti.Macdonald.difference_preserves_isHomogeneous`), so they are endomorphisms
`TauCeti.Macdonald.differenceEnd` of the module of these polynomials.

## Main definitions

* `TauCeti.Macdonald.differenceEnd q t r n`: the operator `D_N^r` on the symmetric polynomials of
  degree `n` in `N` variables.

## Main results

* `TauCeti.Macdonald.algebraMap_differenceEnd`: the value of `D_N^r` as a rational function.
* `TauCeti.Macdonald.differenceEnd_eq_iff`: `D_N^r f = g` exactly when the rational function
  `D_N^r f` is the image of `g`.
* `TauCeti.Macdonald.differenceEnd_zero`: `D_N^0` is the identity.
-/

public section

open MvPolynomial

namespace TauCeti.Macdonald

variable {R : Type*} [CommRing R] [IsDomain R] {N n : ℕ}

/-- The polynomial `D_N^r f` of a symmetric polynomial `f` of degree `n`. -/
private theorem exists_eq_difference (q t : R) (r : ℕ)
    (f : symmetricHomogeneousSubmodule (Fin N) R n) :
    ∃ g : symmetricHomogeneousSubmodule (Fin N) R n,
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (g : MvPolynomial (Fin N) R) = difference q t r (f : MvPolynomial (Fin N) R) := by
  obtain ⟨hsymm, hhom⟩ := mem_symmetricHomogeneousSubmodule.1 f.property
  obtain ⟨g, hgsymm, hghom, hg⟩ :=
    difference_preserves_isHomogeneous q t r (f : MvPolynomial (Fin N) R) hsymm hhom
  exact ⟨⟨g, mem_symmetricHomogeneousSubmodule.2 ⟨hgsymm, hghom⟩⟩, hg⟩

/-- **Macdonald's difference operator `D_N^r` as an endomorphism of the symmetric polynomials of
degree `n` in `N` variables**: the rational function `D_N^r f` of such a polynomial `f` is again
one (`TauCeti.Macdonald.difference_preserves_isHomogeneous`). -/
noncomputable def differenceEnd (q t : R) (r n : ℕ) :
    Module.End R (symmetricHomogeneousSubmodule (Fin N) R n) :=
  LinearMap.codRestrictOfInjective
    ({ toFun := difference q t r
       map_add' := difference_add q t r
       map_smul' := fun a f ↦ by
         rw [smul_eq_C_mul, difference_C_mul, RingHom.id_apply, Algebra.smul_def] } ∘ₗ
      Submodule.subtype _)
    ((IsScalarTower.toAlgHom R _ (FractionRing (MvPolynomial (Fin N) R))).toLinearMap ∘ₗ
      Submodule.subtype _)
    ((IsFractionRing.injective _ _).comp Subtype.val_injective)
    fun f ↦ LinearMap.mem_range.2 (exists_eq_difference q t r f)

/-- **The value of `D_N^r` as a rational function**: the image of
`TauCeti.Macdonald.differenceEnd q t r n f` in the fraction field is `D_N^r f`. -/
theorem algebraMap_differenceEnd (q t : R) (r : ℕ) (f : symmetricHomogeneousSubmodule (Fin N) R n) :
    algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
      (differenceEnd q t r n f : MvPolynomial (Fin N) R) =
        difference q t r (f : MvPolynomial (Fin N) R) := by
  unfold differenceEnd
  exact LinearMap.codRestrictOfInjective_comp_apply _
    ((IsScalarTower.toAlgHom R _ (FractionRing (MvPolynomial (Fin N) R))).toLinearMap ∘ₗ
      (symmetricHomogeneousSubmodule (Fin N) R n).subtype) _ _ f

/-- `D_N^r f` is the symmetric polynomial `g` exactly when the rational function `D_N^r f` is the
image of `g`. -/
theorem differenceEnd_eq_iff {q t : R} {r : ℕ} {f g : symmetricHomogeneousSubmodule (Fin N) R n} :
    differenceEnd q t r n f = g ↔
      algebraMap (MvPolynomial (Fin N) R) (FractionRing (MvPolynomial (Fin N) R))
        (g : MvPolynomial (Fin N) R) = difference q t r (f : MvPolynomial (Fin N) R) := by
  refine ⟨fun h ↦ h ▸ algebraMap_differenceEnd q t r f, fun h ↦ Subtype.ext ?_⟩
  exact IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin N) R))
    ((algebraMap_differenceEnd q t r f).trans h.symm)

/-- `D_N^0` is the identity. -/
@[simp]
theorem differenceEnd_zero (q t : R) : differenceEnd (N := N) q t 0 n = 1 :=
  LinearMap.ext fun f ↦
    differenceEnd_eq_iff.2 (difference_zero q t (f : MvPolynomial (Fin N) R)).symm

end TauCeti.Macdonald
