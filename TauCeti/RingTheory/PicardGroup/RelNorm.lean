/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.Steinitz.Determinant
public import TauCeti.RingTheory.PicardGroup.Norm

/-!
# The relative norm on Picard groups of Dedekind domains

Let `R → S` be a finite torsion-free extension of Dedekind domains, of rank `d`. The relative norm
of ideals induces a homomorphism of ideal class groups (`ClassGroup.relNorm`), and hence, through
`ClassGroup.equivPic`, a homomorphism of Picard groups `N : Pic S →* Pic R`. This file constructs it
and computes it by determinants over `R`:

```text
N(L) = det_R(L) · det_R(S)⁻¹                       (L an invertible S-module),
det_R(M) = N(det_S M) · det_R(S)ⁿ                  (M finite projective over S, of rank n).
```

The factor `det_R(S)` makes the norm of the trivial line trivial. It is itself trivial exactly when
`S` is free over `R` (`Module.free_iff_mk_projectiveDeterminant_eq_one`), so for a free extension
the norm of a line is its determinant over `R`. For `M` a finite extension of `S`, the second
formula computes the determinant of the top ring in a tower.

The first formula says that `N(L)` is the class of the norm `Hom_R(⋀ᵈ S, ⋀ᵈ L)` of the invertible
module `L` in the sense of the Stacks Project (`TauCeti.ModuleNorm`), which is defined for any
finite projective algebra of constant rank.

## Main definitions

* `CommRing.Pic.relNorm R : Pic S →* Pic R`: the relative norm.

## Main results

* `CommRing.Pic.relNorm_mk_ideal`: the norm of the class of a nonzero ideal is the class of its
  relative norm.
* `CommRing.Pic.mk_projectiveDeterminant_restrictScalars`: the determinant over `R` of a finite
  projective `S`-module.
* `CommRing.Pic.relNorm_mk`: the norm of an invertible module by determinants.
* `CommRing.Pic.relNorm_mapAlgebra`: extending a line from `R` to `S` and taking its norm is the
  `d`-th power.
* `CommRing.Pic.relNorm_relNorm`: transitivity in a tower.
* `CommRing.Pic.nonempty_relNorm_linearEquiv_moduleNorm`: comparison with `TauCeti.ModuleNorm`.

## References

* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Chapter I, §3, and Chapter II,
  §2.8.1 and Exercise 2.2.
* The Stacks Project, Divisors, Section *Norms of invertible modules*.
-/

public section

open Module CommRing TauCeti
open scoped nonZeroDivisors TensorProduct

universe u v

namespace CommRing.Pic

variable (R : Type u) {S : Type v} [CommRing R] [IsDedekindDomain R] [CommRing S]
  [IsDedekindDomain S] [Algebra R S] [Module.Finite R S]

section Def

variable [IsTorsionFree R S]

/-- The **relative norm on Picard groups** `Pic S →* Pic R` of a finite torsion-free extension
`R → S` of Dedekind domains: the relative norm of ideal classes, read on Picard groups. It sends the
class of a nonzero ideal to the class of its relative norm (`CommRing.Pic.relNorm_mk_ideal`), and
the class of an invertible `S`-module `L` to `det_R(L) · det_R(S)⁻¹`
(`CommRing.Pic.relNorm_mk`). -/
noncomputable def relNorm : Pic S →* Pic R :=
  (ClassGroup.equivPic R).toMonoidHom.comp
    ((ClassGroup.relNorm R).comp (ClassGroup.equivPic S).symm.toMonoidHom)

/-- The relative norms on ideal class groups and on Picard groups correspond to each other under
`ClassGroup.equivPic`. -/
theorem relNorm_equivPic (c : ClassGroup S) :
    relNorm R (ClassGroup.equivPic S c) = ClassGroup.equivPic R (ClassGroup.relNorm R c) := by
  simp [relNorm, -ClassGroup.equivPic_apply]

/-- The norm of the Picard class of a nonzero ideal is the Picard class of its relative norm. -/
@[simp]
theorem relNorm_mk_ideal (I : (Ideal S)⁰) :
    relNorm R (Pic.mk S (I : Ideal S)) = Pic.mk R (Ideal.relNorm0 R I : Ideal R) := by
  rw [← ClassGroup.equivPic_mk0, relNorm_equivPic, ClassGroup.relNorm_mk0, ClassGroup.equivPic_mk0]

/-- **Transitivity of the norm on Picard groups** in a tower `R → T → S` of finite torsion-free
extensions of Dedekind domains. -/
@[simp]
theorem relNorm_relNorm (T : Type*) [CommRing T] [IsDedekindDomain T] [Algebra R T] [Algebra T S]
    [IsScalarTower R T S] [Module.Finite R T] [Module.Finite T S] [IsTorsionFree R T]
    [IsTorsionFree T S] (L : Pic S) : relNorm R (relNorm T L) = relNorm R L := by
  obtain ⟨c, rfl⟩ := (ClassGroup.equivPic S).surjective L
  simp only [relNorm_equivPic, ClassGroup.relNorm_relNorm]

end Def

variable [Module.Projective R S]

/-- **The determinant of a module under restriction of scalars.** For a finite projective extension
`S` of `R`, a finite projective `S`-module `M` of rank `n` has determinant
`N(det_S M) · det_R(S)ⁿ` over `R`. For `M` a Dedekind domain, this is the formula for the
determinant in a tower. -/
theorem mk_projectiveDeterminant_restrictScalars (M : Type*) [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [Module.Finite S M] [Module.Projective S M]
    [Module.Finite R M] [Module.Projective R M] :
    Pic.mk R (projectiveDeterminant R M) = relNorm R (Pic.mk S (projectiveDeterminant S M)) *
      Pic.mk R (projectiveDeterminant R S) ^ finrank S M := by
  rw [← ClassGroup.equivPic_steinitzClass_eq_mk_projectiveDeterminant (A := R) M,
    ← ClassGroup.equivPic_steinitzClass_eq_mk_projectiveDeterminant (A := R) S,
    ← ClassGroup.equivPic_steinitzClass_eq_mk_projectiveDeterminant (A := S) M,
    relNorm_equivPic, steinitzClass_restrictScalars R (S := S) M, map_mul, map_pow]

/-- **The norm of a line by determinants.** The norm of an invertible `S`-module `L` is
`det_R(L) · det_R(S)⁻¹`. -/
theorem relNorm_mk (L : Type*) [AddCommGroup L] [Module R L] [Module S L] [IsScalarTower R S L]
    [Module.Invertible S L] [Module.Finite R L] [Module.Projective R L] :
    relNorm R (Pic.mk S L) =
      Pic.mk R (projectiveDeterminant R L) * (Pic.mk R (projectiveDeterminant R S))⁻¹ := by
  have hL : finrank S L = 1 := by
    have h := Module.Invertible.rankAtStalk_eq_one (R := S) (M := L) ⊥
    rwa [rankAtStalk_eq_finrank_of_isDomain] at h
  rw [mk_projectiveDeterminant_restrictScalars R (S := S) L, hL, pow_one, mul_inv_cancel_right,
    mk_projectiveDeterminant_of_invertible]

/-- The norm of the extension `S ⊗ M` of an invertible `R`-module `M` is the `d`-th power of `M`,
for `d` the rank of `S` over `R`. -/
@[simp]
theorem relNorm_mk_tensorProduct (M : Type*) [AddCommGroup M] [Module R M]
    [Module.Invertible R M] :
    relNorm R (Pic.mk S (S ⊗[R] M)) = Pic.mk R M ^ finrank R S := by
  have h := rankAtStalk_eq_finrank_of_isDomain (R := R) S
  rw [relNorm_mk, mk_projectiveDeterminant_tensorProduct h
      (Module.Invertible.rankAtStalk_eq_one (R := R) (M := M)), pow_one,
    mk_projectiveDeterminant_of_invertible M, mul_inv_cancel_comm]

/-- **Extending a line and taking its norm** is the `d`-th power map of `Pic R`, for `d` the rank of
`S` over `R`. -/
theorem relNorm_mapAlgebra (L : Pic R) : relNorm R (mapAlgebra R S L) = L ^ finrank R S := by
  rw [mapAlgebra_apply, relNorm_mk_tensorProduct, mk_eq_self]

/-- The norm of the trivial extension `R → R` is the identity. -/
@[simp]
theorem relNorm_self : relNorm R (S := R) = MonoidHom.id (Pic R) := by
  ext L
  have h := relNorm_mapAlgebra R (S := R) L
  rwa [mapAlgebra_self_apply, finrank_self, pow_one] at h

/-- The relative norm of the class of an invertible `S`-module `L` is represented by the norm
`Hom_R(⋀ᵈ S, ⋀ᵈ L)` of `L`, for `d` the rank of `S` over `R`. -/
theorem nonempty_relNorm_linearEquiv_moduleNorm (L : Type*) [AddCommGroup L] [Module R L]
    [Module S L] [IsScalarTower R S L] [Module.Invertible S L] :
    Nonempty (relNorm R (Pic.mk S L) ≃ₗ[R] ModuleNorm R S (finrank R S) L) := by
  have h := rankAtStalk_eq_finrank_of_isDomain (R := R) S
  have hL (p) : rankAtStalk (R := R) L p = finrank R S := by
    rw [Module.Invertible.rankAtStalk_eq_rankAtStalk_algebra (S := S), h]
  have := Module.Finite.trans (R := R) S L
  have := Module.Projective.trans R S L
  have := exteriorPower.invertible_of_rankAtStalk_eq h
  have := exteriorPower.invertible_of_rankAtStalk_eq hL
  have := ModuleNorm.invertible (L := L) h
  refine (Pic.mk_eq_iff.mp ?_).map LinearEquiv.symm
  rw [relNorm_mk, mul_comm, ← Pic.mk_dual, ← Pic.mk_tensor, Pic.mk_eq_mk_iff]
  -- `Hom(⋀ᵈ S, ⋀ᵈ L) ≃ (⋀ᵈ S)ᵛ ⊗ ⋀ᵈ L`, and the determinant line in rank `d` is `⋀ᵈ`
  exact ⟨(ModuleNorm.toHom R S _ L).trans ((dualTensorHomEquiv R _ _).symm.trans
    (TensorProduct.congr (LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank h)).dualMap
      (LinearEquiv.ofEq _ _ (projectiveDeterminant_constantRank hL)).symm))⟩

end CommRing.Pic
