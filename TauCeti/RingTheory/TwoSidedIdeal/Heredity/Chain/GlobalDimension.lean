/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.GlobalDimension.AdditiveGenerator
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Basic
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Basic
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.Algebra.Category.FGModuleCat.End
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Logic.Small.Opposite
import TauCeti.RingTheory.Jacobson.MulOpposite
import TauCeti.RingTheory.Jacobson.Semiprimary
import TauCeti.RingTheory.Morita.GlobalDimension
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Length
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Opposite
import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Loewy
import TauCeti.RingTheory.TwoSidedIdeal.Projective

/-!
# Heredity chains for semiprimary rings of global dimension at most two

Every semiprimary ring of global dimension at most two admits a full finite heredity chain
(`TauCeti.hasHeredityChain_of_globalDimension_le_two`). Over a nonzero semiprimary ring `A` of
global dimension at most two, a primitive idempotent `e` minimizing the Loewy length of `Ae`
generates a nonzero left heredity ideal `J = AeA`
(`TauCeti.exists_isPrimitiveIdempotent_isLeftHeredity`).
Because `J` is idempotent and projective as a left `A`-module, the quotient `A ⧸ J` again has
global dimension at most two (`TwoSidedIdeal.IsLeftHeredity.globalDimension_quotient_le`) and
remains semiprimary (`TwoSidedIdeal.Quotient.isSemiprimaryRing`). Inducting on the number of
simple classes via `TauCeti.hasHeredityChain_of_step` yields a full heredity chain.

By left-right symmetry of semiprimarity and heredity chains, the same conclusion holds when the
right global dimension is at most two
(`TauCeti.hasHeredityChain_of_globalDimension_mulOpposite_le_two`).
In particular, the endomorphism ring of an additive generator in a preadditive category with finite
biproducts and kernels admits a full heredity chain whenever its opposite is Artinian
(`TauCeti.IsAdditiveGenerator.hasHeredityChain_end`), and hence the Auslander algebra
`Module.End A M` of an additive generator `M` of `mod A` over an Artin algebra `A` admits a full
heredity chain (`TauCeti.IsAdditiveGenerator.hasHeredityChain_moduleEnd`).

## Main results

* `TwoSidedIdeal.IsLeftHeredity.globalDimension_quotient_le`: quotienting by a left heredity ideal
  does not increase the left global dimension.
* `TauCeti.hasHeredityChain_of_globalDimension_le_two`: **Dlab–Ringel, Theorem 2**: every
  semiprimary ring of left global dimension at most two admits a full heredity chain.
* `TauCeti.hasHeredityChain_of_globalDimension_mulOpposite_le_two`: opposite-ring version for
  right global dimension at most two.
* `TauCeti.IsAdditiveGenerator.hasHeredityChain_end` and
  `TauCeti.IsAdditiveGenerator.hasHeredityChain_moduleEnd`: endomorphism rings of additive
  generators (in particular, Auslander algebras over Artin algebras) admit a full heredity chain.

## References

* V. Dlab and C. M. Ringel,
  [*Quasi-hereditary algebras*](https://noah.nrw/ubbihs/download/pdf/5107513),
  Illinois J. Math. 33 (1989), 280–291, Theorem 2, pp. 282–283.
* V. Dlab and C. M. Ringel, *Auslander algebras as quasi-hereditary algebras*,
  J. London Math. Soc. (2) 39 (1989), 457–466.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace TwoSidedIdeal

variable {A : Type u} [Ring A]

/-- Passing to the quotient by a left heredity ideal does not increase the left global dimension. -/
theorem IsLeftHeredity.globalDimension_quotient_le [Small.{v} A] {J : TwoSidedIdeal A}
    (hJ : J.IsLeftHeredity) :
    TauCeti.globalDimension.{v} (A ⧸ J) ≤ TauCeti.globalDimension.{v} A :=
  haveI := hJ.projective
  J.globalDimension_quotient_le hJ.idempotent

end TwoSidedIdeal

namespace TauCeti

variable {A : Type u} [Ring A]

/-- **Dlab–Ringel, Theorem 2.** Every semiprimary ring of left global dimension at most two admits
a full finite heredity chain. This includes the zero ring and all semiprimary rings of global
dimension zero or one. -/
theorem hasHeredityChain_of_globalDimension_le_two [IsSemiprimaryRing A] [Small.{v} A]
    (hd : globalDimension.{v} A ≤ 2) : HasHeredityChain A := by
  rw [globalDimension_eq_globalDimension.{v, u}] at hd
  refine hasHeredityChain_of_step (P := fun I : TwoSidedIdeal A ↦ globalDimension.{u} (A ⧸ I) ≤ 2)
    ((TwoSidedIdeal.Quotient.quotientBotEquiv A).globalDimension_eq.trans_le hd) ?_
  intro I hI hne
  have : Nontrivial (A ⧸ I) := TwoSidedIdeal.Quotient.nontrivial_iff.mpr hne
  obtain ⟨e, _, hneU, hU⟩ := exists_isPrimitiveIdempotent_isLeftHeredity hI
  let U : TwoSidedIdeal (A ⧸ I) := TwoSidedIdeal.span {e}
  let J : TwoSidedIdeal A := U.comap (TwoSidedIdeal.Quotient.mk I)
  have hstep : TwoSidedIdeal.IsHeredityStep I J := TwoSidedIdeal.isHeredityStep_comap_mk hneU hU
  have hmap : J.map (TwoSidedIdeal.Quotient.mk I) = U := by
    simpa only [TwoSidedIdeal.Quotient.comapMkRelIso_symm_apply,
      TwoSidedIdeal.Quotient.comapMkRelIso_apply] using
      (TwoSidedIdeal.Quotient.comapMkRelIso I).symm_apply_apply U
  have heq : ((A ⧸ I) ⧸ U) ≃+* (A ⧸ J) :=
    (TwoSidedIdeal.quotEquivOfEq hmap.symm).trans
      (TwoSidedIdeal.Quotient.quotientQuotientEquivQuotient hstep.lt.le)
  refine ⟨J, hstep, ?_⟩
  calc
    globalDimension.{u} (A ⧸ J) = globalDimension.{u} ((A ⧸ I) ⧸ U) := heq.symm.globalDimension_eq
    _ ≤ globalDimension.{u} (A ⧸ I) := hU.globalDimension_quotient_le
    _ ≤ 2 := hI

/-- Every semiprimary ring of right global dimension at most two admits a full finite heredity
chain. -/
theorem hasHeredityChain_of_globalDimension_mulOpposite_le_two [IsSemiprimaryRing A] [Small.{v} A]
    (hd : globalDimension.{v} Aᵐᵒᵖ ≤ 2) : HasHeredityChain A :=
  hasHeredityChain_mulOpposite_iff.mp (hasHeredityChain_of_globalDimension_le_two hd)

/-- If `M` is an additive generator of a preadditive category with finite biproducts and kernels
and `(End M)ᵐᵒᵖ` is Artinian, then `End M` admits a full finite heredity chain. -/
theorem IsAdditiveGenerator.hasHeredityChain_end {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] [HasKernels C] {M : C} (hM : IsAdditiveGenerator M)
    [IsArtinianRing (End M)ᵐᵒᵖ] : HasHeredityChain (End M) := by
  have : IsSemiprimaryRing (End M) := (isSemiprimaryRing_mulOpposite_iff (End M)).mp inferInstance
  exact hasHeredityChain_of_globalDimension_mulOpposite_le_two.{v, v}
    (hM.globalDimension_mulOpposite_end_le_two.{v})

open scoped ModuleCat.Algebra in
/-- The endomorphism ring of an additive generator of `mod A`, for an Artin algebra `A`, admits a
full finite heredity chain. -/
theorem IsAdditiveGenerator.hasHeredityChain_moduleEnd (R : Type u) [CommRing R] [IsArtinianRing R]
    {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A]
    {M : FGModuleCat.{w} A} (hM : IsAdditiveGenerator M) :
    HasHeredityChain (Module.End A M.obj) := by
  have : IsNoetherianRing A := isNoetherian_of_tower R inferInstance
  have : Module.Finite R (End M) := Module.Finite.equiv End.linearEquiv.symm
  have : Module.Finite R (End M)ᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv R)
  have : IsArtinianRing (End M)ᵐᵒᵖ := IsArtinianRing.of_finite R (End M)ᵐᵒᵖ
  exact (FGModuleCat.endRingEquiv M).hasHeredityChain hM.hasHeredityChain_end

end TauCeti
