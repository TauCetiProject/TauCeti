/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Projective.RestrictScalars
public import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Projectivity over central idempotent corners

For a central idempotent `e` of a semiring `R`, compression is a surjective homomorphism
`R → eRe`. The regular module of `eRe`, restricted along compression, is an `R`-linear retract
of `R`, and hence projective. Consequently a module over `eRe` is projective precisely
when its restriction along compression is projective over `R`.

This comparison also applies to polynomial coefficient rings cut out by constant central
idempotents. It allows projectivity of a summand supported on one central block to be
expressed over that block's own coefficient ring.

Independently of centrality, the corner `eAe` of an algebra that is projective over a scalar
ring is projective over it (`IsIdempotentElem.projective_corner`), being a retract of `A`.
-/

public section

namespace TauCeti

/-- A two-sided corner is projective over the scalars whenever the ambient algebra is. -/
theorem projective_cornerSubmodule (R : Type*) [Semiring R] {A : Type*}
    [NonUnitalSemiring A] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Module.Projective R A] {e f : A} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    Module.Projective R (cornerSubmodule R e f) := by
  have h := isProj_mulLeftRight_cornerSubmodule R he hf
  exact Module.Projective.of_split (cornerSubmodule R e f).subtype h.codRestrict
    (LinearMap.ext fun x ↦ h.codRestrict_apply_cod x)

end TauCeti

namespace IsIdempotentElem

variable {R : Type*} [Semiring R] {e : R} (he : IsIdempotentElem e) (hc : IsMulCentral e)

/-- The regular module of a central corner, restricted along compression, is projective
over the ambient semiring. -/
theorem projective_compHom_corner :
    letI := he.cornerCompHomModule hc
    Module.Projective R he.Corner := by
  let _ := he.cornerCompHomModule hc
  let f := (he.compressAlgHom ℕ hc).toRingHom
  let i : he.Corner →ₗ[R] R :=
    { toFun := Subtype.val
      map_add' := Corner.val_add
      map_smul' := fun r x => by
        simpa only [RingHom.id_apply, smul_eq_mul] using
          he.cornerCompHomModule_val_smul hc r x }
  let p := Module.compHom.toLinearMap f
  exact Module.Projective.of_split i p
    (LinearMap.ext fun x => he.compressAlgHom_val ℕ hc x)

/-- A module over a central corner with a compatible ambient action is projective over
that corner if and only if it is projective over the ambient semiring. No finiteness or
nonzero assumption on the semiring, idempotent, or module is required. -/
theorem projective_corner_iff (M : Type*) [AddCommMonoid M] [Module he.Corner M]
    [Module R M] [letI := he.cornerCompHomModule hc; IsScalarTower R he.Corner M] :
    Module.Projective R M ↔ Module.Projective he.Corner M := by
  let _ := he.cornerCompHomModule hc
  let _ : IsScalarTower R he.Corner he.Corner := SMul.comp.isScalarTower _
  constructor
  · intro _
    apply Module.Projective.of_surjective_smul (R := R)
    intro x
    obtain ⟨r, hr⟩ := he.compressAlgHom_surjective ℕ hc x
    exact ⟨r, (mul_one (he.compressAlgHom ℕ hc r)).trans hr⟩
  · intro _
    let _ := he.projective_compHom_corner hc
    exact Module.Projective.trans R he.Corner M

/-- **The corner of a projective algebra is projective**: `eAe` is a direct summand of `A` as an
`R`-module, the compression `x ↦ e * x * e` retracting the inclusion. Neither centrality of `e`
nor a unit of `A` is needed. -/
instance projective_corner {A : Type*} [NonUnitalSemiring A] {e : A} (he : IsIdempotentElem e)
    {R : Type*} [Semiring R] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Module.Projective R A] : Module.Projective R he.Corner :=
  .of_split he.cornerValLinearMap he.compressLinearMap he.compressLinearMap_comp_cornerValLinearMap

end IsIdempotentElem
