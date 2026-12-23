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
For right modules, projectivity over `R` through compression gives projectivity over the corner
(`IsIdempotentElem.projective_op_corner_of_projective_compHom`).
-/

public section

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

/-- Right-module form of `IsIdempotentElem.projective_corner_iff`: a right module over a central
corner `eRe` is projective over it as soon as it is projective as a right `R`-module, `R`
acting through compression. -/
theorem projective_op_corner_of_projective_compHom (M : Type*) [AddCommMonoid M]
    [Module he.Cornerᵐᵒᵖ M]
    (h : letI := Module.compHom M (he.compressAlgHom ℕ hc).toRingHom.op
      Module.Projective Rᵐᵒᵖ M) :
    Module.Projective he.Cornerᵐᵒᵖ M := by
  let f := (he.compressAlgHom ℕ hc).toRingHom.op
  let _ : Module Rᵐᵒᵖ he.Cornerᵐᵒᵖ := Module.compHom _ f
  let _ : Module Rᵐᵒᵖ M := Module.compHom _ f
  have : IsScalarTower Rᵐᵒᵖ he.Cornerᵐᵒᵖ he.Cornerᵐᵒᵖ := ⟨fun z x y => mul_assoc (f z) x y⟩
  have : IsScalarTower Rᵐᵒᵖ he.Cornerᵐᵒᵖ M := ⟨fun z x y => mul_smul (f z) x y⟩
  refine .of_surjective_smul (R := Rᵐᵒᵖ) fun s => ⟨MulOpposite.op s.unop.val, ?_⟩
  beta_reduce
  rw [MulAction.compHom_smul_def, smul_eq_mul, mul_one]
  exact MulOpposite.unop_injective (he.compressAlgHom_val ℕ hc s.unop)

/-- **The corner of a projective algebra is projective**: `eAe` is a direct summand of `A` as an
`R`-module, the compression `x ↦ e * x * e` retracting the inclusion. Neither centrality of `e`
nor a unit of `A` is needed. -/
instance projective_corner {A : Type*} [NonUnitalSemiring A] {e : A} (he : IsIdempotentElem e)
    {R : Type*} [Semiring R] [Module R A] [SMulCommClass R A A] [IsScalarTower R A A]
    [Module.Projective R A] : Module.Projective R he.Corner :=
  .of_split he.cornerValLinearMap he.compressLinearMap he.compressLinearMap_comp_cornerValLinearMap

end IsIdempotentElem
