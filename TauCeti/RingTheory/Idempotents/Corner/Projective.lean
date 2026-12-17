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
`R → eRe`. The regular module of `eRe`, restricted along compression, is a direct summand
of `R`, and hence projective. Consequently a module over `eRe` is projective precisely
when its restriction along compression is projective over `R`.

This comparison also applies to polynomial coefficient rings cut out by constant central
idempotents. It allows projectivity of a summand supported on one central block to be
expressed over that block's own coefficient ring.
-/

public section

namespace IsIdempotentElem

variable {R : Type*} [Semiring R] {e : R} (he : IsIdempotentElem e) (hc : IsMulCentral e)

/-- The ambient action on the corner obtained by restriction along compression. -/
abbrev cornerCompHomModule : Module R he.Corner :=
  Module.compHom he.Corner (he.compressAlgHom ℕ hc).toRingHom

/-- Compression scalars act on underlying corner elements by ambient multiplication. -/
@[simp]
theorem cornerCompHomModule_smul_val (r : R) (x : he.Corner) :
    letI := he.cornerCompHomModule hc
    (r • x).val = r * x.val := by
  let _ := he.cornerCompHomModule hc
  let f := (he.compressAlgHom ℕ hc).toRingHom
  have hfr : (f r).val = e * r := he.val_compressAlgHom ℕ hc r
  rw [RingHom.toModule_smul f, Corner.val_mul, hfr,
    (hc.comm r).eq, mul_assoc, he.mul_corner_val]

/-- Over a commutative semiring, the compression action equals the inherited corner action. -/
theorem cornerCompHomModule_eq {S : Type*} [CommSemiring S] {a : S}
    (ha : IsIdempotentElem a) (hac : IsMulCentral a) :
    ha.cornerCompHomModule hac = Corner.instModule := by
  apply Module.ext'
  intro r x
  exact Subtype.ext (ha.cornerCompHomModule_smul_val hac r x)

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
          he.cornerCompHomModule_smul_val hc r x }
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
    refine ⟨r, Subtype.ext ?_⟩
    rw [he.cornerCompHomModule_smul_val hc, Corner.val_one]
    rw [← hr, he.val_compressAlgHom ℕ hc, (hc.comm r).eq]
  · intro _
    let _ := he.projective_compHom_corner hc
    exact Module.Projective.trans R he.Corner M

end IsIdempotentElem
