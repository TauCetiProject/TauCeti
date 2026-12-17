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

/-- The regular module of a central corner, restricted along compression, is projective
over the ambient semiring. -/
theorem projective_compHom_corner :
    let _ := Module.compHom he.Corner (he.compressAlgHom ℕ hc).toRingHom
    Module.Projective R he.Corner := by
  let f := (he.compressAlgHom ℕ hc).toRingHom
  let _ := Module.compHom he.Corner f
  let i : he.Corner →ₗ[R] R :=
    { toFun := Subtype.val
      map_add' := Corner.val_add
      map_smul' := fun r x => by
        rw [RingHom.id_apply, RingHom.toModule_smul f, Corner.val_mul]
        have hfr : (f r).val = e * r := he.val_compressAlgHom ℕ hc r
        rw [hfr, (hc.comm r).eq, mul_assoc, he.mul_corner_val]
        rfl }
  let p := Module.compHom.toLinearMap f
  exact Module.Projective.of_split i p
    (LinearMap.ext fun x => by
      exact (he.compressAlgHom_apply ℕ hc x.val).trans (he.compress_val x))

/-- A module over a central corner is projective if and only if its restriction along
compression to the ambient semiring is projective. No finiteness or nonzero assumption
on the semiring, idempotent, or module is required. -/
theorem projective_compHom_corner_iff (M : Type*) [AddCommMonoid M] [Module he.Corner M] :
    let _ := Module.compHom M (he.compressAlgHom ℕ hc).toRingHom
    Module.Projective R M ↔ Module.Projective he.Corner M := by
  let f := (he.compressAlgHom ℕ hc).toRingHom
  let _ := Module.compHom he.Corner f
  let _ := Module.compHom M f
  let _ : IsScalarTower R he.Corner he.Corner := SMul.comp.isScalarTower _
  let _ : IsScalarTower R he.Corner M := SMul.comp.isScalarTower _
  constructor
  · intro h
    let _ := h
    apply Module.Projective.of_surjective_smul (R := R)
    intro x
    obtain ⟨r, hr⟩ := he.compressAlgHom_surjective ℕ hc x
    exact ⟨r, (RingHom.toModule_smul f r 1).trans ((mul_one _).trans hr)⟩
  · intro h
    let _ := h
    let _ := he.projective_compHom_corner hc
    exact Module.Projective.trans R he.Corner M

end IsIdempotentElem
