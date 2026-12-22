/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.LieRinehartAlgebra.EnvelopingAlgebra.Module
public import TauCeti.RingTheory.Connection.Flat

/-!
# Flat connections as modules over the enveloping algebra of the derivations

A Kähler-valued connection on an `A`-module `M` that is flat in the bracket form
(`TauCeti.ModuleConnection.IsFlat`) is a representation on `M` of the Lie–Rinehart algebra
`Derivation R A A`. Hence it makes `M` a module over the enveloping algebra
`V(A, Derivation R A A)`: elements of `A` act by the scalar multiplication of `M` and a derivation
acts by the covariant derivative along it. For the connection `d` on `A` this is the standard action
of the enveloping algebra on `A`.

## Main definitions

* `TauCeti.ModuleConnection.IsFlat.representation`: the representation of `Derivation R A A` given
  by a flat connection.
* `TauCeti.ModuleConnection.IsFlat.envelopingAlgebraModule`: the resulting module structure over the
  enveloping algebra.

## References

* G. S. Rinehart, *Differential forms on general commutative algebras*, Trans. Amer. Math. Soc.
  108 (1963), 195–222, Section 2.
-/

public section

noncomputable section

namespace TauCeti.ModuleConnection

open TauCeti.LieRinehartAlgebra TauCeti.LieRinehartAlgebra.EnvelopingAlgebra

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  {c : ModuleConnection (KaehlerDifferential.D R A) M}

/-- The representation of the Lie–Rinehart algebra `Derivation R A A` given by the covariant
derivative of a flat connection. -/
def IsFlat.representation (hc : c.IsFlat) : Representation R A (Derivation R A A) M where
  toLieHom := hc.evalDerivationLieHom
  toLieHom_smul a D := by simp only [evalDerivationLieHom_apply, map_smul]
  toLieHom_apply_smul D a m := by
    rw [hc.evalDerivationLieHom_apply, evalDerivation_leibniz, Derivation.bracket_eq_fun]

@[simp]
theorem IsFlat.representation_toLieHom_apply (hc : c.IsFlat) (D : Derivation R A A) :
    hc.representation.toLieHom D = c.evalDerivation D :=
  hc.evalDerivationLieHom_apply D

/-- A flat connection on `M` makes `M` a module over the enveloping algebra of the Lie–Rinehart
algebra `Derivation R A A`. -/
abbrev IsFlat.envelopingAlgebraModule (hc : c.IsFlat) :
    Module (EnvelopingAlgebra R A (Derivation R A A)) M :=
  hc.representation.module

/-- In the module structure given by a flat connection, elements of `A` act by the scalar
multiplication of `M`. -/
theorem IsFlat.envelopingAlgebraModule_ιAlg_smul (hc : c.IsFlat) (a : A) (m : M) :
    letI := hc.envelopingAlgebraModule
    ιAlg R A (Derivation R A A) a • m = a • m :=
  hc.representation.module_ιAlg_smul a m

/-- In the module structure given by a flat connection, a derivation acts by the covariant
derivative along it. -/
theorem IsFlat.envelopingAlgebraModule_ιLie_smul (hc : c.IsFlat) (D : Derivation R A A) (m : M) :
    letI := hc.envelopingAlgebraModule
    ιLie R A (Derivation R A A) D • m = c.evalDerivation D m := by
  rw [← hc.representation_toLieHom_apply]
  exact hc.representation.module_ιLie_smul D m

/-- The representation given by the connection `d` on `A` is the action of the derivations
on `A`. -/
@[simp]
theorem isFlat_moduleConnection_representation :
    (isFlat_moduleConnection (R := R) (A := A)).representation =
      Representation.self R A (Derivation R A A) := by
  ext D a
  rw [IsFlat.representation_toLieHom_apply, evalDerivation_moduleConnection,
    Representation.self_toLieHom_apply, Derivation.bracket_eq_fun, Derivation.coeFn_coe]

end TauCeti.ModuleConnection
