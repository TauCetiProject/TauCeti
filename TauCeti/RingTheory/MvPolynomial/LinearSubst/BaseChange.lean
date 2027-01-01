/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Finrank
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Base change of linear substitutions in homogeneous forms

Changing the coefficients of a form of degree `n` along a ring homomorphism `φ` commutes with
linear substitutions, once the entries of the matrix are changed along `φ` too. This is
`MvPolynomial.map_linearSubst` for the representation `MvPolynomial.linearSubstRep` on the forms of
degree `n` and the semilinear map `TauCeti.mapHomogeneousSubmodule` between them.

## Main results

* `TauCeti.mapHomogeneousSubmodule_linearSubstRep`: base change commutes with linear substitution.
-/

public section

open MvPolynomial MulOpposite

namespace TauCeti

/-- Changing coefficients along `φ` takes the substitution by `M` to the substitution by the matrix
`M.map φ`. -/
theorem mapHomogeneousSubmodule_linearSubstRep {σ R S : Type*} [Fintype σ] [DecidableEq σ]
    [CommSemiring R] [CommSemiring S] (φ : R →+* S) (n : ℕ) (M : Matrix σ σ R)
    (p : homogeneousSubmodule σ R n) :
    mapHomogeneousSubmodule φ n (linearSubstRep σ R n (op M) p) =
      linearSubstRep σ S n (op (M.map φ)) (mapHomogeneousSubmodule φ n p) :=
  Subtype.ext <| by simp [map_linearSubst]

end TauCeti
