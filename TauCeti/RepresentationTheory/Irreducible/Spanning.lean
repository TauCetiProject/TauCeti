/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.LinearAlgebra.Matrix.Spanning
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.OfGL

/-!
# Irreducibility of the reductions of a spanning matrix representation

If the image of a monoid homomorphism `u : M →* M_n(R)` spans the matrix algebra `M_n(R)`, then
for every ring homomorphism `f : R →+* k` to a field the representation `g ↦ (u g).map f` of `M`
on `kⁿ` is irreducible, for `n` nonempty: its image spans `M_n(k)`
(`Matrix.span_range_map_eq_top`), and a monoid acting through a spanning image acts irreducibly
(`AlgHom.isIrreducible_toMonoidHom_comp_of_span_eq_top`). Since spanning survives every extension
of `k`, the reduction is even absolutely irreducible. For `R` local and `f` the residue map this
is the absolute irreducibility of the residual representation.

## Main results

* `MonoidHom.isIrreducible_map_of_span_range_eq_top`: a spanning `u : M →* M_n(R)` has
  irreducible reductions along every ring homomorphism to a field.
* `MonoidHom.isIrreducible_ofGL_map_of_span_range_eq_top`: the same for a homomorphism
  `ρ : M →* GL_n(R)` whose values span `M_n(R)`, stated with `Representation.ofGL`.

## Provenance

Adapted from `New.Selmer.eq_bot_or_eq_top_of_span_eq_top` in
`src/Lib/GaloisRep/Pseudocharacter/Pseudorepresentations.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module Submodule

namespace MonoidHom

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

/-- **A spanning image has absolutely irreducible reductions.** If the image of a monoid
homomorphism `u : M →* M_n(R)` spans `M_n(R)`, then for every ring homomorphism `f : R →+* k` to a
field and `n` nonempty, the representation `g ↦ (u g).map f` of `M` on `kⁿ` is irreducible: its
image spans `M_n(k)` (`Matrix.span_range_map_eq_top`), so it stays irreducible after any extension
of `k`. For `R` local and `f` the residue map this is the absolute irreducibility of the residual
representation. -/
theorem isIrreducible_map_of_span_range_eq_top {M k : Type*} [Monoid M] [Field k] [Nonempty n]
    (u : M →* Matrix n n R) (hu : span R (Set.range u) = ⊤) (f : R →+* k) :
    Representation.IsIrreducible
      (((Matrix.toLinAlgEquiv' (R := k) (n := n)).toAlgHom : Matrix n n k →* End k (n → k)).comp
        ((f.mapMatrix (m := n)).toMonoidHom.comp u)) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := n)).toAlgHom.isIrreducible_toMonoidHom_comp_of_span_eq_top
    (Matrix.toLinAlgEquiv' (R := k) (n := n)).surjective
    ((f.mapMatrix (m := n)).toMonoidHom.comp u)
    (Matrix.span_range_map_eq_top f hu)

/-- **A spanning image in `GL_n` has absolutely irreducible reductions.** If the values of a monoid
homomorphism `ρ : M →* GL_n(R)` span `M_n(R)`, then for every ring homomorphism `f : R →+* k` to a
field and `n` nonempty, the representation of `M` on `kⁿ` given by `ρ` followed by `f` is
irreducible. This is `MonoidHom.isIrreducible_map_of_span_range_eq_top` for the underlying
matrices of `ρ`. -/
theorem isIrreducible_ofGL_map_of_span_range_eq_top {R M k : Type*} [CommRing R] [Monoid M]
    [Field k] [Nonempty n] (ρ : M →* Matrix.GeneralLinearGroup n R)
    (hρ : span R (Set.range fun g ↦ (ρ g : Matrix n n R)) = ⊤) (f : R →+* k) :
    (Representation.ofGL ((Matrix.GeneralLinearGroup.map f).comp ρ)).IsIrreducible := by
  convert isIrreducible_map_of_span_range_eq_top ((Units.coeHom (Matrix n n R)).comp ρ) hρ f
    using 1
  ext g : 1
  refine LinearMap.ext fun v ↦ ?_
  rw [Representation.ofGL_apply, MonoidHom.comp_apply,
    Matrix.GeneralLinearGroup.val_map_apply]
  simp

end MonoidHom
