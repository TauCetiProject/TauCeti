/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Parameters.Holonomy
public import TauCeti.RepresentationTheory.KLR.Rescale

/-!
# Quiver Hecke algebras of rescaled parameters

When the parameters `P'` are a rescaling of `P`, the rescaling of dots and crossings
`TauCeti.KLR.QuiverHeckeAlgebra.rescaleAlgEquiv` identifies the two quiver Hecke algebras. The
classification of parameters up to rescaling
(`TauCeti.KLR.Parameters.exists_rescale_eq_iff_ratioClass_eq`,
`TauCeti.KLR.Parameters.exists_rescale_eq_of_isFiniteType`) therefore shows that the algebra does
not depend on the choice of homogeneous parameters in two situations, over every commutative ring
and for every number of strands:

* for a simply laced datum, it depends only on the class of the leading ratios `t i j / t j i` in
  the first cohomology `H¹(Γ, kˣ)` of the Dynkin diagram;
* in finite type, all homogeneous choices give isomorphic algebras.

Without any homogeneity assumption, multiplying the parameter polynomials by units `c s(i, j)`
depending on unordered pairs gives an isomorphic algebra, `R(cQ) ≅ R(Q)`, since this scaling is a
rescaling of the crossings alone. In particular Brundan's primed parameters, with
`Q' i j = (t i j * t j i)⁻¹ Q i j`, give an isomorphic algebra.

## Main results

* `TauCeti.KLR.QuiverHeckeAlgebra.nonempty_algEquiv_of_ratioClass_eq`: for a simply laced datum,
  homogeneous parameters whose leading ratios have the same class give isomorphic algebras.
* `TauCeti.KLR.QuiverHeckeAlgebra.nonempty_algEquiv_of_isFiniteType`: **in finite type, all
  homogeneous parameters give isomorphic quiver Hecke algebras.**
* `TauCeti.KLR.QuiverHeckeAlgebra.nonempty_algEquiv_scale`: `R(cQ) ≅ R(Q)` for units `c s(i, j)`
  depending on unordered pairs.
* `TauCeti.KLR.QuiverHeckeAlgebra.nonempty_algEquiv_primed`: Brundan's primed parameters give an
  isomorphic quiver Hecke algebra.

## References

* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  final section.
* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §2, for the primed parameters.
-/

public section

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I k : Type*} [CommRing k] [Fintype I] [DecidableEq I] {A : SymmetrizableDatum I}
  {P P' : Parameters A k}

/-- **For a simply laced datum, homogeneous parameters whose leading ratios have the same class in
the first cohomology of the Dynkin diagram give isomorphic quiver Hecke algebras.** -/
theorem nonempty_algEquiv_of_ratioClass_eq (hA : A.cartan.IsSimplyLaced) (hP : P.IsHomogeneous)
    (hP' : P'.IsHomogeneous) (h : P.ratioClass = P'.ratioClass) (n : ℕ) :
    Nonempty (QuiverHeckeAlgebra P n ≃ₐ[k] QuiverHeckeAlgebra P' n) :=
  have ⟨_, _, hμκ⟩ := (Parameters.exists_rescale_eq_iff_ratioClass_eq hA hP hP').mpr h
  ⟨(rescaleAlgEquiv hμκ).symm⟩

/-- **In finite type, all homogeneous parameters give isomorphic quiver Hecke algebras**, over every
commutative ring. -/
theorem nonempty_algEquiv_of_isFiniteType (hF : IsFiniteType A.cartan) (hP : P.IsHomogeneous)
    (hP' : P'.IsHomogeneous) (n : ℕ) :
    Nonempty (QuiverHeckeAlgebra P n ≃ₐ[k] QuiverHeckeAlgebra P' n) :=
  have ⟨_, _, hμκ⟩ := Parameters.exists_rescale_eq_of_isFiniteType hF hP hP'
  ⟨(rescaleAlgEquiv hμκ).symm⟩

/-- **Multiplying the parameter polynomials by units on unordered pairs gives an isomorphic
quiver Hecke algebra**, `R(cQ) ≅ R(Q)` for units `c s(i, j)` depending on unordered pairs, over
every commutative ring and for all parameters: the scaling is a rescaling of the crossings
alone. -/
theorem nonempty_algEquiv_scale (c : Sym2 I → kˣ) (n : ℕ) :
    Nonempty (QuiverHeckeAlgebra (P.scale c) n ≃ₐ[k] QuiverHeckeAlgebra P n) :=
  have ⟨_, hκ⟩ := P.exists_rescale_eq_scale c
  ⟨rescaleAlgEquiv hκ⟩

/-- **Brundan's primed parameters give an isomorphic quiver Hecke algebra**, over every
commutative ring and for all parameters. The isomorphism
`rescaleAlgEquiv P.rescale_inv_t_eq_primed` fixes the idempotents and the dots, and multiplies
`ψ_r e(i)` by `(t (i r) (i (r+1)))⁻¹` when the two colours differ. -/
theorem nonempty_algEquiv_primed (n : ℕ) :
    Nonempty (QuiverHeckeAlgebra P.primed n ≃ₐ[k] QuiverHeckeAlgebra P n) := by
  obtain ⟨c, hc⟩ := P.exists_scale_eq_primed
  rw [← hc]
  exact nonempty_algEquiv_scale c n

end TauCeti.KLR.QuiverHeckeAlgebra
