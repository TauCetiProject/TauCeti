/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Rescale
public import TauCeti.RepresentationTheory.KLR.Parameters.Holonomy

/-!
# Cyclotomic quiver Hecke algebras of rescaled parameters

The rescaling of dots and crossings matches the cyclotomic ideals of every weight `Λ`
(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.rescaleAlgEquiv`), so the classification of parameters
up to rescaling applies to the cyclotomic quotients `R^Λ` as well, over every commutative ring.
So does the invariance under multiplying the parameter polynomials by units on unordered pairs of
colours, including Brundan's primed parameters.

## Main results

* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.nonempty_algEquiv_of_ratioClass_eq`: for a simply laced
  datum, homogeneous parameters whose leading ratios have the same class give isomorphic
  cyclotomic quotients.
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.nonempty_algEquiv_of_isFiniteType`: **in finite type,
  all homogeneous parameters give isomorphic cyclotomic quiver Hecke algebras.**
* `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.nonempty_algEquiv_scale` and
  `TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.nonempty_algEquiv_primed`: scaling the parameter
  polynomials by units on unordered pairs of colours, for instance passing to Brundan's primed
  parameters, gives isomorphic cyclotomic quotients.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotients.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups II*,
  final section.
* J. Brundan, *On the definition of Kac–Moody 2-category*, §2, for the primed parameters.
-/

public section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

variable {I k : Type*} [CommRing k] [Fintype I] [DecidableEq I] {A : SymmetrizableDatum I}
  {P P' : Parameters A k}

/-- **For a simply laced datum, homogeneous parameters whose leading ratios have the same class in
the first cohomology of the Dynkin diagram give isomorphic cyclotomic quiver Hecke algebras.** -/
theorem nonempty_algEquiv_of_ratioClass_eq (hA : A.cartan.IsSimplyLaced) (hP : P.IsHomogeneous)
    (hP' : P'.IsHomogeneous) (h : P.ratioClass = P'.ratioClass) (n : ℕ) (Λ : I → ℕ) :
    Nonempty (CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k] CyclotomicQuiverHeckeAlgebra P' n Λ) :=
  have ⟨_, _, hμκ⟩ := (Parameters.exists_rescale_eq_iff_ratioClass_eq hA hP hP').mpr h
  ⟨(rescaleAlgEquiv hμκ).symm⟩

/-- **In finite type, all homogeneous parameters give isomorphic cyclotomic quiver Hecke
algebras**, over every commutative ring and for every weight. -/
theorem nonempty_algEquiv_of_isFiniteType (hF : IsFiniteType A.cartan) (hP : P.IsHomogeneous)
    (hP' : P'.IsHomogeneous) (n : ℕ) (Λ : I → ℕ) :
    Nonempty (CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k] CyclotomicQuiverHeckeAlgebra P' n Λ) :=
  have ⟨_, _, hμκ⟩ := Parameters.exists_rescale_eq_of_isFiniteType hF hP hP'
  ⟨(rescaleAlgEquiv hμκ).symm⟩

/-- **Multiplying the parameter polynomials by units `c s(i, j)` depending on unordered pairs gives
isomorphic cyclotomic quiver Hecke algebras**, over every commutative ring, for all parameters and
every weight. -/
theorem nonempty_algEquiv_scale (c : Sym2 I → kˣ) (n : ℕ) (Λ : I → ℕ) :
    Nonempty (CyclotomicQuiverHeckeAlgebra (P.scale c) n Λ ≃ₐ[k]
      CyclotomicQuiverHeckeAlgebra P n Λ) :=
  have ⟨_, hκ⟩ := P.exists_rescale_eq_scale c
  ⟨rescaleAlgEquiv hκ⟩

/-- **Brundan's primed parameters give isomorphic cyclotomic quiver Hecke algebras**, over every
commutative ring, for all parameters and every weight. -/
theorem nonempty_algEquiv_primed (n : ℕ) (Λ : I → ℕ) :
    Nonempty (CyclotomicQuiverHeckeAlgebra P.primed n Λ ≃ₐ[k]
      CyclotomicQuiverHeckeAlgebra P n Λ) := by
  obtain ⟨c, hc⟩ := P.exists_scale_eq_primed
  rw [← hc]
  exact nonempty_algEquiv_scale c n Λ

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
