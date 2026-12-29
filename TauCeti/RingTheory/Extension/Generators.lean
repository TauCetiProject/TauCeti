/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.Smooth.Basic

/-!
# Families of generators: extensionality, base change and extension of scalars

Let `P` be a family of generators of an `R`-algebra `S`, that is, a surjection `R[ι] → S`.

## Main results

* `Algebra.Generators.algHom_ext`: two `R`-algebra homomorphisms out of `S` agreeing on the
  generators of `P` are equal.
* `Algebra.Generators.algebraMap_baseChange_map`: the base change of `P` along `R → T` is
  compatible with `P`: on polynomials with coefficients in `R`, the map `T[ι] → T ⊗[R] S` is
  `R[ι] → S` followed by `S → T ⊗[R] S`.
* `Algebra.Generators.extendScalars_σ`: for a tower `R → T → S`, the section `S → T[ι]` of
  `P.extendScalars T` is the section of `P` followed by `R[ι] → T[ι]`.
* `Algebra.FiniteType.exists_extension_formallySmooth`: an algebra of finite type has a formally
  smooth presentation of finite type.
-/

public section

open MvPolynomial TensorProduct

universe u

namespace Algebra.Generators

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] (P : Generators R S ι)

/-- The ring of the presentation given by a family of generators, a polynomial ring over `R`, is
formally smooth over `R`. -/
instance formallySmooth_toExtension_ring : FormallySmooth R P.toExtension.Ring :=
  inferInstanceAs (FormallySmooth R (MvPolynomial ι R))

/-- Two `R`-algebra homomorphisms out of `S` that agree on the generators of `P` are equal. -/
theorem algHom_ext {T : Type*} [Semiring T] [Algebra R T] {f g : S →ₐ[R] T}
    (h : ∀ i, f (P.val i) = g (P.val i)) : f = g :=
  (AlgHom.cancel_right P.aeval_val_surjective).1 <| MvPolynomial.algHom_ext fun i ↦ by simp [h]

/-- The base change `T[ι] → T ⊗[R] S` of generators `P` of `S` extends `R[ι] → S`: on
polynomials with coefficients in `R`, it is `R[ι] → S` followed by `S → T ⊗[R] S`. -/
theorem algebraMap_baseChange_map (T : Type*) [CommRing T] [Algebra R T] (x : P.Ring) :
    algebraMap (P.baseChange T).Ring (T ⊗[R] S) (map (algebraMap R T) x) =
      Algebra.TensorProduct.includeRight (algebraMap P.Ring S x) := by
  simp [algebraMap_apply, aeval_map_algebraMap, comp_aeval_apply, funext (baseChange_val T P)]

/-- Let `R → T → S` be a tower of algebras. The section `S → T[ι]` of the generators
`P.extendScalars T` of `S` over `T` is the section `S → R[ι]` of `P` followed by `R[ι] → T[ι]`. -/
theorem extendScalars_σ (T : Type*) [CommRing T] [Algebra R T] [Algebra T S] [IsScalarTower R T S]
    (x : S) : (P.extendScalars T).σ x = map (algebraMap R T) (P.σ x) :=
  -- This is how `Algebra.Generators.extendScalars` defines its section.
  (rfl)

end Algebra.Generators

/-- An algebra of finite type has a formally smooth presentation of finite type: a polynomial ring
in finitely many variables. -/
theorem Algebra.FiniteType.exists_extension_formallySmooth (R : Type u) (S : Type*) [CommRing R]
    [CommRing S] [Algebra R S] [FiniteType R S] :
    ∃ P : Extension.{u} R S, FormallySmooth R P.Ring ∧ FiniteType R P.Ring := by
  obtain ⟨n, f, hf⟩ := FiniteType.iff_quotient_mvPolynomial''.mp ‹FiniteType R S›
  exact ⟨.ofSurjective f hf, inferInstanceAs (FormallySmooth R (MvPolynomial (Fin n) R)),
    inferInstanceAs (FiniteType R (MvPolynomial (Fin n) R))⟩
