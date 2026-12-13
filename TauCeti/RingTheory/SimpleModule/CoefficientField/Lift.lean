/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.QuotientCoefficients
public import TauCeti.RingTheory.SimpleModule.CoefficientField.Basic

/-!
# Lifting a simple monoid-algebra module to its coefficient field

Let `S` be a finite simple module over the monoid algebra `R[Δ]`, killed by a prime `ℓ`, and
let `I` be an ideal of `R` such that every element of `I` annihilates `S` through the algebra
map — as provided, for a suitable `I` with `R ⧸ I` a finite field of characteristic `ℓ`, by
`TauCeti.exists_isField_quotient_forall_algebraMap_smul_eq_zero`. The scalar action of `R` on
`S` then factors through the quotient `R ⧸ I`, and the whole monoid-algebra action lifts along
`R → R ⧸ I`: `S` carries a module structure over `(R ⧸ I)[Δ]`, namely
`Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)`, whose generators act exactly
as the original generators of `R[Δ]` do. With this structure `S` is still simple, and a group
element `z` that does not act as the identity on `S` over `R[Δ]` still does not over
`(R ⧸ I)[Δ]`: the lifted module satisfies the nontriviality condition on `z`.

The actions are assembled in the endomorphism ring over `ℤ`: recording both the scalar and
the group action as additive endomorphisms puts them in a single ring, where they commute,
without introducing an additional module structure over the base ring on `S`. The scalar
half of the assembly is stated for a general `R`-algebra `A`, at the same level of generality
as `TauCeti.centralScalarRingHom`. The general scalar layer lives in
`TauCeti/Algebra/Module/CentralScalar.lean`, and the lifted monoid-algebra action itself in
`TauCeti/Algebra/MonoidAlgebra/QuotientCoefficients.lean`; this file records the two
consequences for simple modules.

## Main definitions

* `TauCeti.coefficientFieldLiftHom`: the action of `(R ⧸ I)[Δ]` on `S` by additive
  endomorphisms, assembled from the factored scalar action and the group action. The lifted
  module structure on `S` is `Module.compHom S` of this homomorphism.
* `TauCeti.centralScalarIntRingHom` and `TauCeti.quotientScalarIntRingHom`: for a module `S`
  over an `R`-algebra `A`, the scalar action of `R` on `S` recorded in `Module.End ℤ S`, and
  its descent to `R ⧸ I` when `I` annihilates `S`.

## Main results

* `Ideal.coefficientFieldLift_smul_mapRingHom`: under the lifted module structure, the
  action of `(R ⧸ I)[Δ]` on `S` agrees with the original action of `R[Δ]` along
  `MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)`.
* `Ideal.isSimpleModule_monoidAlgebraQuotient`: the lifted module structure is simple.
* `TauCeti.exists_isField_quotient_monoidAlgebra_lift`: for a finite simple `R[Δ]`-module
  killed by `ℓ` on which `z` does not act as the identity, some quotient of `R` is a finite
  field of characteristic `ℓ` and the lifted `(R ⧸ I)[Δ]`-module structure on `S` is simple
  with `z` still not acting as the identity.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III (the coefficient field
  of a simple module in characteristic `ℓ`).
-/

public section

/-- **Simplicity of the lifted module.** With the `(R ⧸ I)[Δ]`-module structure on `S`
lifted along `R → R ⧸ I` — that is, `Module.compHom S
(TauCeti.coefficientFieldLiftHom R Δ S I hann)` — a simple `R[Δ]`-module `S` is simple as
an `(R ⧸ I)[Δ]`-module. -/
theorem Ideal.isSimpleModule_monoidAlgebraQuotient {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] [IsSimpleModule (MonoidAlgebra R Δ) S]
    (I : Ideal R) (hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0) :
    letI := Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)
    IsSimpleModule (MonoidAlgebra (R ⧸ I) Δ) S := by
  let := Module.compHom S (TauCeti.coefficientFieldLiftHom R Δ S I hann)
  have hσ : RingHomSurjective (MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I)) :=
    ⟨by
      rw [MonoidAlgebra.coe_mapRingHom]
      exact MonoidAlgebra.map_surjective _ Ideal.Quotient.mk_surjective⟩
  -- The identity is a semilinear map along `R[Δ] → (R ⧸ I)[Δ]`: by
  -- `Ideal.coefficientFieldLift_smul_mapRingHom`, the lifted action of every element of
  -- `R[Δ]` agrees with the original action, so simplicity transfers along the identity by
  -- `LinearMap.isSimpleModule_iff_of_bijective`.
  exact (LinearMap.isSimpleModule_iff_of_bijective
    (σ := MonoidAlgebra.mapRingHom Δ (Ideal.Quotient.mk I))
    ⟨⟨id, fun _ _ ↦ rfl⟩, fun a s ↦
      (Ideal.coefficientFieldLift_smul_mapRingHom I hann a s).symm⟩
    Function.bijective_id).mp inferInstance

namespace TauCeti

/-- **The coefficient field of a finite simple monoid-algebra module, with the lifted
action.** Let `S` be a finite simple module over the monoid algebra `R[Δ]`, killed by a prime
`ℓ`, and suppose `z : Δ` does not act as the identity on `S`. Then some ideal `I` of `R` has
`R ⧸ I` a finite field of characteristic `ℓ`, every element of `I` annihilates `S` through the
algebra map, the lifted `(R ⧸ I)[Δ]`-module structure on `S` is simple, and `z` does not act
as the identity for the lifted action either. -/
theorem exists_isField_quotient_monoidAlgebra_lift {R Δ S : Type*} [CommRing R] [Monoid Δ]
    [AddCommGroup S] [Module (MonoidAlgebra R Δ) S] [IsSimpleModule (MonoidAlgebra R Δ) S]
    [Finite S] {ℓ : ℕ} (hℓ : ℓ.Prime) (hkill : ∀ s : S, ℓ • s = 0) {z : Δ}
    (hz : ∃ s : S, MonoidAlgebra.of R Δ z • s ≠ s) :
    ∃ I : Ideal R, IsField (R ⧸ I) ∧ Finite (R ⧸ I) ∧ CharP (R ⧸ I) ℓ ∧
      ∃ hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0,
        letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
        IsSimpleModule (MonoidAlgebra (R ⧸ I) Δ) S ∧
          ∃ s : S, MonoidAlgebra.of (R ⧸ I) Δ z • s ≠ s := by
  obtain ⟨I, hI, hfin, hchar, hann⟩ :=
    exists_isField_quotient_forall_algebraMap_smul_eq_zero (R := R) (A := MonoidAlgebra R Δ)
      (S := S) hℓ hkill
  refine ⟨I, hI, hfin, hchar, hann, Ideal.isSimpleModule_monoidAlgebraQuotient I hann, ?_⟩
  obtain ⟨s, hs⟩ := hz
  refine ⟨s, ?_⟩
  rw [MonoidAlgebra.of_apply, Ideal.coefficientFieldLift_single_one_smul]
  simpa only [MonoidAlgebra.of_apply] using hs

end TauCeti
