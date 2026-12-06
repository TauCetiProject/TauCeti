/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.ZBlock
public import TauCeti.RingTheory.SimpleModule.CoefficientField.Lift

/-!
# The coefficient-field lift, in `Irr_z` form

The coefficient-field lift `TauCeti.exists_isField_quotient_monoidAlgebra_lift` produces a
finite field quotient `R ⧸ I` of characteristic `ℓ` and a simple module structure on `S`
over `(R ⧸ I)[Δ]` under which a group element `z` that did not act as the identity over
`R[Δ]` still does not. That last condition is, by definition, membership of the lifted
module in `Irr_z`: `TauCeti.IsIrrZ (MonoidAlgebra.of (R ⧸ I) Δ z) S`, where the action is
the lifted one. This file records the lift in that form, so that consumers working with
the `Irr_z` block decomposition can use it directly.

## Main results

* `TauCeti.exists_isField_quotient_monoidAlgebra_lift_isIrrZ`: the coefficient-field lift
  with its nontriviality conclusion stated as `Irr_z` membership of the lifted module.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Part III (the coefficient field
  of a simple module in characteristic `ℓ`).
-/

public section

namespace TauCeti

/-- **The coefficient field of a finite simple monoid-algebra module, with the lifted
action, in `Irr_z` form.** Let `S` be a finite simple module over the monoid algebra
`R[Δ]`, killed by a prime `ℓ`, and suppose `z : Δ` does not act as the identity on `S`.
Then some ideal `I` of `R` has `R ⧸ I` a finite field of characteristic `ℓ`, every element
of `I` annihilates `S` through the algebra map, the lifted `(R ⧸ I)[Δ]`-module structure
on `S` is simple, and the lifted module lies in `Irr_z` for the image of `z`: the element
`MonoidAlgebra.of (R ⧸ I) Δ z` does not act as the identity for the lifted action. -/
theorem exists_isField_quotient_monoidAlgebra_lift_isIrrZ {R Δ S : Type*} [CommRing R]
    [Monoid Δ] [AddCommGroup S] [Module (MonoidAlgebra R Δ) S]
    [IsSimpleModule (MonoidAlgebra R Δ) S] [Finite S] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hkill : ∀ s : S, ℓ • s = 0) {z : Δ}
    (hz : ∃ s : S, MonoidAlgebra.of R Δ z • s ≠ s) :
    ∃ I : Ideal R, IsField (R ⧸ I) ∧ Finite (R ⧸ I) ∧ CharP (R ⧸ I) ℓ ∧
      ∃ hann : ∀ r ∈ I, ∀ s : S, (algebraMap R (MonoidAlgebra R Δ) r) • s = 0,
        letI := Module.compHom S (coefficientFieldLiftHom R Δ S I hann)
        IsSimpleModule (MonoidAlgebra (R ⧸ I) Δ) S ∧
          IsIrrZ (MonoidAlgebra.of (R ⧸ I) Δ z) S := by
  obtain ⟨I, hI, hfin, hchar, hann, hsimple, s, hs⟩ :=
    exists_isField_quotient_monoidAlgebra_lift hℓ hkill hz
  refine ⟨I, hI, hfin, hchar, hann, hsimple, ?_⟩
  exact (@isIrrZ_iff_exists (MonoidAlgebra (R ⧸ I) Δ) _ S _
    (Module.compHom S (coefficientFieldLiftHom R Δ S I hann))
    (MonoidAlgebra.of (R ⧸ I) Δ z)).mpr ⟨s, hs⟩

end TauCeti
