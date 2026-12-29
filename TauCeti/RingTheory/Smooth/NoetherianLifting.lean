/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.Smooth.Basic

/-!
# The infinitesimal lifting criterion over a Noetherian ring

An algebra `A` of finite type over a Noetherian ring `R` is formally smooth as soon as `R`-algebra
maps out of `A` lift along square-zero extensions of *Noetherian* `R`-algebras. The lift is only
used for one extension, namely `P ⧸ J ^ 2 ⟶ P ⧸ J`, where `P` is a polynomial ring over `R` in
finitely many variables and `P ⧸ J` is isomorphic to `A`.

## Main results

* `Algebra.FormallySmooth.of_exists_lift_of_isNoetherianRing`: the criterion.

## References

* [Stacks Project, Section 37.12](https://stacks.math.columbia.edu/tag/02HW), smoothness over a
  Noetherian base. The criterion there is pointwise and tests against local rings.
-/

public section

universe u v

/-- An algebra `A` of finite type over a Noetherian ring `R` is formally smooth if `R`-algebra maps
out of `A` lift along every surjection of Noetherian `R`-algebras whose kernel has square zero. -/
theorem Algebra.FormallySmooth.of_exists_lift_of_isNoetherianRing {R : Type u} {A : Type v}
    [CommRing R] [IsNoetherianRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (H : ∀ (B : Type u) (B₀ : Type v) [CommRing B] [IsNoetherianRing B] [Algebra R B]
      [CommRing B₀] [Algebra R B₀] (φ : B →ₐ[R] B₀),
      Function.Surjective φ → RingHom.ker φ.toRingHom ^ 2 = ⊥ →
        ∀ a : A →ₐ[R] B₀, ∃ l : A →ₐ[R] B, φ.comp l = a) :
    Algebra.FormallySmooth R A := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType R A›
  have hs : Function.Surjective f.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hf
  have hk : RingHom.ker f.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift, Ideal.cotangentIdeal_square]
  obtain ⟨g, hg⟩ := H _ _ f.kerSquareLift hs hk (AlgHom.id R A)
  exact .of_split f g hg
