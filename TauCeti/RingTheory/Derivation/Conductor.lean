/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Conductor
import TauCeti.RingTheory.Derivation.Quotient.Unramified
import TauCeti.RingTheory.Derivation.StableIdeal

/-!
# Derivations and the conductor

Let `B` be an `A`-algebra, `D` a derivation of `A` and `E` a derivation of `B` extending it:
`E (algebraMap A B a) = algebraMap A B (D a)`. Then `D` maps the conductor of `B` over `A`, the
ideal of the `a : A` with `a • B ⊆ A`, into itself. For `c` in the conductor and `b : B`,

`D c • b = E (c • b) - c • E b`,

and both terms on the right lie in the image of `A`. No hypothesis on the characteristic is made,
and `D` and `E` may be derivations over different bases.

A derivation that maps an ideal `I` into itself has all its values in `I` when `A ⧸ I` is
formally unramified over the base ring (`Derivation.apply_mem_of_formallyUnramified_quotient`).
So if moreover the quotient of `A` by the conductor is formally unramified, every value of `D`
lies in the conductor. This is how a vector field on a curve with ordinary double points is seen
to vanish at the double points.

## Main results

* `Derivation.apply_mem_conductor`: a derivation that extends to `B` maps the conductor of `B`
  over `A` into itself.
* `Derivation.apply_mem_conductor_of_formallyUnramified_quotient`: it has all its values in the
  conductor if the quotient of `A` by the conductor is formally unramified.

## References

* A. Seidenberg, *Derivations and integral closure*, Pacific J. Math. 16 (1966), 167–173
  (a derivation of a Noetherian domain that contains the rational numbers extends to the integral
  closure).
* The Stacks Project, Tag 0E68 (derivations of a nodal curve and its normalization).
-/

public section

namespace Derivation

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- **A derivation that extends to an algebra preserves the conductor.** Let `B` be an
`A`-algebra, `D` a derivation of `A` over a commutative semiring `R` and `E` a derivation of `B`
over a commutative semiring `S`, with `E (algebraMap A B a) = algebraMap A B (D a)` for all `a`.
Then `D` maps the conductor of `B` over `A` into itself. -/
theorem apply_mem_conductor {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R A]
    [Algebra S B] (D : Derivation R A A) (E : Derivation S B B)
    (h : ∀ a, E (algebraMap A B a) = algebraMap A B (D a)) {c : A}
    (hc : c ∈ TauCeti.Algebra.conductor A B) : D c ∈ TauCeti.Algebra.conductor A B := by
  rw [TauCeti.Algebra.conductor_eq_annihilator] at hc ⊢
  refine D.apply_mem_annihilator_quotient (L := ⇑E) (N := (1 : Submodule A B))
    (fun a b ↦ ?_) (fun b hb ↦ ?_) hc
  · rw [Algebra.smul_def, E.leibniz, h]
    simp only [smul_eq_mul, Algebra.smul_def]
    ring
  · obtain ⟨a, rfl⟩ := Submodule.mem_one.mp hb
    exact Submodule.mem_one.mpr ⟨D a, (h a).symm⟩

/-- Let `B` be an `A`-algebra such that the quotient of `A` by the conductor of `B` over `A` is
formally unramified over `R`. An `R`-derivation of `A` that extends to a derivation of `B`, over
any commutative semiring `S`, has all its values in the conductor. -/
theorem apply_mem_conductor_of_formallyUnramified_quotient {R S : Type*} [CommRing R]
    [CommSemiring S] [Algebra R A] [Algebra S B] (D : Derivation R A A) (E : Derivation S B B)
    (h : ∀ a, E (algebraMap A B a) = algebraMap A B (D a))
    [Algebra.FormallyUnramified R (A ⧸ TauCeti.Algebra.conductor A B)] (a : A) :
    D a ∈ TauCeti.Algebra.conductor A B :=
  D.apply_mem_of_formallyUnramified_quotient _ (fun _ hc ↦ D.apply_mem_conductor E h hc) a

end Derivation
