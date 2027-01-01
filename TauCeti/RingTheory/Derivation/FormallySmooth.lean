/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Lie
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Kaehler.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.Retraction
import TauCeti.RingTheory.Kaehler.BaseChange
import TauCeti.RingTheory.Kaehler.DualDerivation

/-!
# Lifting derivations along formally smooth algebras

Let `k → R → S` be a tower of commutative rings with `S` formally smooth over `R`. By
`KaehlerDifferential.exists_retraction_mapBaseChange`, the base-change map
`KaehlerDifferential.mapBaseChange k R S : S ⊗[R] Ω[R⁄k] → Ω[S⁄k]` admits an `S`-linear
retraction `ρ`.

Applying `Derivation.extendOfRetraction ρ` extends any `k`-derivation `D : Derivation k R N` into
an `S`-module `N` to `Derivation k S N`. Taking `N = S` and composing `D : Derivation k R R` with
`Algebra.linearMap R S` yields a compatible lift `P : Derivation.couple k R S` with base component
`D`.

The extension is not unique in general: two extensions differ by an `R`-derivation of `S`. If `S`
has coordinates `x i` over `R`, that is, the `d (x i)` form a basis of `Ω[S⁄R]`, the extension is
determined by its values on the `x i`, and these are arbitrary. In particular there is exactly one
extension that vanishes on the coordinates.

Formal smoothness also integrates derivations. If `δ : A → B` is a derivation with values in a
nilpotent ideal `J` of an `A`-algebra `B`, there is an algebra map `θ : A → B` with `θ a ≡ a + δ a`
modulo `J ^ 2`.

## Main results

* `Derivation.exists_extend_of_formallySmooth`: every `k`-derivation `R → N` into an `S`-module
  extends along a formally smooth `R`-algebra `S`.
* `Derivation.Compatible.exists_lift_of_formallySmooth`: every `D : Derivation k R R` admits a
  compatible lift `P : Derivation.couple k R S` with `P.val.2 = D`.
* `Derivation.existsUnique_extend_of_kaehlerD_eq_basis`: if the differentials of `x i` form a basis
  of `Ω[S⁄R]`, there is exactly one extension with given values on the `x i`.
* `Derivation.exists_algHom_sub_sub_mem_sq_of_formallySmooth`: a derivation of a formally smooth
  algebra into a nilpotent ideal is the leading term of a deformation of the structure map.

## References

* N. M. Katz and T. Oda, *On the differentiation of de Rham cohomology classes with respect to
  parameters*, §3.
* Stacks Project, Tag 031J.
-/

public section

namespace Derivation

section FormallySmooth

variable {k R S N : Type*} [CommRing k] [CommRing R] [CommRing S]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
  [AddCommGroup N] [Module S N] [Module R N] [Module k N]
  [IsScalarTower R S N] [IsScalarTower k R N]

/-- Along a formally smooth algebra `R → S`, every `k`-derivation `D : Derivation k R N` into an
`S`-module `N` extends to a `k`-derivation `P : Derivation k S N` satisfying
`P (algebraMap R S r) = D r` for all `r : R`. -/
theorem exists_extend_of_formallySmooth [Algebra.FormallySmooth R S] (D : Derivation k R N) :
    ∃ P : Derivation k S N, ∀ r : R, P (algebraMap R S r) = D r := by
  obtain ⟨ρ, hρ⟩ := KaehlerDifferential.exists_retraction_mapBaseChange k R S
  exact ⟨extendOfRetraction ρ D, extendOfRetraction_algebraMap hρ D⟩

/-- Along a formally smooth algebra `R → S`, every `k`-derivation `D : Derivation k R R` lifts
to a compatible derivation pair `P : Derivation.couple k R S` with base component `D`. -/
theorem Compatible.exists_lift_of_formallySmooth [Algebra.FormallySmooth R S]
    (D : Derivation k R R) :
    ∃ P : Derivation.couple k R S, P.val.2 = D := by
  obtain ⟨P, hP⟩ := exists_extend_of_formallySmooth (S := S) ((Algebra.linearMap R S).compDer D)
  exact ⟨Compatible.mk P D (funext fun r ↦ by simpa using hP r), Compatible.mk_right _ _ _⟩

/-- **Extensions with prescribed values on coordinates.** Let `S` be formally smooth over `R`, with
coordinates `x i`, that is, the differentials `d (x i)` form a basis of `Ω[S⁄R]`. Every
`k`-derivation `D : Derivation k R N` into an `S`-module has exactly one extension to `S` with given
values `y i` on the `x i`. -/
theorem existsUnique_extend_of_kaehlerD_eq_basis [Algebra.FormallySmooth R S] {ι : Type*}
    {b : Module.Basis ι S Ω[S⁄R]} {x : ι → S} (hx : ∀ i, KaehlerDifferential.D R S (x i) = b i)
    (D : Derivation k R N) (y : ι → N) :
    ∃! P : Derivation k S N, (∀ r, P (algebraMap R S r) = D r) ∧ ∀ i, P (x i) = y i := by
  obtain ⟨P, hP⟩ := exists_extend_of_formallySmooth (S := S) D
  -- Correct any extension by the `R`-derivation with the missing values on the coordinates.
  let E : Derivation R S N := (b.constr ℕ fun i ↦ y i - P (x i)).compDer (KaehlerDifferential.D R S)
  have hE (i : ι) : E (x i) = y i - P (x i) := by simp [E, hx]
  refine ⟨P + E.restrictScalars k, ⟨fun r ↦ by simp [hP], fun i ↦ by simp [hE]⟩, ?_⟩
  rintro Q ⟨hQ, hQx⟩
  have h : Q.subRelative P (fun r ↦ (hQ r).trans (hP r).symm) = E :=
    ext_of_kaehlerD_eq_basis hx fun i ↦ by simp [hE, hQx]
  ext s
  simpa [sub_eq_iff_eq_add'] using congr($h s)

end FormallySmooth

section LiftAlgHom

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

/-- **Integrating a derivation along a nilpotent ideal.** Let `A` be formally smooth over `R`, and
let `δ : A → B` be an `R`-derivation into an `A`-algebra with values in a nilpotent ideal `J`. Then
the first-order deformation `a ↦ a + δ a` of the structure map, which is multiplicative modulo
`J ^ 2`, lifts to an `R`-algebra map `A → B`. -/
theorem exists_algHom_sub_sub_mem_sq_of_formallySmooth [Algebra.FormallySmooth R A]
    {J : Ideal B} (hJ : IsNilpotent J) (δ : Derivation R A B) (hδ : ∀ a, δ a ∈ J) :
    ∃ θ : A →ₐ[R] B, ∀ a, θ a - algebraMap A B a - δ a ∈ J ^ 2 := by
  -- The derivation `δ` modulo `J ^ 2`, with values in the square-zero ideal `J / J ^ 2`.
  let δ₁ : Derivation R A (B ⧸ J ^ 2) := (Ideal.Quotient.mkₐ A (J ^ 2)).toLinearMap.compDer δ
  have hδ₁ (a : A) : δ₁ a = Ideal.Quotient.mk (J ^ 2) (δ a) := by simp [δ₁]
  let f : A →ₗ[R] J.cotangentIdeal :=
    δ₁.toLinearMap.codRestrict (J.cotangentIdeal.restrictScalars R) fun a ↦
      hδ₁ a ▸ Ideal.mk_mem_cotangentIdeal.2 (hδ a)
  -- `J.cotangentIdeal` and its restriction of scalars to `R` have the same elements.
  have hf (a : A) : (f a : B ⧸ J ^ 2) = δ₁ a := rfl
  let δ₂ : Derivation R A J.cotangentIdeal :=
    Derivation.mk' f fun a b ↦ Subtype.ext (by simp [hf])
  refine ⟨Algebra.FormallySmooth.lift (J ^ 2) (hJ.pow_of_pos two_ne_zero)
    (liftOfDerivationToSquareZero _ J.cotangentIdeal_square δ₂), fun a ↦ ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, Algebra.FormallySmooth.mk_lift,
    liftOfDerivationToSquareZero_apply]
  simp [δ₂, hf, hδ₁]

end LiftAlgHom

end Derivation
