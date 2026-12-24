/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.DualNumber
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Kaehler.FormallyEtale
public import TauCeti.RingTheory.TotallySplit
public import TauCeti.RingTheory.Unramified.DualNumber

/-!
# Algebras étale over a polynomial ring

Let `x : ι → A` make the `R`-algebra `A` étale over the polynomial ring in the variables `ι`
(`(MvPolynomial.aeval x).Etale`).

## Main definitions and statements

* `TauCeti.kaehlerBasisOfEtale`: the differentials `dx_l` are a basis of `Ω[A⁄R]`
  (`kaehlerBasisOfEtale_apply`), so the number of étale coordinates of a nonzero `A` is determined
  (`eq_of_etale_aeval`).
* For finitely many coordinates, the fiber `A ⧸ (x - q)` over `q : ι → R` (`fiberIdeal`) is étale
  over `R` (`etale_quotient_fiberIdeal`, from `Module.Basis.etale_quotient_span_range`), and a map
  `ψ : A → R[ε]` with `ψ ∘ x = q` factors through `R` (`eq_ofId_comp_fstHom_comp_of_etale_aeval`).
* Over a field `k`, the fiber is finite over `k` (`finite_quotient_fiberIdeal`) and there are
  finitely many `k`-points with `φ ∘ x = q` (`finite_setOf_algHom_coord_eq`). Over an
  algebraically closed `k`, a map `ψ : A → K` to a domain with `ψ ∘ x = q` factors through a
  `k`-point of `A` (`exists_eq_ofId_comp_of_etale_aeval`), since the fiber is totally split.

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/PointClass/LinearIndependence.lean`: the reduced fibres in
  `New.Variety.exists_isCoincidenceSet_of_etaleChart`.
-/

public section

open KaehlerDifferential

namespace TauCeti

section Etale

variable {R : Type*} [CommRing R]

/-- If `x : ι → A` makes `A` étale over the polynomial ring in the variables `ι`, the
differentials `dx_l` are a basis of `Ω[A⁄R]`. -/
noncomputable def kaehlerBasisOfEtale {A : Type*} [CommRing A] [Algebra R A] {ι : Type*}
    (x : ι → A) (hx : (MvPolynomial.aeval (R := R) x).toRingHom.Etale) :
    Module.Basis ι A Ω[A⁄R] :=
  let : Algebra (MvPolynomial ι R) A := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := R) x)
  have : Algebra.Etale (MvPolynomial ι R) A := RingHom.etale_algebraMap.1 hx
  kaehlerBasisOfFormallyEtale R (MvPolynomial ι R) A (KaehlerDifferential.mvPolynomialBasis R ι)

/-- The basis of `Ω[A⁄R]` given by étale coordinates `x` consists of the differentials `dx_l`. -/
@[simp]
theorem kaehlerBasisOfEtale_apply {A : Type*} [CommRing A] [Algebra R A] {ι : Type*}
    (x : ι → A) (hx : (MvPolynomial.aeval (R := R) x).toRingHom.Etale) (l : ι) :
    kaehlerBasisOfEtale x hx l = KaehlerDifferential.D R A (x l) := by
  let : Algebra (MvPolynomial ι R) A := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := R) x)
  have : Algebra.Etale (MvPolynomial ι R) A := RingHom.etale_algebraMap.1 hx
  rw [kaehlerBasisOfEtale, kaehlerBasisOfFormallyEtale_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
  exact congrArg _ (MvPolynomial.aeval_X x l)

/-- Two families of coordinates that make a nonzero algebra `A` étale over a polynomial ring have
the same length: both give bases of `Ω[A⁄R]`. -/
theorem eq_of_etale_aeval {A : Type*} [CommRing A] [Nontrivial A] [Algebra R A] {n d : ℕ}
    {x : Fin n → A} (hx : (MvPolynomial.aeval (R := R) x).toRingHom.Etale) {y : Fin d → A}
    (hy : (MvPolynomial.aeval (R := R) y).toRingHom.Etale) : n = d :=
  Fin.equiv_iff_eq.mp ⟨(kaehlerBasisOfEtale x hx).indexEquiv (kaehlerBasisOfEtale y hy)⟩

end Etale

section Fiber

variable {R : Type*} [CommRing R] {A : Type*} [CommRing A] [Algebra R A] {ι : Type*}
  {x : ι → A} (hx : (MvPolynomial.aeval (R := R) x).toRingHom.Etale) (q : ι → R)

variable (x) in
/-- The ideal of the fiber of `x : ι → A` over `q : ι → R`. -/
noncomputable abbrev fiberIdeal : Ideal A :=
  Ideal.span (Set.range fun l ↦ x l - algebraMap R A (q l))

/-- A map `ψ` with `ψ ∘ x = q` kills the fiber ideal. -/
theorem algHom_fiberIdeal_eq_zero {B : Type*} [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B)
    (hψ : ∀ l, ψ (x l) = algebraMap R B (q l)) : ∀ a ∈ fiberIdeal x q, ψ a = 0 := by
  intro a ha
  refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_ ha
  rintro _ ⟨l, rfl⟩
  simp [hψ]

/-- The map `A ⧸ (x - q) → B` induced by `ψ : A → B` with `ψ ∘ x = q`. -/
noncomputable abbrev fiberLift {B : Type*} [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B)
    (hψ : ∀ l, ψ (x l) = algebraMap R B (q l)) : (A ⧸ fiberIdeal x q) →ₐ[R] B :=
  Ideal.Quotient.liftₐ _ ψ (algHom_fiberIdeal_eq_zero q ψ hψ)

/-- `fiberLift` on the class of `a` is `ψ a`. -/
theorem fiberLift_mk {B : Type*} [CommRing B] [Algebra R B] (ψ : A →ₐ[R] B)
    (hψ : ∀ l, ψ (x l) = algebraMap R B (q l)) (a : A) :
    fiberLift q ψ hψ (Ideal.Quotient.mk _ a) = ψ a :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

variable [Finite ι]

include hx in
/-- The fiber `A ⧸ (x - q)` is étale over `R`: `A` is smooth over `R` and the differentials of
`x - q` are the basis `dx_l` of `Ω[A⁄R]`. -/
theorem etale_quotient_fiberIdeal : Algebra.Etale R (A ⧸ fiberIdeal x q) := by
  let : Algebra (MvPolynomial ι R) A := (MvPolynomial.aeval (R := R) x).toRingHom.toAlgebra
  have : IsScalarTower R (MvPolynomial ι R) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := R) x)
  have : Algebra.Etale (MvPolynomial ι R) A := RingHom.etale_algebraMap.1 hx
  have : Algebra.Smooth R A := .comp R (MvPolynomial ι R) A
  refine (kaehlerBasisOfEtale x hx).etale_quotient_span_range fun l ↦ ?_
  rw [kaehlerBasisOfEtale_apply, map_sub, Derivation.map_algebraMap, sub_zero]

include hx in
/-- The fiber `A ⧸ (x - q)` is formally unramified over `R`. -/
theorem formallyUnramified_quotient_fiberIdeal :
    Algebra.FormallyUnramified R (A ⧸ fiberIdeal x q) :=
  have := etale_quotient_fiberIdeal hx q
  inferInstance

include hx in
/-- The fiber `A ⧸ (x - q)` has no Kähler differentials. -/
theorem subsingleton_kaehler_quotient_fiberIdeal :
    Subsingleton Ω[A ⧸ fiberIdeal x q⁄R] :=
  (formallyUnramified_quotient_fiberIdeal hx q).subsingleton_kaehlerDifferential

include hx in
/-- A map `ψ : A → R[ε]` with `ψ ∘ x = q` is constant: the fiber `A ⧸ (x - q)` is unramified. -/
theorem eq_ofId_comp_fstHom_comp_of_etale_aeval (ψ : A →ₐ[R] DualNumber R)
    (hψ : ∀ l, ψ (x l) = algebraMap R _ (q l)) :
    ψ = ((Algebra.ofId R _).comp (TrivSqZeroExt.fstHom R R R)).comp ψ := by
  have := formallyUnramified_quotient_fiberIdeal hx q
  have h := AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified (fiberLift q ψ hψ)
  refine AlgHom.ext fun a ↦ ?_
  have ha := AlgHom.congr_fun h (Ideal.Quotient.mk _ a)
  rwa [fiberLift_mk] at ha

end Fiber

section FieldFiber

variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A] {ι : Type*} [Finite ι]
  {x : ι → A} (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) (q : ι → k)

include hx in
/-- The fiber `A ⧸ (x - q)` is finite over a field `k`. -/
theorem finite_quotient_fiberIdeal : Module.Finite k (A ⧸ fiberIdeal x q) :=
  have := etale_quotient_fiberIdeal hx q
  Algebra.FormallyUnramified.finite_of_free k _

include hx in
/-- Over an algebraically closed `k`, a map `ψ : A → K` to a domain with `ψ ∘ x = q` factors
through a `k`-point of `A`. -/
theorem exists_eq_ofId_comp_of_etale_aeval [IsAlgClosed k] {K : Type*} [CommRing K] [IsDomain K]
    [Algebra k K] (ψ : A →ₐ[k] K) (hψ : ∀ l, ψ (x l) = algebraMap k K (q l)) :
    ∃ φ : A →ₐ[k] k, (∀ l, φ (x l) = q l) ∧ ψ = (Algebra.ofId k K).comp φ := by
  have := etale_quotient_fiberIdeal hx q
  obtain ⟨φ, hφ⟩ := AlgHom.exists_eq_ofId_comp_of_isFiniteSplit (fiberLift q ψ hψ)
  have he (a : A) : algebraMap k K (φ (Ideal.Quotient.mk _ a)) = ψ a := by
    rw [← fiberLift_mk q ψ hψ, hφ, AlgHom.comp_apply, Algebra.ofId_apply]
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k _), fun l ↦ (algebraMap k K).injective ?_,
    AlgHom.ext fun a ↦ (he a).symm⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, he, hψ]

include hx in
/-- There are finitely many `k`-points of `A` with `φ ∘ x = q`. -/
theorem finite_setOf_algHom_coord_eq :
    {φ : A →ₐ[k] k | ∀ l, φ (x l) = q l}.Finite := by
  have := finite_quotient_fiberIdeal hx q
  let f : {φ : A →ₐ[k] k | ∀ l, φ (x l) = q l} → ((A ⧸ fiberIdeal x q) →ₐ[k] k) :=
    fun φ ↦ fiberLift q φ.val φ.property
  have hf : Function.Injective f := by
    intro φ₁ φ₂ h
    refine Subtype.ext (AlgHom.ext fun a ↦ ?_)
    rw [← fiberLift_mk q φ₁.val φ₁.property, ← fiberLift_mk q φ₂.val φ₂.property]
    exact congrArg (fun g : (A ⧸ fiberIdeal x q) →ₐ[k] k ↦ g (Ideal.Quotient.mk _ a)) h
  have := Finite.of_injective f hf
  exact Set.toFinite _

end FieldFiber

end TauCeti
