/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.DualNumber
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Etale.Locus
public import TauCeti.RingTheory.Kaehler.FormallyEtale
public import TauCeti.RingTheory.TotallySplit
public import TauCeti.RingTheory.Unramified.DualNumber

/-!
# Algebras étale over a polynomial ring

Let `k` be a field and let `x : Fin d → A` make the `k`-algebra `A` étale over the polynomial ring
in `d` variables (`(MvPolynomial.aeval x).Etale`).

## Main definitions and statements

* `TauCeti.exists_etale_away_of_isAlgebraic`: in characteristic zero, a domain of finite
  presentation that is algebraic and faithful over a domain `S` of finite type becomes étale over
  `S` after inverting a nonzero element.
* `TauCeti.kaehlerBasisOfEtale`: the differentials `dx_l` are a basis of `Ω[A⁄k]`
  (`kaehlerBasisOfEtale_apply`), so the number of étale coordinates of a nonzero `A` is determined
  (`eq_of_etale_aeval`).
* The fibre `A ⧸ (x - q)` over `q : Fin d → k` (`fibreIdeal`) is étale over `k`
  (`etale_quotient_fibreIdeal`, from `Module.Basis.etale_quotient_span_range`), so it is finite
  over `k` (`finite_quotient_fibreIdeal`). Over an algebraically closed `k`, a map `ψ : A → K` to a
  domain with `ψ ∘ x = q` factors through a `k`-point of `A` (`exists_eq_ofId_comp`, since the
  fibre is totally split), there are finitely many `k`-points with `φ ∘ x = q`
  (`finite_setOf_algHom_coord_eq`), and a map `A → k[ε]` with `ψ ∘ x = q` factors through `k`
  (`eq_ofId_comp_fstHom_comp`).

## References

* `leanprover-community/riemann-hypothesis` at commit `bc0e48a9c6` (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/PointClass/LinearIndependence.lean`: the étale localization in
  `New.Variety.exists_etale_projection` and the reduced fibres in
  `New.Variety.exists_isCoincidenceSet_of_etaleChart`. The proofs here are new.
-/

public section

open KaehlerDifferential

universe u

namespace TauCeti

section Etale

variable {k : Type u} [Field k]

attribute [local instance] FractionRing.liftAlgebra in
/-- In characteristic zero, a domain `A` of finite presentation over `k` that is algebraic and
faithful over a domain `S` of finite type over `k` becomes étale over `S` after inverting some
nonzero `δ : A`: the extension of fraction fields is separable. -/
theorem exists_etale_away_of_isAlgebraic {S A : Type u} [CommRing S] [IsDomain S] [CharZero S]
    [Algebra k S] [Algebra.FiniteType k S] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FinitePresentation k A] [Algebra S A] [IsScalarTower k S A] [FaithfulSMul S A]
    (h_alg : Algebra.IsAlgebraic S A) : ∃ δ ≠ (0 : A), Algebra.Etale S (Localization.Away δ) := by
  have : Algebra.FinitePresentation S A := .of_restrict_scalars_finitePresentation k ..
  -- The extension of fraction fields is separable, hence formally étale.
  have : Algebra.IsAlgebraic (FractionRing S) (FractionRing A) :=
    IsFractionRing.comap_isAlgebraic_iff.mp
      ((IsFractionRing.isAlgebraic_iff' S A (FractionRing A)).mp h_alg)
  have : Algebra.FormallyEtale (FractionRing S) (FractionRing A) :=
    .of_isSeparable _ _
  have : Algebra.FormallyEtale S (FractionRing S) := .of_isLocalization (nonZeroDivisors S)
  have : Algebra.FormallyEtale S (FractionRing A) := .comp S (FractionRing S) _
  exact Algebra.exists_etale_away_of_formallyEtale (FractionRing A)

/-- If `x : Fin n → A` makes `A` étale over the polynomial ring in `n` variables, the
differentials `dx₁, …, dxₙ` are a basis of `Ω[A⁄k]`. -/
noncomputable def kaehlerBasisOfEtale {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    (x : Fin n → A) (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) :
    Module.Basis (Fin n) A Ω[A⁄k] :=
  let : Algebra (MvPolynomial (Fin n) k) A := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := k) x)
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := RingHom.etale_algebraMap.1 hx
  kaehlerBasisOfFormallyEtale k (MvPolynomial (Fin n) k) A
    (KaehlerDifferential.mvPolynomialBasis k (Fin n))

/-- The basis of `Ω[A⁄k]` given by étale coordinates `x` consists of the differentials `dx_l`. -/
theorem kaehlerBasisOfEtale_apply {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    (x : Fin n → A) (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) (l : Fin n) :
    kaehlerBasisOfEtale x hx l = KaehlerDifferential.D k A (x l) := by
  let : Algebra (MvPolynomial (Fin n) k) A := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := k) x)
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := RingHom.etale_algebraMap.1 hx
  rw [kaehlerBasisOfEtale, kaehlerBasisOfFormallyEtale_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
  exact congrArg _ (MvPolynomial.aeval_X x l)

/-- Two families of coordinates that make a nonzero algebra `A` étale over a polynomial ring have
the same length: both give bases of `Ω[A⁄k]`. -/
theorem eq_of_etale_aeval {A : Type u} [CommRing A] [Nontrivial A] [Algebra k A] {n d : ℕ}
    {x : Fin n → A} (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) {y : Fin d → A}
    (hy : (MvPolynomial.aeval (R := k) y).toRingHom.Etale) : n = d :=
  Fin.equiv_iff_eq.mp ⟨(kaehlerBasisOfEtale x hx).indexEquiv (kaehlerBasisOfEtale y hy)⟩

end Etale

section Fibre

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {d : ℕ}
  {x : Fin d → A} (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) (q : Fin d → k)

variable (x) in
/-- The ideal of the fibre of `x : Fin d → A` over `q : Fin d → k`. -/
noncomputable abbrev fibreIdeal : Ideal A :=
  Ideal.span (Set.range fun l ↦ x l - algebraMap k A (q l))

/-- A map `ψ` with `ψ ∘ x = q` kills the fibre ideal. -/
theorem algHom_fibreIdeal_eq_zero {B : Type*} [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B)
    (hψ : ∀ l, ψ (x l) = algebraMap k B (q l)) : ∀ a ∈ fibreIdeal x q, ψ a = 0 := by
  intro a ha
  refine (Ideal.span_le (I := RingHom.ker ψ.toRingHom)).2 ?_ ha
  rintro _ ⟨l, rfl⟩
  simp [hψ]

include hx in
/-- The fibre `A ⧸ (x - q)` is étale over `k`: `A` is smooth over `k` and the differentials of
`x - q` are the basis `dx_l` of `Ω[A⁄k]`. -/
theorem etale_quotient_fibreIdeal : Algebra.Etale k (A ⧸ fibreIdeal x q) := by
  let : Algebra (MvPolynomial (Fin d) k) A := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := k) x)
  have : Algebra.Etale (MvPolynomial (Fin d) k) A := RingHom.etale_algebraMap.1 hx
  have : Algebra.Smooth k A := .comp k (MvPolynomial (Fin d) k) A
  refine (kaehlerBasisOfEtale x hx).etale_quotient_span_range fun l ↦ ?_
  rw [kaehlerBasisOfEtale_apply, map_sub, Derivation.map_algebraMap, sub_zero]

include hx in
/-- The fibre `A ⧸ (x - q)` is formally unramified over `k`. -/
theorem formallyUnramified_quotient_fibreIdeal :
    Algebra.FormallyUnramified k (A ⧸ fibreIdeal x q) :=
  have := etale_quotient_fibreIdeal hx q
  inferInstance

include hx in
/-- The fibre `A ⧸ (x - q)` has no Kähler differentials. -/
theorem subsingleton_kaehler_quotient_fibreIdeal :
    Subsingleton Ω[A ⧸ fibreIdeal x q⁄k] :=
  (formallyUnramified_quotient_fibreIdeal hx q).subsingleton_kaehlerDifferential

include hx in
/-- The fibre `A ⧸ (x - q)` is finite over `k`. -/
theorem finite_quotient_fibreIdeal : Module.Finite k (A ⧸ fibreIdeal x q) :=
  have := etale_quotient_fibreIdeal hx q
  Algebra.FormallyUnramified.finite_of_free k _

/-- The map `A ⧸ (x - q) → B` induced by `ψ : A → B` with `ψ ∘ x = q`. -/
noncomputable abbrev fibreLift {B : Type*} [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B)
    (hψ : ∀ l, ψ (x l) = algebraMap k B (q l)) : (A ⧸ fibreIdeal x q) →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ ψ (algHom_fibreIdeal_eq_zero q ψ hψ)

/-- `fibreLift` on the class of `a` is `ψ a`. -/
theorem fibreLift_mk {B : Type*} [CommRing B] [Algebra k B] (ψ : A →ₐ[k] B)
    (hψ : ∀ l, ψ (x l) = algebraMap k B (q l)) (a : A) :
    fibreLift q ψ hψ (Ideal.Quotient.mk _ a) = ψ a :=
  Ideal.Quotient.liftₐ_apply _ _ _ _

include hx in
/-- Over an algebraically closed `k`, a map `ψ : A → K` to a domain with `ψ ∘ x = q` factors
through a `k`-point of `A`. -/
theorem exists_eq_ofId_comp [IsAlgClosed k] {K : Type*} [CommRing K] [IsDomain K] [Algebra k K]
    (ψ : A →ₐ[k] K) (hψ : ∀ l, ψ (x l) = algebraMap k K (q l)) :
    ∃ φ : A →ₐ[k] k, (∀ l, φ (x l) = q l) ∧ ψ = (Algebra.ofId k K).comp φ := by
  have := etale_quotient_fibreIdeal hx q
  obtain ⟨φ, hφ⟩ := AlgHom.exists_eq_ofId_comp_of_isFiniteSplit (fibreLift q ψ hψ)
  have he (a : A) : algebraMap k K (φ (Ideal.Quotient.mk _ a)) = ψ a := by
    rw [← fibreLift_mk q ψ hψ, hφ, AlgHom.comp_apply, Algebra.ofId_apply]
  refine ⟨φ.comp (Ideal.Quotient.mkₐ k _), fun l ↦ (algebraMap k K).injective ?_,
    AlgHom.ext fun a ↦ (he a).symm⟩
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, he, hψ]

include hx in
/-- There are finitely many `k`-points of `A` with `φ ∘ x = q`. -/
theorem finite_setOf_algHom_coord_eq :
    {φ : A →ₐ[k] k | ∀ l, φ (x l) = q l}.Finite := by
  have := finite_quotient_fibreIdeal hx q
  let f : {φ : A →ₐ[k] k | ∀ l, φ (x l) = q l} → ((A ⧸ fibreIdeal x q) →ₐ[k] k) :=
    fun φ ↦ fibreLift q φ.val φ.property
  have hf : Function.Injective f := by
    intro φ₁ φ₂ h
    refine Subtype.ext (AlgHom.ext fun a ↦ ?_)
    rw [← fibreLift_mk q φ₁.val φ₁.property, ← fibreLift_mk q φ₂.val φ₂.property]
    exact congrArg (fun g : (A ⧸ fibreIdeal x q) →ₐ[k] k ↦ g (Ideal.Quotient.mk _ a)) h
  have := Finite.of_injective f hf
  exact Set.toFinite _

include hx in
/-- A map `ψ : A → k[ε]` with `ψ ∘ x = q` is constant: the fibre `A ⧸ (x - q)` is unramified. -/
theorem eq_ofId_comp_fstHom_comp (ψ : A →ₐ[k] DualNumber k)
    (hψ : ∀ l, ψ (x l) = algebraMap k _ (q l)) :
    ψ = ((Algebra.ofId k _).comp (TrivSqZeroExt.fstHom k k k)).comp ψ := by
  have := formallyUnramified_quotient_fibreIdeal hx q
  have h := AlgHom.eq_ofId_comp_fstHom_comp_of_formallyUnramified (fibreLift q ψ hψ)
  refine AlgHom.ext fun a ↦ ?_
  have ha := AlgHom.congr_fun h (Ideal.Quotient.mk _ a)
  rwa [fibreLift_mk] at ha

end Fibre

end TauCeti
