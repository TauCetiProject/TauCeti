/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RingHom.Etale
public import TauCeti.RingTheory.Etale.Coordinates
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.DualNumber
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.FieldTheory.IsAlgClosed.Basic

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
* The fibre `A ⧸ (x - q)` over `q : Fin d → k` (`fibreIdeal`) has no differentials, so it is
  unramified and finite over `k` (`finite_quotient_fibreIdeal`). Over an algebraically closed `k`,
  a map `ψ : A → K` to a domain with `ψ ∘ x = q` factors through a `k`-point of `A`
  (`exists_eq_ofId_comp`), there are finitely many `k`-points with `φ ∘ x = q`
  (`finite_setOf_algHom_coord_eq`), and a map `A → k[ε]` with `ψ ∘ x = q` factors through `k`
  (`eq_ofId_comp_fstHom_comp`, from `RingHom.FormallyUnramified.algHom_ext_aeval`).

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
  have : Algebra.IsEtaleAt S (⊥ : Ideal A) := by
    -- The localization at `⊥` is the fraction field, which is separable over that of `S`.
    have : Algebra.IsAlgebraic (FractionRing S) (FractionRing A) :=
      IsFractionRing.comap_isAlgebraic_iff.mp
        ((IsFractionRing.isAlgebraic_iff' S A (FractionRing A)).mp h_alg)
    have : Algebra.FormallyEtale (FractionRing S) (FractionRing A) :=
      Algebra.FormallyEtale.of_isSeparable _ _
    -- `IsEtaleAt S ⊥` is by definition formal étaleness of the localization at `⊥`
    change Algebra.FormallyEtale S (Localization (⊥ : Ideal A).primeCompl)
    rw [Ideal.primeCompl_bot]
    exact .comp S (FractionRing S) (FractionRing A)
  simpa only [Ideal.mem_bot] using Algebra.exists_etale_of_isEtaleAt (R := S) (A := A) ⊥

/-- If `x : Fin n → A` makes `A` étale over the polynomial ring in `n` variables, the
differentials `dx₁, …, dxₙ` are a basis of `Ω[A⁄k]`. -/
noncomputable def kaehlerBasisOfEtale {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    (x : Fin n → A) (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) :
    Module.Basis (Fin n) A Ω[A⁄k] :=
  let : Algebra (MvPolynomial (Fin n) k) A := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := k) x)
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := RingHom.etale_algebraMap.1 hx
  ((KaehlerDifferential.mvPolynomialBasis k (Fin n)).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial (Fin n) k) A)

/-- The basis of `Ω[A⁄k]` given by étale coordinates `x` consists of the differentials `dx_l`. -/
theorem kaehlerBasisOfEtale_apply {A : Type u} [CommRing A] [Algebra k A] {n : ℕ}
    (x : Fin n → A) (hx : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) (l : Fin n) :
    kaehlerBasisOfEtale x hx l = KaehlerDifferential.D k A (x l) := by
  let : Algebra (MvPolynomial (Fin n) k) A := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin n) k) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := k) x)
  have : Algebra.Etale (MvPolynomial (Fin n) k) A := RingHom.etale_algebraMap.1 hx
  have hb : KaehlerDifferential.mvPolynomialBasis k (Fin n) l =
      KaehlerDifferential.D k _ (MvPolynomial.X l) :=
    (KaehlerDifferential.mvPolynomialBasis k (Fin n)).repr.injective (by
      rw [Module.Basis.repr_self, KaehlerDifferential.mvPolynomialBasis_repr_D_X])
  have hx' : algebraMap (MvPolynomial (Fin n) k) A (MvPolynomial.X l) = x l :=
    MvPolynomial.aeval_X x l
  rw [kaehlerBasisOfEtale, Module.Basis.map_apply, Module.Basis.baseChange_apply, hb, ← hx',
    ← KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearEquiv.apply_symm_apply]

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
/-- The fibre `A ⧸ (x - q)` has no Kähler differentials: they are spanned by the images of
the `dx_l`, which vanish. -/
theorem subsingleton_kaehler_quotient_fibreIdeal :
    Subsingleton Ω[A ⧸ fibreIdeal x q⁄k] := by
  let B := A ⧸ fibreIdeal x q
  let φ : Ω[A⁄k] →ₗ[A] Ω[B⁄k] := KaehlerDifferential.map k k A B
  have hφ : ∀ ω, φ ω = 0 := by
    intro ω
    refine (Submodule.span_le (p := LinearMap.ker φ)).2 ?_ ((kaehlerBasisOfEtale x hx).mem_span ω)
    rintro _ ⟨l, rfl⟩
    have hl : (Ideal.Quotient.mk (fibreIdeal x q) (x l)) = algebraMap k B (q l) := by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨l, rfl⟩
    -- membership in `LinearMap.ker φ` means `φ` sends the basis vector to zero
    change φ _ = 0
    rw [kaehlerBasisOfEtale_apply, KaehlerDifferential.map_D]
    -- `algebraMap A B` is the quotient map by the fibre ideal
    change D k B (Ideal.Quotient.mk _ (x l)) = 0
    rw [hl, Derivation.map_algebraMap]
  refine subsingleton_of_forall_eq 0 fun ω ↦ ?_
  have hω : ω ∈ Submodule.span B (Set.range (D k B)) := by
    rw [KaehlerDifferential.span_range_derivation]; trivial
  refine (Submodule.span_le (p := (⊥ : Submodule B Ω[B⁄k]))).2 ?_ hω
  rintro _ ⟨b, rfl⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := hφ (D k A a)
  rw [KaehlerDifferential.map_D] at this
  exact this

include hx in
/-- The fibre `A ⧸ (x - q)` is formally unramified over `k`. -/
theorem formallyUnramified_quotient_fibreIdeal :
    Algebra.FormallyUnramified k (A ⧸ fibreIdeal x q) :=
  ⟨subsingleton_kaehler_quotient_fibreIdeal hx q⟩

include hx in
/-- The fibre `A ⧸ (x - q)` is finite over `k`. -/
theorem finite_quotient_fibreIdeal : Module.Finite k (A ⧸ fibreIdeal x q) := by
  have := formallyUnramified_quotient_fibreIdeal hx q
  let : Algebra (MvPolynomial (Fin d) k) A := (MvPolynomial.aeval (R := k) x).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial (Fin d) k) A :=
    IsScalarTower.of_algHom (MvPolynomial.aeval (R := k) x)
  have : Algebra.Etale (MvPolynomial (Fin d) k) A := RingHom.etale_algebraMap.1 hx
  have : Algebra.FinitePresentation k A := Algebra.FinitePresentation.trans k
    (MvPolynomial (Fin d) k) A
  have : Algebra.EssFiniteType k (A ⧸ fibreIdeal x q) := inferInstance
  exact Algebra.FormallyUnramified.finite_of_free k _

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
  have := finite_quotient_fibreIdeal hx q
  let ψ' := fibreLift q ψ hψ
  have : Algebra.IsIntegral k ψ'.range := ⟨fun ⟨_, b, rfl⟩ ↦
    (isIntegral_algHom_iff ψ'.range.val Subtype.val_injective).1
      ((Algebra.IsIntegral.isIntegral b).map ψ')⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId k ψ'.range)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := ψ'.range))
  have he (a : A) : algebraMap k K (((e.symm.toAlgHom.comp ψ'.rangeRestrict).comp
      (Ideal.Quotient.mkₐ k _)) a) = ψ a := by
    -- `algebraMap k K` factors as `e` followed by the inclusion of `ψ'.range`
    change ((e (e.symm _) : ψ'.range) : K) = _
    rw [AlgEquiv.apply_symm_apply]
    exact fibreLift_mk q ψ hψ a
  refine ⟨(e.symm.toAlgHom.comp ψ'.rangeRestrict).comp (Ideal.Quotient.mkₐ k _),
    fun l ↦ (algebraMap k K).injective ?_, AlgHom.ext fun a ↦ (he a).symm⟩
  rw [he, hψ]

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

/-- The kernel of `k[ε] → k` squares to zero. -/
theorem isNilpotent_ker_fstHom :
    IsNilpotent (RingHom.ker (TrivSqZeroExt.fstHom k k k : DualNumber k →+* k)) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [Submodule.pow_succ, Submodule.pow_one]
  refine Ideal.mul_le.2 fun a ha b hb ↦ ?_
  have ha : a.fst = 0 := ha
  have hb : b.fst = 0 := hb
  rw [Ideal.mem_bot]
  ext <;> simp [ha, hb]

include hx in
/-- A map `ψ : A → k[ε]` with `ψ ∘ x = q` is constant: the fibre `A ⧸ (x - q)` is unramified. -/
theorem eq_ofId_comp_fstHom_comp (ψ : A →ₐ[k] DualNumber k)
    (hψ : ∀ l, ψ (x l) = algebraMap k _ (q l)) :
    ψ = ((Algebra.ofId k _).comp (TrivSqZeroExt.fstHom k k k)).comp ψ := by
  refine RingHom.FormallyUnramified.algHom_ext_aeval hx.formallyUnramified
    (π := TrivSqZeroExt.fstHom k k k) isNilpotent_ker_fstHom (AlgHom.ext fun a ↦ ?_) fun l ↦ ?_
  · simp
  · simp [hψ]

end Fibre

end TauCeti
