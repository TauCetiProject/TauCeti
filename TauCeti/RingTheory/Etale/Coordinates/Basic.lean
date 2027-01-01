/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.RingTheory.Kaehler.FormallyEtale
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.Unramified.Finite
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.FinitePresentation.MvPolynomial
import TauCeti.RingTheory.Kaehler.DualDerivation
import TauCeti.RingTheory.MvPolynomial.OrderAt
import TauCeti.RingTheory.RingHom.Etale
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Infinitesimal lifting criterion for étale coordinates

For a commutative ring `k`, a `k`-algebra `R`, and `x : ι → R`, we characterize formal étaleness
and étaleness of `MvPolynomial.aeval (R := k) x : k[X_i] →+* R` via unique square-zero lifting with
prescribed lifts of `x i` (`RingHom.FormallyEtale.existsUnique_algHom_aeval`,
`TauCeti.formallyEtale_aeval_iff`, `TauCeti.etale_aeval_iff`), together with uniqueness modulo
nilpotent kernels (`RingHom.FormallyUnramified.algHom_ext_aeval`, with the constancy of maps to
trivial square-zero extensions `RingHom.FormallyUnramified.eq_ofId_comp_fstHom_comp_of_aeval`) or
an ideal with `⋂ₙ Iⁿ = 0` (`RingHom.FormallyUnramified.algHom_ext_aeval_of_iInf`), scalar-shift
invariance (`RingHom.FormallyEtale.aeval_add_algebraMap`, `RingHom.Etale.aeval_add_algebraMap`) and
invariance under reindexing (`RingHom.FormallyEtale.aeval_comp_equiv`,
`RingHom.Etale.aeval_comp_equiv`). For trivial square-zero extensions `A ⊕ M → A`, the lift with
prescribed second components at the coordinates is
`RingHom.FormallyEtale.existsUnique_algHom_trivSqZeroExt_aeval`. The differentials of étale
coordinates form a basis of `Ω[R⁄k]` (`RingHom.FormallyEtale.kaehlerBasis`), in which the
coordinates of `d (p (x))` are the partial derivatives of `p` at `x`
(`RingHom.FormallyEtale.kaehlerBasis_repr_D_aeval`).
The basic example is the polynomial ring with its variables (`MvPolynomial.formallyEtale_aeval_X`).

For a single coordinate `s` one can use `Polynomial.aeval s : k[X] →ₐ[k] R` in place of
`MvPolynomial.aeval` (`RingHom.Etale.polynomial_aeval_of_mvPolynomial`); it stays étale in étale
`R`-algebras (`RingHom.Etale.polynomial_aeval_algebraMap`).

Coordinates `x` of `R` and `y` of `S` give coordinates `xᵢ ⊗ 1`, `1 ⊗ yⱼ` of `R ⊗[k] S`, formally
étale or étale if `x` and `y` are (`RingHom.FormallyEtale.aeval_sumElim_tmul`,
`RingHom.Etale.aeval_sumElim_tmul`; the finitely presented case is
`RingHom.FinitePresentation.aeval_sumElim_tmul`). For single étale coordinates, given by étale maps
out of `k[X]`, this is `RingHom.Etale.aeval_tmul_one_one_tmul`; `RingHom.Etale.aeval_const` makes
such a coordinate a one-element family. For formally unramified coordinates of an algebra
essentially of finite type over `k[X_i]`, a map out of `R ⊗[k] R` equalizes the two inclusions
exactly when it sends a fixed element to a unit and kills every `xᵢ ⊗ 1 - 1 ⊗ xᵢ`
(`RingHom.FormallyUnramified.exists_comp_includeLeft_eq_iff`).

## Attribution

Adapted from `New.Variety.etale_polyEval_iff`, `New.Variety.EtaleChart.lift_unique`, and
`New.Variety.EtaleChart.etale_polyEval_coordinate_add_ite` in
`grh/src/Lib/General/Geometry/EtaleCharts.lean` of grh-lean
(commit `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized to arbitrary `ι`, nilpotent kernels, `[Algebra.FinitePresentation k R]`, and arbitrary
scalar shifts.

The results on tensor products and on the diagonal are adapted from
`New.Variety.EtaleChart.prod` and `New.Variety.EtaleChart.exists_eq_iff_coordinate_eq` in
`src/Lib/General/Geometry/EtaleCharts.lean` of `leanprover-community/riemann-hypothesis` at commit
`bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), stated for arbitrary coordinate families.
-/

public section

universe u v w v' w'

open MvPolynomial RingHom
open scoped KaehlerDifferential TensorProduct

/-- The variables of a polynomial ring are formally étale coordinates. -/
theorem MvPolynomial.formallyEtale_aeval_X {ι A : Type*} [CommRing A] :
    (aeval (R := A) (X : ι → MvPolynomial ι A)).toRingHom.FormallyEtale :=
  (RingHom.Etale.of_bijective <| by
    simpa [aeval_X_left] using Function.bijective_id).formallyEtale

section Coordinates

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

/-- Upgrade a `k`-algebra map `u : R →ₐ[k] B` sending `x i ↦ algebraMap (MvPolynomial ι k) B (X i)`
to an `MvPolynomial ι k`-algebra map when `R` carries the `aeval x` algebra structure. -/
private def liftToMvPolynomial {B : Type*} [CommRing B] [Algebra k B]
    [Algebra (MvPolynomial ι k) B] [IsScalarTower k (MvPolynomial ι k) B]
    (u : R →ₐ[k] B) (hu : ∀ i, u (x i) = algebraMap (MvPolynomial ι k) B (X i)) :
    letI : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
    R →ₐ[MvPolynomial ι k] B :=
  letI : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
  { u.toRingHom with
    commutes' := fun p ↦ by
      rw [algebraMap_toAlgebra]
      exact AlgHom.congr_fun
        (MvPolynomial.algHom_ext (f := u.comp (aeval (R := k) x))
          (g := IsScalarTower.toAlgHom k (MvPolynomial ι k) B) fun i ↦ by simp [hu i]) p }

private theorem liftToMvPolynomial_apply {B : Type*} [CommRing B] [Algebra k B]
    [Algebra (MvPolynomial ι k) B] [IsScalarTower k (MvPolynomial ι k) B]
    (u : R →ₐ[k] B) (hu : ∀ i, u (x i) = algebraMap (MvPolynomial ι k) B (X i)) (r : R) :
    liftToMvPolynomial (x := x) u hu r = u r :=
  rfl

/-- If `MvPolynomial.aeval x` is formally unramified, two `k`-algebra maps `R →ₐ[k] B` agreeing on
every `x i` and modulo an ideal `I` with `⋂ₙ Iⁿ = 0` are equal. -/
theorem RingHom.FormallyUnramified.algHom_ext_aeval_of_iInf
    (hx : (aeval (R := k) x).toRingHom.FormallyUnramified)
    {B : Type*} [CommRing B] [Algebra k B] {I : Ideal B} (hI : ⨅ n : ℕ, I ^ n = ⊥)
    {s t : R →ₐ[k] B} (h : ∀ r, Ideal.Quotient.mk I (s r) = Ideal.Quotient.mk I (t r))
    (h_coord : ∀ i : ι, s (x i) = t (x i)) : s = t := by
  algebraize [(aeval (R := k) x).toRingHom, (aeval (R := k) fun i ↦ t (x i)).toRingHom]
  have : Algebra.FormallyUnramified (MvPolynomial ι k) R := formallyUnramified_algebraMap.1 hx
  let s' : R →ₐ[MvPolynomial ι k] B := liftToMvPolynomial s fun i ↦ by
    simpa [algebraMap_toAlgebra] using h_coord i
  let t' : R →ₐ[MvPolynomial ι k] B := liftToMvPolynomial t fun i ↦ by
    simp [algebraMap_toAlgebra]
  have heq : s' = t' := Algebra.FormallyUnramified.ext_of_iInf I hI fun r ↦ by
    simpa [s', t', liftToMvPolynomial_apply] using h r
  exact AlgHom.ext fun r ↦ by
    simpa [s', t', liftToMvPolynomial_apply] using AlgHom.congr_fun heq r

/-- If `MvPolynomial.aeval x` is formally unramified, two `k`-algebra maps `R →ₐ[k] B` agreeing
modulo a nilpotent kernel and on every `x i` are equal. -/
theorem RingHom.FormallyUnramified.algHom_ext_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyUnramified)
    {A B : Type*} [Ring A] [CommRing B] [Algebra k A] [Algebra k B]
    {π : B →ₐ[k] A} (hπ_nil : IsNilpotent (ker π.toRingHom))
    {s t : R →ₐ[k] B} (h_comp : π.comp s = π.comp t)
    (h_coord : ∀ i : ι, s (x i) = t (x i)) : s = t := by
  obtain ⟨n, hn⟩ := hπ_nil
  exact hx.algHom_ext_aeval_of_iInf (eq_bot_iff.2 ((iInf_le _ n).trans hn.le))
    (fun r ↦ Ideal.Quotient.eq.2 <| by simpa [sub_eq_zero] using AlgHom.congr_fun h_comp r) h_coord

/-- **The differentials of étale coordinates form a basis.** If `MvPolynomial.aeval x` is formally
étale, `Ω[R⁄k]` is free on the differentials `d (x i)`. -/
noncomputable def RingHom.FormallyEtale.kaehlerBasis
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) : Module.Basis ι R Ω[R⁄k] :=
  letI : Algebra (MvPolynomial ι k) R := (aeval (R := k) x).toRingHom.toAlgebra
  haveI : IsScalarTower k (MvPolynomial ι k) R := .of_algHom (aeval (R := k) x)
  haveI : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  TauCeti.kaehlerBasisOfFormallyEtale k (MvPolynomial ι k) R
    (KaehlerDifferential.mvPolynomialBasis k ι)

@[simp]
theorem RingHom.FormallyEtale.kaehlerBasis_apply
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (i : ι) :
    hx.kaehlerBasis i = KaehlerDifferential.D k R (x i) := by
  algebraize [(aeval (R := k) x).toRingHom]
  have : IsScalarTower k (MvPolynomial ι k) R := .of_algHom (aeval (R := k) x)
  have : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  rw [kaehlerBasis, TauCeti.kaehlerBasisOfFormallyEtale_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D, algebraMap_toAlgebra]
  simp

/-- In the basis `(d (x i))ᵢ` given by formally étale coordinates, `d (x j)` has coordinate
vector `Finsupp.single j 1`. -/
@[simp]
theorem RingHom.FormallyEtale.kaehlerBasis_repr_D
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (j : ι) :
    hx.kaehlerBasis.repr (KaehlerDifferential.D k R (x j)) = Finsupp.single j 1 := by
  rw [← hx.kaehlerBasis_apply, Module.Basis.repr_self]

/-- In the basis `(d (x i))ᵢ` given by formally étale coordinates, the coordinates of the
differential of `p (x)` are the partial derivatives `(∂ p / ∂ Xᵢ) (x)`. -/
@[simp]
theorem RingHom.FormallyEtale.kaehlerBasis_repr_D_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (p : MvPolynomial ι k) (i : ι) :
    hx.kaehlerBasis.repr (KaehlerDifferential.D k R (aeval x p)) i = aeval x (pderiv i p) := by
  classical
  rw [← Module.Basis.dualDerivation_apply]
  refine (hx.kaehlerBasis.dualDerivation i).map_aeval_eq_aeval_pderiv (fun j ↦ ?_) p
  simp [Module.Basis.dualDerivation_apply_of_kaehlerD_eq fun i ↦ (hx.kaehlerBasis_apply i).symm,
    eq_comm]

/-- If `MvPolynomial.aeval x` is formally unramified, a map `ψ : R → TrivSqZeroExt k M` (for
instance `ψ : R → k[ε]`, where `M = k`) with `ψ ∘ x = q` is constant: it is the composite of its
base point `fst ∘ ψ : R → k` with the inclusion `k → TrivSqZeroExt k M`. -/
theorem RingHom.FormallyUnramified.eq_ofId_comp_fstHom_comp_of_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyUnramified) (q : ι → k) {M : Type*}
    [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M]
    (ψ : R →ₐ[k] TrivSqZeroExt k M) (hψ : ∀ i, ψ (x i) = algebraMap k _ (q i)) :
    ψ = ((Algebra.ofId k _).comp (TrivSqZeroExt.fstHom k k M)).comp ψ :=
  hx.algHom_ext_aeval (π := TrivSqZeroExt.fstHom k k M)
    ⟨2, TrivSqZeroExt.kerIdeal_sq k M⟩ (by ext; simp) fun i ↦ by simp [hψ i]

/-- If `MvPolynomial.aeval x` is formally étale, every `k`-algebra map `R →ₐ[k] A` lifts uniquely
along any surjection `B →ₐ[k] A` with nilpotent kernel once lifts of `x i` are prescribed. -/
theorem RingHom.FormallyEtale.existsUnique_algHom_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    {π : B →ₐ[k] A} (hπ_surj : Function.Surjective π) (hπ_nil : IsNilpotent (ker π.toRingHom))
    (ζ : R →ₐ[k] A) (b : ι → B) (hb : ∀ i : ι, π (b i) = ζ (x i)) :
    ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  algebraize [(aeval (R := k) x).toRingHom, (aeval (R := k) b).toRingHom,
    (aeval (R := k) fun i ↦ π (b i)).toRingHom]
  have : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  let π' : B →ₐ[MvPolynomial ι k] A :=
    liftToMvPolynomial (x := b) π fun i ↦ by simp [algebraMap_toAlgebra]
  let ζ' : R →ₐ[MvPolynomial ι k] A :=
    liftToMvPolynomial ζ fun i ↦ by simpa [algebraMap_toAlgebra] using (hb i).symm
  let s := Algebra.FormallySmooth.liftOfSurjective ζ' π' hπ_surj hπ_nil
  have hs_comp : π.comp (s.restrictScalars k) = ζ := AlgHom.ext fun r ↦ by
    simpa [π', ζ', liftToMvPolynomial_apply] using
      Algebra.FormallySmooth.liftOfSurjective_apply ζ' π' hπ_surj hπ_nil r
  have hs_coord (i : ι) : s.restrictScalars k (x i) = b i := by
    simpa [algebraMap_toAlgebra] using s.commutes (X i)
  refine ⟨s.restrictScalars k, ⟨hs_comp, hs_coord⟩, fun t ⟨ht_comp, ht_coord⟩ ↦
    hx.formallyUnramified.algHom_ext_aeval hπ_nil (ht_comp.trans hs_comp.symm)
      fun i ↦ (ht_coord i).trans (hs_coord i).symm⟩

/-- **Lifting to a trivial square-zero extension.** If `MvPolynomial.aeval x` is formally étale,
every `k`-algebra map `ζ : R →ₐ[k] A` has exactly one lift `s : R →ₐ[k] A ⊕ M` along the
projection with prescribed second components `s (x i) = (ζ (x i), v i)`. -/
theorem RingHom.FormallyEtale.existsUnique_algHom_trivSqZeroExt_aeval
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsCentralScalar A M] [Module k M] [IsScalarTower k A M] (ζ : R →ₐ[k] A) (v : ι → M) :
    ∃! s : R →ₐ[k] TrivSqZeroExt A M, (TrivSqZeroExt.fstHom k A M).comp s = ζ ∧
      ∀ i, s (x i) = TrivSqZeroExt.inl (ζ (x i)) + TrivSqZeroExt.inr (v i) := by
  have hker : ker (TrivSqZeroExt.fstHom k A M).toRingHom = TrivSqZeroExt.kerIdeal A M := by
    ext y
    simp [TrivSqZeroExt.kerIdeal]
  exact hx.existsUnique_algHom_aeval (fun a ↦ ⟨.inl a, TrivSqZeroExt.fst_inl M a⟩)
    ⟨2, hker ▸ TrivSqZeroExt.kerIdeal_sq A M⟩ ζ _ fun i ↦ by simp

/-- `MvPolynomial.aeval x` is formally étale iff every `k`-algebra map lifts uniquely along
square-zero extensions with prescribed lifts of `x i`. -/
theorem TauCeti.formallyEtale_aeval_iff :
    (aeval (R := k) x).toRingHom.FormallyEtale ↔
      ∀ ⦃A B : Type (max u v w)⦄ [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        (π : B →ₐ[k] A), Function.Surjective π → ker π.toRingHom ^ 2 = ⊥ →
        ∀ (ζ : R →ₐ[k] A) (b : ι → B), (∀ i : ι, π (b i) = ζ (x i)) →
          ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  refine ⟨fun hx _ _ _ _ _ _ _ hsurj hsq ζ b hb ↦
    hx.existsUnique_algHom_aeval hsurj ⟨2, hsq⟩ ζ b hb, fun h_lift ↦ ?_⟩
  algebraize [(aeval (R := k) x).toRingHom]
  suffices Algebra.FormallyEtale (MvPolynomial ι k) R from formallyEtale_algebraMap.2 this
  rw [Algebra.FormallyEtale.iff_comp_bijective]
  intro B _ _ I hI; rw [Function.bijective_iff_existsUnique]; intro ζ
  algebraize [(algebraMap (MvPolynomial ι k) B).comp C]
  have hsq : ker (Ideal.Quotient.mkₐ k I).toRingHom ^ 2 = ⊥ := by simp [hI]
  have hvar (i : ι) : Ideal.Quotient.mkₐ k I (algebraMap (MvPolynomial ι k) B (X i)) = ζ (x i) := by
    simpa [algebraMap_toAlgebra] using (ζ.commutes (X i)).symm
  obtain ⟨s, ⟨hs, hsx⟩, huniq⟩ := h_lift (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
    hsq (ζ.restrictScalars k) (fun i ↦ algebraMap (MvPolynomial ι k) B (X i)) hvar
  let s' : R →ₐ[MvPolynomial ι k] B := liftToMvPolynomial s hsx
  have hs'_rest : s'.restrictScalars k = s := AlgHom.ext (liftToMvPolynomial_apply s hsx)
  refine ⟨s', AlgHom.ext fun r ↦ by
      simpa [s', liftToMvPolynomial_apply] using AlgHom.congr_fun hs r,
    fun t ht ↦ ?_⟩
  have ht_rest : t.restrictScalars k = s := huniq (t.restrictScalars k)
    ⟨AlgHom.ext fun r ↦ by simpa using AlgHom.congr_fun ht r, fun i ↦ by
      simpa [algebraMap_toAlgebra] using t.commutes (X i)⟩
  exact AlgHom.restrictScalars_injective k (ht_rest.trans hs'_rest.symm)

/-- For a finitely presented `k`-algebra `R`, `MvPolynomial.aeval x` is étale iff every
`k`-algebra map lifts uniquely along square-zero extensions with prescribed lifts of `x i`. -/
theorem TauCeti.etale_aeval_iff [Algebra.FinitePresentation k R] :
    (aeval (R := k) x).toRingHom.Etale ↔
      ∀ ⦃A B : Type (max u v w)⦄ [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
        (π : B →ₐ[k] A), Function.Surjective π → ker π.toRingHom ^ 2 = ⊥ →
        ∀ (ζ : R →ₐ[k] A) (b : ι → B), (∀ i : ι, π (b i) = ζ (x i)) →
          ∃! s : R →ₐ[k] B, π.comp s = ζ ∧ ∀ i : ι, s (x i) = b i := by
  algebraize [(aeval (R := k) x).toRingHom]
  rw [← TauCeti.formallyEtale_aeval_iff]
  refine ⟨fun hx ↦ formallyEtale_algebraMap.2 (etale_algebraMap.1 hx).formallyEtale, fun hx ↦ ?_⟩
  have : Algebra.FormallyEtale (MvPolynomial ι k) R := formallyEtale_algebraMap.1 hx
  have := hx.kaehlerBasis.finitePresentation_mvPolynomial
  exact etale_algebraMap.2 ⟨inferInstance, inferInstance⟩

/-- Reindexing formally étale coordinates `x : ι → R` along an equivalence `e : κ ≃ ι` yields
formally étale coordinates. -/
theorem RingHom.FormallyEtale.aeval_comp_equiv
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) {κ : Type*} (e : κ ≃ ι) :
    (aeval (R := k) (x ∘ e)).toRingHom.FormallyEtale := by
  have h : aeval (R := k) (x ∘ e) = (aeval x).comp (renameEquiv k e).toAlgHom :=
    algHom_ext fun i ↦ by simp
  rw [h]
  exact RingHom.FormallyEtale.comp
    (RingHom.Etale.of_bijective (renameEquiv k e).bijective).formallyEtale hx

/-- Reindexing étale coordinates `x : ι → R` along `e : κ ≃ ι` yields étale coordinates. -/
theorem RingHom.Etale.aeval_comp_equiv (hx : (aeval (R := k) x).toRingHom.Etale) {κ : Type*}
    (e : κ ≃ ι) : (aeval (R := k) (x ∘ e)).toRingHom.Etale := by
  rw [← aeval_comp_rename]
  exact RingHom.Etale.comp hx (.of_bijective (renameEquiv k e).bijective)

/-- Shifting formally étale coordinates `x : ι → R` by scalars `c : ι → k` yields formally étale
coordinates. -/
theorem RingHom.FormallyEtale.aeval_add_algebraMap
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale) (c : ι → k) :
    (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom.FormallyEtale := by
  rw [← aeval_comp_taylor]
  have hbij : Function.Bijective (taylor c).toRingHom :=
    coe_taylorEquiv c ▸ (taylorEquiv c).bijective
  -- `RingHom.FormallyEtale f` is by definition `Algebra.FormallyEtale` for `f.toAlgebra`, so we
  -- pass that instance explicitly. Here `algebraize` cannot be used: `MvPolynomial ι k` is already
  -- an algebra over itself via `Algebra.id`, which `algebraMap` would pick up instead.
  have he : (taylor c).toRingHom.FormallyEtale :=
    @Algebra.Etale.formallyEtale _ _ _ _ (taylor c).toRingHom.toAlgebra
      (RingHom.Etale.of_bijective hbij)
  exact he.comp hx

/-- Shifting étale coordinates `x : ι → R` by scalars `c : ι → k` yields étale coordinates. -/
theorem RingHom.Etale.aeval_add_algebraMap
    (hx : (aeval (R := k) x).toRingHom.Etale) (c : ι → k) :
    (aeval (R := k) fun i ↦ x i + algebraMap k R (c i)).toRingHom.Etale := by
  rw [← aeval_comp_taylor]
  have hbij : Function.Bijective (taylor c).toRingHom :=
    coe_taylorEquiv c ▸ (taylorEquiv c).bijective
  rw [etale_iff_formallyUnramified_and_smooth] at hx ⊢
  exact ⟨(RingHom.Etale.of_bijective hbij).formallyUnramified.comp hx.1,
    (RingHom.Smooth.of_bijective hbij).comp hx.2⟩

/-- If `k[X] → R`, `X ↦ s` is étale and the index type `ι` has exactly one element, then the map
`k[X_i] → R` sending the only variable to `s` is étale. -/
theorem RingHom.Etale.aeval_const [Unique ι] {s : R}
    (hs : (Polynomial.aeval s : Polynomial k →ₐ[k] R).toRingHom.Etale) :
    (aeval (R := k) fun _ : ι ↦ s).toRingHom.Etale := by
  have h : aeval (R := k) (fun _ : ι ↦ s) =
      (Polynomial.aeval s).comp (uniqueAlgEquiv k ι).toAlgHom := algHom_ext fun i ↦ by simp
  rw [h]
  exact RingHom.Etale.comp hs (.of_bijective (uniqueAlgEquiv k ι).bijective)

end Coordinates

section OneCoordinate

open scoped Polynomial

/-- If `X ↦ s` is an étale map `R[X] → S` and `T` is an étale `S`-algebra, then `X ↦ s` is an étale
map `R[X] → T`. -/
theorem RingHom.Etale.polynomial_aeval_algebraMap {R S : Type*} (T : Type*) [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.Etale S T] {s : S} (hs : (Polynomial.aeval s : R[X] →ₐ[R] S).toRingHom.Etale) :
    (Polynomial.aeval (algebraMap S T s) : R[X] →ₐ[R] T).toRingHom.Etale := by
  rw [← IsScalarTower.coe_toAlgHom' R S T, Polynomial.aeval_algHom]
  exact RingHom.Etale.comp (etale_algebraMap.mpr inferInstance) hs

/-- If `g` is an étale map from the polynomial ring in the variables `X i`, `i : ι`, where `ι` has
exactly one element `default`, then `X ↦ g (X default)` is an étale map `R[X] → S`. -/
theorem RingHom.Etale.polynomial_aeval_of_mvPolynomial {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {ι : Type*} [Unique ι] {g : MvPolynomial ι R →ₐ[R] S} (hg : g.toRingHom.Etale) :
    (Polynomial.aeval (g (X default)) : R[X] →ₐ[R] S).toRingHom.Etale := by
  have he : (Polynomial.aeval (g (X default)) : R[X] →ₐ[R] S) =
      g.comp (uniqueAlgEquiv R ι).symm.toAlgHom := Polynomial.algHom_ext (by simp)
  rw [he]
  exact RingHom.Etale.comp hg (RingHom.Etale.of_bijective (AlgEquiv.bijective _))

end OneCoordinate

section Products

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

variable {S : Type v'} [CommRing S] [Algebra k S] {κ : Type w'} {y : κ → S}

/-- If `x` and `y` are formally étale coordinates of `R` and `S`, then the `xᵢ ⊗ 1` followed by the
`1 ⊗ yⱼ` are formally étale coordinates of `R ⊗[k] S`. -/
theorem RingHom.FormallyEtale.aeval_sumElim_tmul
    (hx : (aeval (R := k) x).toRingHom.FormallyEtale)
    (hy : (aeval (R := k) y).toRingHom.FormallyEtale) :
    (aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom
      |>.FormallyEtale := by
  refine TauCeti.formallyEtale_aeval_iff.2 fun A B _ _ _ _ π hπ hsq ζ v hv ↦ ?_
  -- Lift the restrictions of `ζ` to `R` and `S` separately, then take their product.
  obtain ⟨sa, ⟨hsa, hsa'⟩, hsa_uniq⟩ := hx.existsUnique_algHom_aeval hπ ⟨2, hsq⟩
    (ζ.comp Algebra.TensorProduct.includeLeft) (fun i ↦ v (.inl i)) fun i ↦ by
      simpa using hv (.inl i)
  obtain ⟨sb, ⟨hsb, hsb'⟩, hsb_uniq⟩ := hy.existsUnique_algHom_aeval hπ ⟨2, hsq⟩
    (ζ.comp Algebra.TensorProduct.includeRight) (fun j ↦ v (.inr j)) fun j ↦ by
      simpa using hv (.inr j)
  refine ⟨Algebra.TensorProduct.productMap sa sb, ⟨?_, ?_⟩, fun t ⟨ht, ht'⟩ ↦ ?_⟩
  · rw [Algebra.TensorProduct.comp_productMap, hsa, hsb,
      AlgHom.productMap_comp_includeLeft_includeRight]
  · rintro (i | j)
    · simpa using hsa' i
    · simpa using hsb' j
  · refine (AlgHom.productMap_comp_includeLeft_includeRight t).symm.trans ?_
    rw [hsa_uniq (t.comp Algebra.TensorProduct.includeLeft)
        ⟨by rw [← AlgHom.comp_assoc, ht], fun i ↦ by simpa using ht' (.inl i)⟩,
      hsb_uniq (t.comp Algebra.TensorProduct.includeRight)
        ⟨by rw [← AlgHom.comp_assoc, ht], fun j ↦ by simpa using ht' (.inr j)⟩]

/-- If `x` and `y` are étale coordinates of `R` and `S`, then the `xᵢ ⊗ 1` followed by the `1 ⊗ yⱼ`
are étale coordinates of `R ⊗[k] S`. -/
theorem RingHom.Etale.aeval_sumElim_tmul
    (hx : (aeval (R := k) x).toRingHom.Etale) (hy : (aeval (R := k) y).toRingHom.Etale) :
    (aeval (R := k) (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom
      |>.Etale := by
  have h := RingHom.FormallyEtale.aeval_sumElim_tmul hx.formallyEtale hy.formallyEtale
  have h' := RingHom.FinitePresentation.aeval_sumElim_tmul hx.finitePresentation
    hy.finitePresentation
  algebraize [(aeval (R := k)
    (Sum.elim (fun i ↦ x i ⊗ₜ[k] (1 : S)) fun j ↦ (1 : R) ⊗ₜ[k] y j)).toRingHom]
  exact etale_algebraMap.2 ⟨formallyEtale_algebraMap.1 h, finitePresentation_algebraMap.1 h'⟩

/-- If `s` is an étale coordinate of `R` and `t` one of `S`, that is `k[X] → R`, `X ↦ s` and
`k[X] → S`, `X ↦ t` are étale, then `s ⊗ 1` and `1 ⊗ t` are étale coordinates of `R ⊗[k] S`: the
map `k[X₀, X₁] → R ⊗[k] S` sending `X₀` to `s ⊗ 1` and `X₁` to `1 ⊗ t` is étale. -/
theorem RingHom.Etale.aeval_tmul_one_one_tmul {s : R} {t : S}
    (hs : (Polynomial.aeval s : Polynomial k →ₐ[k] R).toRingHom.Etale)
    (ht : (Polynomial.aeval t : Polynomial k →ₐ[k] S).toRingHom.Etale) :
    (aeval (R := k) ![s ⊗ₜ[k] (1 : S), (1 : R) ⊗ₜ[k] t]).toRingHom.Etale := by
  have h : ![s ⊗ₜ[k] (1 : S), (1 : R) ⊗ₜ[k] t] = Sum.elim (fun _ : Fin 1 ↦ s ⊗ₜ[k] (1 : S))
      (fun _ : Fin 1 ↦ (1 : R) ⊗ₜ[k] t) ∘ finSumFinEquiv.symm := by
    ext i
    fin_cases i <;> simp [finSumFinEquiv, Fin.addCases]
  rw [h]
  exact (hs.aeval_const.aeval_sumElim_tmul ht.aeval_const).aeval_comp_equiv finSumFinEquiv.symm

end Products

section Diagonal

variable {k : Type u} [CommRing k] {R : Type v} [CommRing R] [Algebra k R]
  {ι : Type w} {x : ι → R}

/-- If `x` are formally unramified coordinates of a `k`-algebra `R` that is essentially of finite
type over `k[X_i]`, there is
`e ∈ R ⊗[k] R` such that a `k`-algebra map `χ` out of `R ⊗[k] R` equalizes the two inclusions
`R → R ⊗[k] R` exactly when `χ e` is a unit and `χ` kills `xᵢ ⊗ 1 - 1 ⊗ xᵢ` for every `i`. -/
theorem RingHom.FormallyUnramified.exists_comp_includeLeft_eq_iff
    (hx : (aeval (R := k) x).toRingHom.FormallyUnramified)
    (hft : (aeval (R := k) x).toRingHom.EssFiniteType) :
    ∃ e : R ⊗[k] R, ∀ {C : Type w'} [CommRing C] [Algebra k C] (χ : R ⊗[k] R →ₐ[k] C),
      χ.comp Algebra.TensorProduct.includeLeft = χ.comp Algebra.TensorProduct.includeRight ↔
        IsUnit (χ e) ∧ ∀ i, χ (x i ⊗ₜ 1 - 1 ⊗ₜ x i) = 0 := by
  algebraize [(aeval (R := k) x).toRingHom]
  have : Algebra.FormallyUnramified (MvPolynomial ι k) R := formallyUnramified_algebraMap.1 hx
  have : Algebra.EssFiniteType (MvPolynomial ι k) R := hft
  -- `R` is unramified over the polynomial ring of its coordinates, and `e` lifts the element
  -- `Algebra.FormallyUnramified.elem` of `R ⊗ R` over that polynomial ring.
  obtain ⟨e, he⟩ := Algebra.TensorProduct.mapOfCompatibleSMul_surjective (MvPolynomial ι k) k k R R
    (Algebra.FormallyUnramified.elem (MvPolynomial ι k) R)
  refine ⟨e, fun {C} _ _ χ ↦ ?_⟩
  set p := χ.comp Algebra.TensorProduct.includeLeft with hp
  set q := χ.comp (Algebra.TensorProduct.includeRight (R := k) (A := R)) with hq
  have hcoord : (∀ i, χ (x i ⊗ₜ 1 - 1 ⊗ₜ x i) = 0) ↔ ∀ i, p (x i) = q (x i) := by
    simp [hp, hq, sub_eq_zero]
  rw [hcoord]
  suffices h : (∀ i, p (x i) = q (x i)) → (p = q ↔ IsUnit (χ e)) from
    ⟨fun hpq ↦ have hc i := AlgHom.congr_fun hpq (x i); ⟨(h hc).1 hpq, hc⟩,
      fun ⟨hu, hc⟩ ↦ (h hc).2 hu⟩
  intro hc
  -- Equal coordinates make `p` and `q` maps of algebras over the polynomial ring, and `χ e` is the
  -- equalizer idempotent of these maps, which is a unit exactly when it is `1`.
  algebraize [(aeval (R := k) fun i ↦ p (x i)).toRingHom]
  let p' : R →ₐ[MvPolynomial ι k] C :=
    liftToMvPolynomial p fun i ↦ by simp [algebraMap_toAlgebra]
  let q' : R →ₐ[MvPolynomial ι k] C :=
    liftToMvPolynomial q fun i ↦ by simp [algebraMap_toAlgebra, (hc i).symm]
  have hχ : ((Algebra.TensorProduct.productMap p' q').restrictScalars k).comp
      (Algebra.TensorProduct.mapOfCompatibleSMul (MvPolynomial ι k) k k R R) = χ := by
    ext r <;> simp [p', q', hp, hq, liftToMvPolynomial_apply, ← Algebra.TensorProduct.one_def]
  have hχe : χ e = Algebra.FormallyUnramified.equalizerIdempotent p' q' := by
    rw [← hχ, AlgHom.comp_apply, he, AlgHom.restrictScalars_apply,
      Algebra.FormallyUnramified.equalizerIdempotent]
  have hpq : p' = q' ↔ p = q := by
    simp only [AlgHom.ext_iff, p', q', liftToMvPolynomial_apply]
  rw [hχe, ← hpq, ← Algebra.FormallyUnramified.equalizerIdempotent_eq_one_iff]
  exact ⟨fun h ↦ h ▸ isUnit_one, fun hu ↦ (IsIdempotentElem.iff_eq_one_of_isUnit hu).1
    (Algebra.FormallyUnramified.isIdempotentElem_equalizerIdempotent p' q')⟩

end Diagonal
