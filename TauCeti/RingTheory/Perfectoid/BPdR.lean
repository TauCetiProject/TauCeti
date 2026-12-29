/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
public import TauCeti.RepresentationTheory.PeriodRing.Regular
public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Action
import Mathlib.Algebra.Polynomial.Derivation
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.NumberTheory.Padics.Complex.TateTwist
import TauCeti.RepresentationTheory.PeriodRing.AdjoinLogarithm
import TauCeti.RingTheory.Derivation.Adjoin
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.LocallyNilpotent
import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Invariants

/-!
# Fontaine's ring `B_pdR` of almost de Rham periods

Let `B_dR = BDeRham 𝓞_ℂ_[p] p` be the field of de Rham periods of `ℂ_p` and `t = log [ε]` its
uniformizer, on which `σ` in the Galois group acts by the cyclotomic character `χ(σ)`. The ring of
almost de Rham periods is the polynomial ring `B_pdR = B_dR[log t]` in a formal logarithm of `t`.
For a field `K` between `ℚ_p` and `PadicAlgCl p`, the group `G_K = Gal(PadicAlgCl p / K)` acts on it
by ring automorphisms extending the action on `B_dR`, with

`σ(log t) = log t + log χ(σ)`,

and it carries the `B_dR`-linear derivation `ν` with `ν(log t) = -1`, which commutes with `G_K`.
With this sign, a character `1 + ε log χ` over the dual numbers has period
`1 - ε log t`, on which `ν` acts by multiplication by `ε`.

For `K` finite over `ℚ_p`, adjoining `log t` creates no new Galois invariants: `B_pdR^{G_K} = K`, as
for `B_dR`, and `B_pdR` is a regular period ring in Fontaine's sense. Together with
`B_pdR^{ν = 0} = B_dR` this is what makes `D_pdR(W) = (B_pdR ⊗ W)^{G_K}`, with the nilpotent
operator induced by `ν`, a useful invariant of a `B_dR`-representation `W`.

Changing the compatible system `ε` multiplies `t` by some `u ∈ ℤ_pˣ`, and so replaces `log t` by
`log t + log u`; the ring and its structures do not refer to a choice of `ε`.

## Main definitions

* `TauCeti.BPdR p`: the ring `B_pdR = B_dR[log t]`, with `TauCeti.BPdR.logT p` the element `log t`
  and `TauCeti.BPdR.polynomialEquiv` the identification with `B_dR[X]`.
* `TauCeti.BPdR.instMulSemiringAction`: the action of `Gal(PadicAlgCl p / K)`; it is `ℚ_p`-linear,
  and `K`-linear (`TauCeti.BPdR.smulCommClass_of_algebraMap_eq`).
* `TauCeti.BPdR.monodromy p`: the derivation `ν`.

## Main results

* `TauCeti.BPdR.smul_logT`: `σ(log t) = log t + log χ(σ)`.
* `TauCeti.BPdR.smul_algebraMap`, `TauCeti.BPdR.smul_polynomialEquiv`: `σ` acts on `B_dR` as before,
  and `σ(f(log t)) = (σ f)(log t + log χ(σ))`.
* `TauCeti.BPdR.monodromy_polynomialEquiv`: `ν(f(log t)) = -f'(log t)`.
* `TauCeti.BPdR.monodromy_algebraMap`: `ν` vanishes on scalars, in particular on `ℚ_p`.
* `TauCeti.BPdR.monodromy_smul`: `ν` commutes with the Galois action.
* `TauCeti.BPdR.monodromy_eq_zero_iff`, `TauCeti.BPdR.monodromy_surjective`,
  `TauCeti.BPdR.exists_iterate_monodromy_eq_zero`: `ν` has kernel `B_dR`, is surjective and is
  locally nilpotent.
* `TauCeti.BPdR.isRegularPeriodRing`: `B_pdR` is a regular period ring for `G_K`.
* `TauCeti.BPdR.forall_smul_eq_iff`: `B_pdR^{G_K} = K`.

## References

* J.-M. Fontaine, *Arithmétique des représentations galoisiennes p-adiques*, Astérisque 295
  (2004), 1–115.
* C. Breuil, E. Hellmann and B. Schraen, *A local model for the trianguline variety and
  applications*, Publ. Math. IHÉS 130 (2019), 299–412, §3.1.
-/

public noncomputable section

open Polynomial

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

local notation "BdR" => BDeRham 𝓞_ℂ_[p] p

/-- **The ring of almost de Rham periods** `B_pdR = B_dR[log t]`: polynomials over `B_dR` in a
formal logarithm of the uniformizer `t = log [ε]` of `B_dR⁺`. -/
def BPdR : Type := BdR[X]
deriving CommRing

namespace BPdR

instance instAlgebra {R : Type*} [CommSemiring R] [Algebra R BdR] : Algebra R (BPdR p) :=
  inferInstanceAs (Algebra R BdR[X])

instance instIsScalarTower {R : Type*} [CommSemiring R] [Algebra R BdR] :
    IsScalarTower R BdR (BPdR p) :=
  inferInstanceAs (IsScalarTower R BdR BdR[X])

/-- `B_dR` is a subring of `B_pdR`. -/
instance instFaithfulSMul : FaithfulSMul BdR (BPdR p) :=
  inferInstanceAs (FaithfulSMul BdR BdR[X])

/-- The identification of `B_dR[X]` with `B_pdR = B_dR[log t]`, `X ↦ log t`. -/
def polynomialEquiv : BdR[X] ≃ₐ[BdR] BPdR p := AlgEquiv.refl

/-- The element `log t` of `B_pdR = B_dR[log t]`. -/
def logT : BPdR p := polynomialEquiv p X

/-- The variable `X` corresponds to `log t`. -/
@[simp]
theorem polynomialEquiv_X : polynomialEquiv p X = logT p := (rfl)

/-- `log t` corresponds to the variable `X`. -/
@[simp]
theorem polynomialEquiv_symm_logT : (polynomialEquiv p).symm (logT p) = X :=
  (polynomialEquiv p).symm_apply_apply X

variable {p} in
/-- Constant polynomials correspond to elements of `B_dR`. -/
@[simp]
theorem polynomialEquiv_C (b : BdR) : polynomialEquiv p (C b) = algebraMap BdR (BPdR p) b :=
  (polynomialEquiv p).commutes b

/-- The identification `B_dR[X] ≃ B_pdR` is evaluation at `log t`. -/
theorem polynomialEquiv_apply (f : BdR[X]) : polynomialEquiv p f = aeval (logT p) f := by
  rw [← polynomialEquiv_X, aeval_algEquiv, AlgHom.comp_apply, aeval_X_left_apply,
    AlgEquiv.coe_toAlgHom]

/-- `B_pdR` is the polynomial ring over `B_dR` in `log t`. -/
theorem aeval_logT_bijective : Function.Bijective (aeval (logT p) : BdR[X] →ₐ[BdR] BPdR p) := by
  convert (polynomialEquiv p).bijective using 1
  exact funext fun f ↦ (polynomialEquiv_apply p f).symm

/-- `B_pdR` is generated by `log t` as an algebra over `B_dR`. -/
@[simp]
theorem adjoin_logT : Algebra.adjoin BdR {logT p} = ⊤ := by
  rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
  exact (aeval_logT_bijective p).2

variable {p}

/-- Ring homomorphisms out of `B_pdR` agree if they agree on `B_dR` and at `log t`. -/
@[ext high]
theorem ringHom_ext {S : Type*} [Semiring S] {f g : BPdR p →+* S}
    (h : f.comp (algebraMap BdR (BPdR p)) = g.comp (algebraMap BdR (BPdR p)))
    (hlog : f (logT p) = g (logT p)) : f = g :=
  Polynomial.ringHom_ext' h hlog

variable (p) in
instance instIsDomain : IsDomain (BPdR p) :=
  have := bDeRham_isDomain p ℂ_[p] 𝓞_ℂ_[p]
  inferInstanceAs (IsDomain BdR[X])

section Galois

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The ring endomorphism of `B_pdR` given by the action of `σ` on `B_dR` and by
`log t ↦ log t + log χ(σ)`. -/
private def galoisMap (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) : BPdR p →+* BPdR p :=
  (eval₂RingHom ((algebraMap BdR (BPdR p)).comp (MulSemiringAction.toRingHom _ BdR σ))
    (logT p + algebraMap ℚ_[p] (BPdR p)
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)))).comp
    (polynomialEquiv p).symm.toAlgHom.toRingHom

private theorem galoisMap_algebraMap (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (b : BdR) :
    galoisMap σ (algebraMap BdR (BPdR p) b) = algebraMap BdR (BPdR p) (σ • b) := by
  simp [galoisMap, Polynomial.algebraMap_eq]

private theorem galoisMap_logT (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    galoisMap σ (logT p) = logT p + algebraMap ℚ_[p] (BPdR p)
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)) := by
  simp [galoisMap]

private theorem galoisMap_algebraMap_padic (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : ℚ_[p]) :
    galoisMap σ (algebraMap ℚ_[p] (BPdR p) x) = algebraMap ℚ_[p] (BPdR p) x := by
  rw [IsScalarTower.algebraMap_apply ℚ_[p] BdR (BPdR p), galoisMap_algebraMap, smul_algebraMap]

variable (p K) in
/-- The Galois action on `B_pdR` as a homomorphism to its ring endomorphisms: `σ` acts by its
action on `B_dR` and by `log t ↦ log t + log χ(σ)`. -/
def galoisHom : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (BPdR p →+* BPdR p) where
  toFun σ := galoisMap σ
  map_one' := by
    have h : cyclotomicCharacter (PadicAlgCl p) p
        (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p).toRingEquiv = 1 := by
      simpa only [padicAlgClContinuousCyclotomicCharacter_apply] using
        map_one (padicAlgClContinuousCyclotomicCharacter p K)
    ext : 1
    · ext b
      simp [galoisMap_algebraMap]
    · rw [galoisMap_logT, h, padicUnitLog_one, map_zero, add_zero, RingHom.one_def,
        RingHom.id_apply]
  map_mul' σ τ := by
    have h : cyclotomicCharacter (PadicAlgCl p) p (σ * τ).toRingEquiv =
        cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv *
          cyclotomicCharacter (PadicAlgCl p) p τ.toRingEquiv := by
      simpa only [padicAlgClContinuousCyclotomicCharacter_apply] using
        map_mul (padicAlgClContinuousCyclotomicCharacter p K) σ τ
    ext : 1
    · ext b
      simp [galoisMap_algebraMap, mul_smul]
    · rw [galoisMap_logT, h, padicUnitLog_mul]
      simp [galoisMap_logT, galoisMap_algebraMap_padic, add_assoc]

/-- The action of `Gal(PadicAlgCl p / K)` on `B_pdR` by ring automorphisms. -/
instance instMulSemiringAction : MulSemiringAction (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (BPdR p) :=
  MulSemiringAction.compHom _ (galoisHom p K)

/-- `galoisHom` gives the Galois action on `B_pdR`. -/
@[simp]
theorem galoisHom_apply (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : BPdR p) :
    galoisHom p K σ x = σ • x := (rfl)

/-- `σ(log t) = log t + log χ(σ)`, where `χ` is the cyclotomic character. -/
@[simp]
theorem smul_logT (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    σ • logT p = logT p + algebraMap ℚ_[p] (BPdR p)
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)) :=
  galoisMap_logT σ

/-- On constants, the Galois action on `B_pdR` is the action on `B_dR`. -/
@[simp]
theorem smul_algebraMap (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (b : BdR) :
    σ • algebraMap BdR (BPdR p) b = algebraMap BdR (BPdR p) (σ • b) :=
  galoisMap_algebraMap σ b

/-- The Galois action on `B_pdR` extends the action on `B_dR`. -/
instance instSMulDistribClass :
    SMulDistribClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) BdR (BPdR p) where
  smul_distrib_smul σ b x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', smul_algebraMap]

/-- `σ(f(log t)) = (σ f)(log t + log χ(σ))`, where `σ` acts on the coefficients of `f`. -/
theorem smul_polynomialEquiv (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (f : BdR[X]) :
    σ • polynomialEquiv p f = polynomialEquiv p (taylor (algebraMap ℚ_[p] BdR
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv))) (σ • f)) := by
  rw [polynomialEquiv_apply, polynomialEquiv_apply]
  refine smul_aeval_eq_aeval_taylor ?_ f
  rw [smul_logT, IsScalarTower.algebraMap_apply ℚ_[p] BdR (BPdR p)]

/-- The Galois action on `B_pdR` is linear over every ring of scalars of `B_dR` on which it is
linear, such as `ℚ_p`. -/
instance instSMulCommClass {R : Type*} [CommSemiring R] [Algebra R BdR]
    [SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) R BdR] :
    SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) R (BPdR p) :=
  MulSemiringAction.smulCommClass_of_smulDistribClass R BdR _ _

/-- The action of `Gal(PadicAlgCl p / K)` on `B_pdR` is `K`-linear, where `K` acts on `B_dR` through
its embedding in `B_dR⁺`. -/
theorem smulCommClass_of_algebraMap_eq [Algebra K BdR]
    (hK : ∀ a : K, algebraMap K BdR a = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) BdR
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a))) :
    SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) K (BPdR p) :=
  have := PadicComplexInt.smulCommClass_bDeRham_of_algebraMap_eq hK
  MulSemiringAction.smulCommClass_of_smulDistribClass K BdR _ _

end Galois

section Monodromy

variable (p) in
/-- **The derivation `ν` of `B_pdR`**: the `B_dR`-linear derivation with `ν(log t) = -1`. -/
def monodromy : Derivation BdR (BPdR p) (BPdR p) :=
  -derivative'.conjAlgEquiv (polynomialEquiv p)

/-- `ν(f(log t)) = -f'(log t)`. -/
@[simp]
theorem monodromy_polynomialEquiv (f : BdR[X]) :
    monodromy p (polynomialEquiv p f) = -polynomialEquiv p (derivative f) := by
  simp [monodromy, derivative']

/-- `ν(log t) = -1`. -/
@[simp]
theorem monodromy_logT : monodromy p (logT p) = -1 := by
  rw [← polynomialEquiv_X, monodromy_polynomialEquiv, derivative_X, map_one]

/-- `ν` vanishes on scalars from any ring over which `B_dR` is an algebra, such as `ℚ_p`. -/
@[simp]
theorem monodromy_algebraMap {R : Type*} [CommSemiring R] [Algebra R BdR] (r : R) :
    monodromy p (algebraMap R (BPdR p) r) = 0 := by
  rw [IsScalarTower.algebraMap_apply R BdR (BPdR p), Derivation.map_algebraMap]

/-- `ν` is the only `B_dR`-linear derivation of `B_pdR` with `ν(log t) = -1`. -/
theorem eq_monodromy {D : Derivation BdR (BPdR p) (BPdR p)} (h : D (logT p) = -1) :
    D = monodromy p :=
  Derivation.ext_of_adjoin_eq_top _ (adjoin_logT p) <|
    Set.eqOn_singleton.mpr (h.trans monodromy_logT.symm)

/-- **The kernel of `ν` on `B_pdR` is `B_dR`.** -/
theorem monodromy_eq_zero_iff {x : BPdR p} :
    monodromy p x = 0 ↔ ∃ b : BdR, algebraMap BdR (BPdR p) b = x := by
  obtain ⟨f, rfl⟩ := (polynomialEquiv p).surjective x
  have := bDeRham_isDomain p ℂ_[p] 𝓞_ℂ_[p]
  have := bDeRham_charZero p ℂ_[p] 𝓞_ℂ_[p]
  rw [monodromy_polynomialEquiv, neg_eq_zero, map_eq_zero_iff _ (polynomialEquiv p).injective]
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, ?_⟩
  · rw [eq_C_of_derivative_eq_zero h, coeff_C_zero, polynomialEquiv_C]
  · rintro ⟨b, hb⟩
    rw [← (polynomialEquiv p).injective ((polynomialEquiv_C b).trans hb), derivative_C]

variable (p) in
/-- `ν` is surjective on `B_pdR`. -/
theorem monodromy_surjective : Function.Surjective (monodromy p) := fun x ↦ by
  obtain ⟨f, rfl⟩ := (polynomialEquiv p).surjective x
  have : Algebra ℚ≥0 BdR := ((algebraMap ℚ_[p] BdR).comp (algebraMap ℚ≥0 ℚ_[p])).toAlgebra
  obtain ⟨g, rfl⟩ := derivative_surjective f
  exact ⟨-polynomialEquiv p g, by rw [map_neg, monodromy_polynomialEquiv, neg_neg]⟩

/-- `ν` is locally nilpotent on `B_pdR`. -/
theorem exists_iterate_monodromy_eq_zero (x : BPdR p) : ∃ n, (monodromy p)^[n] x = 0 := by
  refine (monodromy p).exists_iterate_eq_zero_of_adjoin_eq_top (adjoin_logT p) ?_ x
  rintro _ rfl
  exact ⟨2, by simp⟩

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- `ν` commutes with the Galois action on `B_pdR`. -/
@[simp]
theorem monodromy_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : BPdR p) :
    monodromy p (σ • x) = σ • monodromy p x := by
  refine (monodromy p).map_smul_of_adjoin_eq_top (adjoin_logT p) ?_ x
  rintro _ rfl
  rw [smul_logT, map_add, monodromy_algebraMap, add_zero, monodromy_logT, smul_neg, smul_one]

end Monodromy

section Invariants

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)] [FiniteDimensional ℚ_[p] K]

/-- **`B_pdR` is a regular period ring** for `G_K = Gal(PadicAlgCl p / K)`, with field of invariants
`K`, for `K` finite over `ℚ_p`. Here `K` acts on `B_dR` through its embedding in `B_dR⁺`. -/
theorem isRegularPeriodRing [Algebra K BdR]
    (hK : ∀ a : K, algebraMap K BdR a = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) BdR
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a))) :
    IsRegularPeriodRing ℚ_[p] K (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (BPdR p) := by
  have := bDeRham_isDomain p ℂ_[p] 𝓞_ℂ_[p]
  have := bDeRham_charZero p ℂ_[p] 𝓞_ℂ_[p]
  refine IsRegularPeriodRing.of_bijective_aeval (B := BdR)
    (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]) (c := fun σ ↦ algebraMap ℚ_[p] BdR
    (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv))) (aeval_logT_bijective p)
    (fun σ ↦ ?_) PadicComplexInt.not_forall_smul_bDeRham_sub_eq_padicUnitLog fun b hb ↦ ?_
  · rw [smul_logT, IsScalarTower.algebraMap_apply ℚ_[p] BdR (BPdR p)]
  · obtain ⟨a, rfl⟩ := PadicComplexInt.forall_smul_bDeRham_eq_iff.mp hb
    exact ⟨a, hK a⟩

/-- **The Galois invariants of `B_pdR`**: for `K / ℚ_p` finite, an element of `B_pdR` is fixed by
`Gal(PadicAlgCl p / K)` if and only if it lies in `K`. -/
theorem forall_smul_eq_iff {x : BPdR p} :
    (∀ σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p, σ • x = x) ↔
      ∃ a : K, x = algebraMap BdR (BPdR p) (algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) BdR
        (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a))) := by
  let : Algebra K BdR := ((algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) BdR).comp
    ((PadicAlgCl.toBDeRhamPlus p).comp (algebraMap K (PadicAlgCl p)))).toAlgebra
  have := smulCommClass_of_algebraMap_eq (p := p) (K := K) fun _ ↦ rfl
  have h := Set.ext_iff.mp (isRegularPeriodRing (p := p) (K := K)
    fun _ ↦ rfl).fixedPoints_eq_range_algebraMap x
  exact h.trans (exists_congr fun a ↦ eq_comm)

end Invariants

end BPdR

end TauCeti
