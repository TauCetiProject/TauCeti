/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import TauCeti.NumberTheory.Padics.UnitsDecomposition.UnitLog
public import TauCeti.RepresentationTheory.PeriodRing.Regular
public import TauCeti.RingTheory.Perfectoid.BDeRham.AlgebraicClosure
public import TauCeti.RingTheory.Perfectoid.BDeRham.Galois.Action
import Mathlib.Algebra.Polynomial.Derivation
import TauCeti.Algebra.Algebra.SMulDistribClass
import TauCeti.Algebra.Polynomial.Derivative
import TauCeti.RepresentationTheory.PeriodRing.AdjoinLogarithm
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

private theorem isDomain_bDeRham : IsDomain BdR :=
  (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]).isDomain

private theorem charZero_bDeRham : CharZero BdR :=
  have := isDomain_bDeRham p
  charZero_of_injective_algebraMap (algebraMap ℚ_[p] BdR).injective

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

/-- The identification of `B_dR[X]` with `B_pdR = B_dR[log t]`, `X ↦ log t`. -/
def polynomialEquiv : BdR[X] ≃ₐ[BdR] BPdR p := AlgEquiv.refl

/-- The element `log t` of `B_pdR = B_dR[log t]`. -/
def logT : BPdR p := polynomialEquiv p X

/-- The variable `X` corresponds to `log t`. -/
@[simp]
theorem polynomialEquiv_X : polynomialEquiv p X = logT p := (rfl)

/-- The identification `B_dR[X] ≃ B_pdR` is evaluation at `log t`. -/
theorem polynomialEquiv_apply (f : BdR[X]) : polynomialEquiv p f = aeval (logT p) f := by
  rw [← polynomialEquiv_X, aeval_algEquiv, AlgHom.comp_apply, aeval_X_left_apply]
  rfl

/-- `B_pdR` is the polynomial ring over `B_dR` in `log t`. -/
theorem bijective_aeval_logT : Function.Bijective (aeval (logT p) : BdR[X] →ₐ[BdR] BPdR p) := by
  convert (polynomialEquiv p).bijective using 1
  exact funext fun f ↦ (polynomialEquiv_apply p f).symm

variable {p}

/-- Ring homomorphisms out of `B_pdR` agree if they agree on `B_dR` and at `log t`. -/
@[ext high]
theorem ringHom_ext {S : Type*} [Semiring S] {f g : BPdR p →+* S}
    (h : f.comp (algebraMap BdR (BPdR p)) = g.comp (algebraMap BdR (BPdR p)))
    (hlog : f (logT p) = g (logT p)) : f = g :=
  Polynomial.ringHom_ext' h hlog

variable (p) in
instance instIsDomain : IsDomain (BPdR p) :=
  have := isDomain_bDeRham p
  inferInstanceAs (IsDomain BdR[X])

section Galois

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- The Galois action on `B_dR` is `ℚ_p`-linear. -/
private theorem smulCommClass_bDeRham :
    SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℚ_[p] BdR where
  smul_comm σ a x := by
    rw [PadicComplexInt.smul_bDeRham_eq, bDeRhamMap_smul, PadicComplexInt.smul_bDeRham_eq]

/-- The ring endomorphism of `B_pdR` given by the action of `σ` on `B_dR` and by
`log t ↦ log t + log χ(σ)`. -/
private def galoisMap (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) : BPdR p →+* BPdR p :=
  (eval₂RingHom ((algebraMap BdR (BPdR p)).comp (MulSemiringAction.toRingHom _ BdR σ))
    (logT p + algebraMap ℚ_[p] (BPdR p)
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)))).comp
    (polynomialEquiv p).symm.toRingEquiv.toRingHom

private theorem galoisMap_algebraMap (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (b : BdR) :
    galoisMap σ (algebraMap BdR (BPdR p) b) = algebraMap BdR (BPdR p) (σ • b) := by
  have h : (polynomialEquiv p).symm.toRingEquiv.toRingHom (algebraMap BdR (BPdR p) b) = C b :=
    (polynomialEquiv p).symm.commutes b
  rw [galoisMap, RingHom.comp_apply, h, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply,
    MulSemiringAction.toRingHom_apply]

private theorem galoisMap_logT (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) :
    galoisMap σ (logT p) = logT p + algebraMap ℚ_[p] (BPdR p)
      (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv)) := by
  have h : (polynomialEquiv p).symm.toRingEquiv.toRingHom (logT p) = X :=
    (polynomialEquiv p).symm_apply_apply X
  rw [galoisMap, RingHom.comp_apply, h, coe_eval₂RingHom, eval₂_X]

private theorem galoisMap_algebraMap_padic (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : ℚ_[p]) :
    galoisMap σ (algebraMap ℚ_[p] (BPdR p) x) = algebraMap ℚ_[p] (BPdR p) x := by
  have := smulCommClass_bDeRham (p := p) (K := K)
  rw [IsScalarTower.algebraMap_apply ℚ_[p] BdR (BPdR p), galoisMap_algebraMap, smul_algebraMap]

variable (p K) in
/-- The Galois action on `B_pdR` as a homomorphism to its ring endomorphisms: `σ` acts by its
action on `B_dR` and by `log t ↦ log t + log χ(σ)`. -/
def galoisHom : (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) →* (BPdR p →+* BPdR p) where
  toFun σ := galoisMap σ
  map_one' := by
    have h : cyclotomicCharacter (PadicAlgCl p) p
        (1 : PadicAlgCl p ≃ₐ[K] PadicAlgCl p).toRingEquiv = 1 :=
      map_one (cyclotomicCharacter (PadicAlgCl p) p)
    ext : 1
    · ext b
      simp [galoisMap_algebraMap]
    · rw [galoisMap_logT, h, padicUnitLog_one, map_zero, add_zero, RingHom.one_def,
        RingHom.id_apply]
  map_mul' σ τ := by
    have h : cyclotomicCharacter (PadicAlgCl p) p (σ * τ).toRingEquiv =
        cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv *
          cyclotomicCharacter (PadicAlgCl p) p τ.toRingEquiv :=
      map_mul (cyclotomicCharacter (PadicAlgCl p) p) σ.toRingEquiv τ.toRingEquiv
    ext : 1
    · ext b
      simp [galoisMap_algebraMap, mul_smul]
    · rw [galoisMap_logT, h, padicUnitLog_mul, RingHom.mul_def, RingHom.comp_apply, galoisMap_logT,
        map_add (galoisMap σ), galoisMap_logT, galoisMap_algebraMap_padic, map_add, add_assoc]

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

/-- The Galois action on `B_pdR` extends the action on `B_dR`. -/
instance instSMulDistribClass :
    SMulDistribClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) BdR (BPdR p) where
  smul_distrib_smul σ b x := by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul']
    exact congrArg (· * _) (galoisMap_algebraMap σ b)

/-- The Galois action on `B_pdR` is `ℚ_p`-linear. -/
instance instSMulCommClass : SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) ℚ_[p] (BPdR p) :=
  have := smulCommClass_bDeRham (p := p) (K := K)
  MulSemiringAction.smulCommClass_of_smulDistribClass ℚ_[p] BdR _ _

/-- The action of `Gal(PadicAlgCl p / K)` on `B_pdR` is `K`-linear, where `K` acts on `B_dR` through
its embedding in `B_dR⁺`. -/
theorem smulCommClass_of_algebraMap_eq [Algebra K BdR]
    (hK : ∀ a : K, algebraMap K BdR a = algebraMap (BDeRhamPlus 𝓞_ℂ_[p] p) BdR
      (PadicAlgCl.toBDeRhamPlus p (algebraMap K (PadicAlgCl p) a))) :
    SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) K (BPdR p) :=
  have : SMulCommClass (PadicAlgCl p ≃ₐ[K] PadicAlgCl p) K BdR := ⟨fun σ a b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', hK,
      BDeRham.smul_algebraMap_eq_algebraMap_smul, PadicAlgCl.smul_toBDeRhamPlus, AlgEquiv.commutes]⟩
  MulSemiringAction.smulCommClass_of_smulDistribClass K BdR _ _

end Galois

section Monodromy

variable (p) in
/-- **The derivation `ν` of `B_pdR`**: the `B_dR`-linear derivation with `ν(log t) = -1`. -/
def monodromy : Derivation BdR (BPdR p) (BPdR p) :=
  -derivative'.conjAlgEquiv (polynomialEquiv p)

private theorem monodromy_polynomialEquiv (f : BdR[X]) :
    monodromy p (polynomialEquiv p f) = -polynomialEquiv p (derivative f) := by
  simp [monodromy, derivative']

/-- `ν(log t) = -1`. -/
@[simp]
theorem monodromy_logT : monodromy p (logT p) = -1 := by
  rw [← polynomialEquiv_X, monodromy_polynomialEquiv, derivative_X, map_one]

/-- `ν` is the only `B_dR`-linear derivation of `B_pdR` with `ν(log t) = -1`. -/
theorem eq_monodromy {D : Derivation BdR (BPdR p) (BPdR p)} (h : D (logT p) = -1) :
    D = monodromy p := by
  ext x
  obtain ⟨f, rfl⟩ := (polynomialEquiv p).surjective x
  rw [polynomialEquiv_apply, Derivation.map_aeval, Derivation.map_aeval, h, monodromy_logT]

/-- **The kernel of `ν` on `B_pdR` is `B_dR`.** -/
theorem monodromy_eq_zero_iff {x : BPdR p} :
    monodromy p x = 0 ↔ ∃ b : BdR, algebraMap BdR (BPdR p) b = x := by
  obtain ⟨f, rfl⟩ := (polynomialEquiv p).surjective x
  have := isDomain_bDeRham p
  have := charZero_bDeRham p
  rw [monodromy_polynomialEquiv, neg_eq_zero, map_eq_zero_iff _ (polynomialEquiv p).injective]
  refine ⟨fun h ↦ ⟨f.coeff 0, ?_⟩, ?_⟩
  · rw [eq_C_of_derivative_eq_zero h, coeff_C_zero]
    exact ((polynomialEquiv p).commutes _).symm
  · rintro ⟨b, hb⟩
    rw [← (polynomialEquiv p).injective (((polynomialEquiv p).commutes b).trans hb)]
    exact derivative_C

variable (p) in
/-- `ν` is surjective on `B_pdR`. -/
theorem monodromy_surjective : Function.Surjective (monodromy p) := fun x ↦ by
  obtain ⟨f, rfl⟩ := (polynomialEquiv p).surjective x
  have : Algebra ℚ≥0 BdR := ((algebraMap ℚ_[p] BdR).comp (algebraMap ℚ≥0 ℚ_[p])).toAlgebra
  obtain ⟨g, rfl⟩ := derivative_surjective f
  exact ⟨-polynomialEquiv p g, by rw [map_neg, monodromy_polynomialEquiv, neg_neg]⟩

/-- `ν` is locally nilpotent on `B_pdR`. -/
theorem exists_iterate_monodromy_eq_zero (x : BPdR p) : ∃ n, (monodromy p)^[n] x = 0 := by
  refine (monodromy p).exists_iterate_eq_zero_of_adjoin_eq_top (s := {logT p}) ?_ ?_ x
  · rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    exact (bijective_aeval_logT p).2
  · rintro _ rfl
    exact ⟨2, by simp⟩

variable {K : Type*} [Field K] [Algebra ℚ_[p] K] [Algebra K (PadicAlgCl p)]
  [IsScalarTower ℚ_[p] K (PadicAlgCl p)]

/-- `ν` commutes with the Galois action on `B_pdR`. -/
@[simp]
theorem monodromy_smul (σ : PadicAlgCl p ≃ₐ[K] PadicAlgCl p) (x : BPdR p) :
    monodromy p (σ • x) = σ • monodromy p x := by
  -- The identity holds on `B_dR` and at `log t`, and passes to sums and products.
  have hmul {x y : BPdR p} (hx : monodromy p (σ • x) = σ • monodromy p x)
      (hy : monodromy p (σ • y) = σ • monodromy p y) :
      monodromy p (σ • (x * y)) = σ • monodromy p (x * y) := by
    simp only [smul_mul', Derivation.leibniz, hx, hy, smul_eq_mul, smul_add]
  have hlog : monodromy p (σ • logT p) = σ • monodromy p (logT p) := by
    rw [smul_logT, map_add, IsScalarTower.algebraMap_apply ℚ_[p] BdR (BPdR p),
      Derivation.map_algebraMap, add_zero, monodromy_logT, smul_neg, smul_one]
  have hpow (n : ℕ) : monodromy p (σ • logT p ^ n) = σ • monodromy p (logT p ^ n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; exact hmul ih hlog
  obtain ⟨f, rfl⟩ := (polynomialEquiv p).surjective x
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add, smul_add, hf, hg]
  | monomial n b =>
    rw [polynomialEquiv_apply, aeval_monomial]
    refine hmul ?_ (hpow n)
    rw [← algebraMap.smul', Derivation.map_algebraMap, Derivation.map_algebraMap, smul_zero]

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
  have := isDomain_bDeRham p
  have := charZero_bDeRham p
  refine IsRegularPeriodRing.of_bijective_aeval (B := BdR)
    (bDeRham_isField p ℂ_[p] 𝓞_ℂ_[p]) (c := fun σ ↦ algebraMap ℚ_[p] BdR
    (padicUnitLog p (cyclotomicCharacter (PadicAlgCl p) p σ.toRingEquiv))) (bijective_aeval_logT p)
    (fun σ ↦ ?_) PadicComplexInt.not_forall_smul_sub_eq_padicUnitLog fun b hb ↦ ?_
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
