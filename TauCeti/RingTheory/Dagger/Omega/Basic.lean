/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Dagger.Derivative
public import Mathlib.RingTheory.Kaehler.Basic

import TauCeti.RingTheory.Dagger.Noetherian
import TauCeti.RingTheory.Derivation.Pi

/-!
# Universally finite differentials of overconvergent algebras

Mathlib's Kähler differentials `Ω[A⁄K]` are the wrong module of differentials for a
Monsky–Washnitzer algebra `W = K⟨X₁, …, Xₙ⟩†`: they see the transcendental relations between
overconvergent series, and they are in general not finitely generated over `W`. Grosse-Klönne's
module of differentials `Ω¹_A` of a dagger algebra `A` is instead universal among derivations into
*finite* modules. This file defines it for every commutative `K`-algebra `A`, as the quotient
`Omega K A` of `Ω[A⁄K]` by the intersection of all submodules with finite quotient, with the
derivation `Omega.d`. When `A` is noetherian every derivation into a finite `A`-module factors
uniquely through `Omega.d`.

For `W` itself the module is free on `dX₁, …, dXₙ`, with `dg = ∑ᵢ (∂g/∂Xᵢ) dXᵢ`. The input is
that a derivation of `W` into a finite module is determined by its values on the variables. If
`D` kills the variables, then it kills the polynomials, and every class of `W ⧸ m ^ (k + 1)`, for
a maximal ideal `m`, has a polynomial representative, so `D` maps `W` into `m ^ k M` for every
`k`. Since the powers of the maximal ideals separate the finite module `M`, `D = 0`. The
polynomial representatives come from Weierstrass division in one variable at a time: modulo an
ideal of finite codimension each variable satisfies its minimal polynomial over `K`, a polynomial
with constant coefficients and hence distinguished at the unit radius. These inputs are
`TauCeti.Dagger.washnitzerAlgebra.surjective_mkₐ_comp_ofMvPolynomial` and
`TauCeti.Dagger.washnitzerAlgebra.derivation_ext`.

## Main definitions

* `TauCeti.Dagger.Omega K A`: the universally finite module of differentials of `A` over `K`.
* `TauCeti.Dagger.Omega.d`: its universal derivation, and `TauCeti.Dagger.Omega.ofKaehler`, the
  canonical surjection from Mathlib's Kähler differentials.
* `TauCeti.Dagger.Omega.lift`: the universal property of `Omega.d`, the linear equivalence between
  derivations into a noetherian module `M` and linear maps `Ω¹_{A/K} → M`.
* `TauCeti.Dagger.Omega.washnitzerBasis`: the basis `dX₁, …, dXₙ` of `Ω¹_W`, which is therefore a
  finite free `W`-module.

## Main results

* `TauCeti.Dagger.Omega.washnitzerBasis_repr_d`: the coordinates of `dg` are the partial
  derivatives of `g`.

## References

* E. Grosse-Klönne, *Rigid analytic spaces with overconvergent structure sheaf*,
  J. reine angew. Math. 519 (2000), §4.1.
* E. Grosse-Klönne, *Finiteness of de Rham cohomology in rigid analysis*, Duke Math. J. 113
  (2002), §1.2.
* K. Kedlaya, *Finiteness of rigid cohomology with coefficients*, Duke Math. J. 134 (2006),
  §3.1.
-/

public section

namespace TauCeti.Dagger

open _root_.MvPowerSeries

section Omega

variable (K A : Type*) [CommRing K] [CommRing A] [Algebra K A]

/-- The intersection of all submodules of `Ω[A⁄K]` with finite quotient: the kernel of the
canonical surjection `Ω[A⁄K] → Ω¹_{A/K}`. -/
noncomputable def Omega.finiteKer : Submodule A Ω[A⁄K] :=
  ⨅ (N : Submodule A Ω[A⁄K]) (_ : Module.Finite A (Ω[A⁄K] ⧸ N)), N

/-- The **universally finite module of differentials** `Ω¹_{A/K}`: the quotient of the Kähler
differentials `Ω[A⁄K]` by the intersection of all submodules with finite quotient. For a dagger
algebra this is Grosse-Klönne's module of differentials. -/
def Omega : Type _ :=
  Ω[A⁄K] ⧸ Omega.finiteKer K A

namespace Omega

noncomputable instance : AddCommGroup (Omega K A) :=
  inferInstanceAs (AddCommGroup (Ω[A⁄K] ⧸ finiteKer K A))

noncomputable instance : Module A (Omega K A) := inferInstanceAs (Module A (Ω[A⁄K] ⧸ finiteKer K A))

noncomputable instance : Module K (Omega K A) := inferInstanceAs (Module K (Ω[A⁄K] ⧸ finiteKer K A))

instance : IsScalarTower K A (Omega K A) :=
  inferInstanceAs (IsScalarTower K A (Ω[A⁄K] ⧸ finiteKer K A))

/-- The canonical surjection from the Kähler differentials. -/
noncomputable def ofKaehler : Ω[A⁄K] →ₗ[A] Omega K A :=
  (finiteKer K A).mkQ

/-- Every element of `Ω¹_{A/K}` comes from a Kähler differential. -/
theorem ofKaehler_surjective : Function.Surjective (ofKaehler K A) :=
  (finiteKer K A).mkQ_surjective

/-- Universally finite differentials vanish whenever algebraic differentials vanish. -/
instance [Subsingleton Ω[A⁄K]] : Subsingleton (Omega K A) :=
  (ofKaehler_surjective K A).subsingleton

variable {K A} in
/-- A Kähler differential vanishes in `Omega K A` iff it lies in every submodule of `Ω[A⁄K]` with
finite quotient. -/
theorem ofKaehler_eq_zero_iff {x : Ω[A⁄K]} :
    ofKaehler K A x = 0 ↔ ∀ N : Submodule A Ω[A⁄K], Module.Finite A (Ω[A⁄K] ⧸ N) → x ∈ N :=
  (Submodule.Quotient.mk_eq_zero (finiteKer K A)).trans (by simp [finiteKer, Submodule.mem_iInf])

variable {K A} in
/-- Any `A`-linear map out of `Ω[A⁄K]` whose quotient by its kernel is finite over `A`
annihilates the kernel of `ofKaehler K A`. -/
theorem map_eq_zero_of_mem_ker_ofKaehler {Q : Type*} [AddCommGroup Q] [Module A Q]
    (ψ : Ω[A⁄K] →ₗ[A] Q) [Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker ψ)] {x : Ω[A⁄K]}
    (hx : x ∈ LinearMap.ker (ofKaehler K A)) : ψ x = 0 :=
  LinearMap.mem_ker.mp <|
    ofKaehler_eq_zero_iff.mp (LinearMap.mem_ker.mp hx) (LinearMap.ker ψ) inferInstance

variable {K A} in
/-- Along a surjective algebra homomorphism in a commutative square of algebras,
`KaehlerDifferential.map` sends the kernel of `ofKaehler K A` into the kernel of
`ofKaehler K' B`. -/
theorem ofKaehler_kaehlerDifferentialMap_eq_zero_of_surjective {K' B : Type*} [CommRing K']
    [CommRing B] [Algebra K K'] [Algebra K' B] [Algebra A B] [Algebra K B]
    [IsScalarTower K A B] [IsScalarTower K K' B]
    (h : Function.Surjective (algebraMap A B)) {x : Ω[A⁄K]}
    (hx : x ∈ LinearMap.ker (ofKaehler K A)) :
    ofKaehler K' B (KaehlerDifferential.map K K' A B x) = 0 := by
  refine ofKaehler_eq_zero_iff.mpr fun N hN ↦ ?_
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) h
  have : Module.Finite A (Ω[B⁄K'] ⧸ N) := Module.Finite.trans B _
  let ψ : Ω[A⁄K] →ₗ[A] (Ω[B⁄K'] ⧸ N) :=
    (N.mkQ.restrictScalars A).comp (KaehlerDifferential.map K K' A B)
  have hψ : Function.Surjective ψ :=
    N.mkQ_surjective.comp (KaehlerDifferential.map_surjective_of_surjective K K' A B h)
  have : Module.Finite A (Ω[A⁄K] ⧸ LinearMap.ker ψ) :=
    Module.Finite.equiv (ψ.quotKerEquivOfSurjective hψ).symm
  exact (Submodule.Quotient.mk_eq_zero N).mp (map_eq_zero_of_mem_ker_ofKaehler ψ hx)

/-- The **universal derivation** `d : A → Ω¹_{A/K}`. -/
noncomputable def d : Derivation K A (Omega K A) :=
  (ofKaehler K A).compDer (KaehlerDifferential.D K A)

/-- The canonical surjection is compatible with the universal derivations. -/
@[simp]
theorem ofKaehler_D (a : A) : ofKaehler K A (KaehlerDifferential.D K A a) = d K A a :=
  (rfl)

/-- The differentials `d a` span `Ω¹_{A/K}`. -/
theorem span_range_d : Submodule.span A (Set.range (d K A)) = ⊤ := by
  have h : Set.range (d K A) = ofKaehler K A '' Set.range (KaehlerDifferential.D K A) := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, KaehlerDifferential.span_range_derivation, Submodule.map_top,
    LinearMap.range_eq_top.mpr (ofKaehler_surjective K A)]

variable {K A}

/-- Two linear maps out of `Ω¹_{A/K}` agreeing on every `d a` are equal. -/
@[ext]
theorem hom_ext {M : Type*} [AddCommGroup M] [Module A M] {u v : Omega K A →ₗ[A] M}
    (h : ∀ a, u (d K A a) = v (d K A a)) : u = v :=
  LinearMap.ext_on_range (span_range_d K A) h

variable {M : Type*} [AddCommGroup M] [Module A M] [Module K M] [IsScalarTower K A M]
  [IsNoetherian A M]

/-- The kernel of the linear map induced on Kähler differentials by a derivation into a
noetherian module has finite quotient, so it contains the intersection defining `Omega`. -/
private theorem finiteKer_le_ker (D : Derivation K A M) :
    finiteKer K A ≤ LinearMap.ker D.liftKaehlerDifferential :=
  iInf₂_le (LinearMap.ker D.liftKaehlerDifferential)
    (Module.Finite.equiv D.liftKaehlerDifferential.quotKerEquivRange.symm)

/-- **The universal property of `Ω¹_{A/K}`.** Every derivation into a noetherian module, for
instance a finite module over a noetherian ring, factors uniquely through `d`: derivations
`A → M` correspond to linear maps `Ω¹_{A/K} → M`, with inverse `u ↦ u ∘ d`. This is modelled on
Mathlib's `KaehlerDifferential.linearMapEquivDerivation` for `Ω[A⁄K]`, whose inverse direction it
takes as the forward map. -/
noncomputable def lift : Derivation K A M ≃ₗ[A] (Omega K A →ₗ[A] M) :=
  LinearEquiv.symm
    { Derivation.llcomp.flip (d K A) with
      invFun D := (finiteKer K A).liftQ D.liftKaehlerDifferential (finiteKer_le_ker D)
      left_inv u := hom_ext fun a ↦ (u.compDer (d K A)).liftKaehlerDifferential_comp_D a
      right_inv D := Derivation.ext fun a ↦ D.liftKaehlerDifferential_comp_D a }

/-- On Kähler differentials, `lift D` is the linear map induced by `D`. -/
@[simp]
theorem lift_ofKaehler (D : Derivation K A M) (x : Ω[A⁄K]) :
    lift D (ofKaehler K A x) = D.liftKaehlerDifferential x :=
  (rfl)

/-- `lift D` sends `d a` to `D a`. -/
@[simp]
theorem lift_d (D : Derivation K A M) (a : A) : lift D (d K A a) = D a :=
  D.liftKaehlerDifferential_comp_D a

/-- The inverse of `lift` composes a linear map with `d`. -/
@[simp]
theorem lift_symm_apply (u : Omega K A →ₗ[A] M) : lift.symm u = u.compDer (d K A) :=
  (rfl)

end Omega

end Omega

namespace Omega

open washnitzerAlgebra

variable (σ K : Type*) [Finite σ] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

local notation "W" => washnitzerAlgebra σ K

omit [CompleteSpace K] in
/-- The partial derivatives, assembled into a derivation into the free module `σ → W`, send
`Xᵢ` to the `i`-th standard basis vector. -/
private theorem pi_pderiv_X (i : σ) :
    Derivation.pi (pderiv σ K) (X σ K i) = Pi.basisFun W σ i := by
  classical
  funext j
  obtain rfl | h := eq_or_ne j i
  · simp
  · simp [washnitzerAlgebra.pderiv_X_of_ne h.symm, h]

/-- The coordinate map `Ω¹_W → σ → W`, `dg ↦ (∂g/∂Xᵢ)ᵢ`, is bijective. -/
private theorem bijective_lift_pi_pderiv :
    Function.Bijective (lift (Derivation.pi (pderiv σ K))) := by
  classical
  have := Fintype.ofFinite σ
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, ?_⟩
  · obtain ⟨y, rfl⟩ := ofKaehler_surjective K W z
    rw [lift_ofKaehler] at hz
    refine ofKaehler_eq_zero_iff.mpr fun N _ ↦ ?_
    -- On the finite quotient by `N`, the universal derivation is `∑ᵢ (∂/∂Xᵢ) • dXᵢ`.
    let DN := N.mkQ.compDer (KaehlerDifferential.D K W)
    let v := Fintype.linearCombination W fun i ↦ DN (X σ K i)
    have hD : v.compDer (Derivation.pi (pderiv σ K)) = DN := derivation_ext fun i ↦ by
      simp [v, pi_pderiv_X, Fintype.linearCombination_apply_single]
    have hmk : N.mkQ = v ∘ₗ (Derivation.pi (pderiv σ K)).liftKaehlerDifferential :=
      Derivation.liftKaehlerDifferential_unique _ _ <| Derivation.ext fun a ↦
        (DFunLike.congr_fun hD a).symm.trans
          (congrArg v ((Derivation.pi (pderiv σ K)).liftKaehlerDifferential_comp_D a)).symm
    rw [← Submodule.Quotient.mk_eq_zero, ← N.mkQ_apply, hmk, LinearMap.comp_apply, hz, map_zero]
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun W σ).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨d K W (X σ K i), by rw [lift_d, pi_pderiv_X]⟩

/-- **The module of differentials of the Monsky–Washnitzer algebra is free** on the differentials
`dX₁, …, dXₙ` of the variables. -/
noncomputable def washnitzerBasis : Module.Basis σ W (Omega K W) :=
  .ofEquivFun (.ofBijective _ (bijective_lift_pi_pderiv σ K))

instance : Module.Free W (Omega K W) := .of_basis (washnitzerBasis σ K)

instance : Module.Finite W (Omega K W) := .of_basis (washnitzerBasis σ K)

variable {σ K}

/-- The coordinates of `dg` in the basis `dX₁, …, dXₙ` are the partial derivatives of `g`. -/
@[simp]
theorem washnitzerBasis_repr_d (g : W) (i : σ) :
    (washnitzerBasis σ K).repr (d K W g) i = pderiv σ K i g := by
  simp [washnitzerBasis]

/-- The basis vectors are the differentials of the variables. -/
@[simp]
theorem washnitzerBasis_apply (i : σ) : washnitzerBasis σ K i = d K W (X σ K i) := by
  classical
  refine (washnitzerBasis σ K).repr.injective (Finsupp.ext fun j ↦ ?_)
  rw [Module.Basis.repr_self, washnitzerBasis_repr_d]
  obtain rfl | h := eq_or_ne j i
  · simp
  · simp [h, washnitzerAlgebra.pderiv_X_of_ne h.symm]

omit [Finite σ] in
/-- **The differential of an overconvergent series**: `dg = ∑ᵢ (∂g/∂Xᵢ) dXᵢ`. -/
theorem d_eq_sum [Fintype σ] (g : W) :
    d K W g = ∑ i, pderiv σ K i g • d K W (X σ K i) := by
  conv_lhs => rw [← (washnitzerBasis σ K).sum_repr (d K W g)]
  simp

end Omega

end TauCeti.Dagger
