/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.BaseChange
public import TauCeti.RingTheory.NovikovSeries.Functoriality
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Bilinear convolution of Novikov series

Let `H` be an additive monoid with a period homomorphism `N : H →+ ℝ`, and let
`β : V →ₗ[R] W →ₗ[R] U` be a bilinear map of modules over a commutative semiring `R`. The
convolution `TauCeti.NovikovSeries.convolution` of Novikov series with coefficients in `V` and `W`
along the underlying biadditive map of `β` is `R`-bilinear. This file bundles it as the bilinear
map `TauCeti.NovikovSeries.convolutionₗ β`, with coefficients
`(convolutionₗ β v w).coeff h = ∑_(u + u' = h) β (v.coeff u) (w.coeff u')`. Pushing Novikov series
forward along a period-rescaling homomorphism of exponents is natural for it
(`TauCeti.NovikovSeries.map_convolutionₗ`).

Along the multiplication of `R` it is the product of Novikov series
(`TauCeti.NovikovSeries.convolutionₗ_mul`). Along the tensor product `V → W → V ⊗ W` it is the
Cauchy product `TauCeti.NovikovSeries.cauchyProduct` of Novikov series with coefficients in `V`
and `W`, the shape of the quantum and Gromov–Witten products on `V ⊗̂ Λ`.

The convolution is also bilinear over the Novikov ring `Λ = NovikovSeries R H N`, acting on series
with coefficients in a module by `TauCeti.NovikovSeries.module`: a scalar `c ∈ Λ` in the first
series comes out by associativity of convolution
(`TauCeti.NovikovSeries.convolutionₗ_smul_left`), and over a commutative exponent monoid a scalar
in the second series comes out too, after exchanging it with the first series
(`TauCeti.NovikovSeries.convolutionₗ_smul_right`, through
`TauCeti.NovikovSeries.convolution_flip`).

## Main definitions

* `TauCeti.NovikovSeries.convolutionₗ`: the convolution of Novikov series along a bilinear map,
  as a bilinear map.

## Main results

* `TauCeti.NovikovSeries.coeff_convolutionₗ`, `TauCeti.NovikovSeries.coeff_convolutionₗ_eq_sum`:
  the coefficients of a convolution, as sums over finite sets of pairs of exponents.
* `TauCeti.NovikovSeries.convolutionₗ_single_single`: convolving monomials adds their exponents.
* `TauCeti.NovikovSeries.convolutionₗ_mul`: convolution along the multiplication of `R` is the
  product of Novikov series.
* `TauCeti.NovikovSeries.convolutionₗ_smul_left`, `TauCeti.NovikovSeries.convolutionₗ_smul_right`:
  the convolution is bilinear for the action of the Novikov ring.
* `TauCeti.NovikovSeries.convolutionₗ_assoc`, `TauCeti.NovikovSeries.convolutionₗ_flip`:
  associativity of iterated convolutions along compatible bilinear maps, and, over a commutative
  exponent monoid, convolution along the flipped map.
* `TauCeti.NovikovSeries.map_convolutionₗ`: pushforward along a period-rescaling homomorphism of
  exponents is natural for convolution along bilinear maps intertwined by the coefficient maps.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace NovikovSeries

variable {R H : Type*} [AddZeroClass H] {N : H →+ ℝ} [CommSemiring R] {V W U : Type*}
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U]
  (β : V →ₗ[R] W →ₗ[R] U)

/-- A coefficient of the convolution of `v'` and `w'` along `β`, as a sum over the pairs of
support exponents of `v, w` adding up to `h`, provided these contain the pairs of support
exponents of `v', w'`. -/
private theorem coeff_convolution_eq_sum_of_support_subset {v' : NovikovSeries V H N}
    {w' : NovikovSeries W H N} (v : NovikovSeries V H N) (w : NovikovSeries W H N) {h : H}
    (hvw : ∀ u u', v'.coeff u ≠ 0 → w'.coeff u' ≠ 0 → v.coeff u ≠ 0 ∧ w.coeff u' ≠ 0) :
    (convolution (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom) v' w').coeff h =
      ∑ p ∈ (finite_setOf_add_eq v w h).toFinset, β (v'.coeff p.1) (w'.coeff p.2) :=
  coeff_convolution_eq_sum (fun _ hp => ((Set.Finite.mem_toFinset _).1 hp).1)
    fun u u' huu' hu hu' => (Set.Finite.mem_toFinset _).2 ⟨huu', hvw u u' hu hu'⟩

/-- Convolution along a bilinear map commutes with scalars in the first series. -/
private theorem convolution_smul_left (c : R) (v : NovikovSeries V H N)
    (w : NovikovSeries W H N) :
    convolution (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom) (c • v) w =
      c • convolution (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom) v w := by
  ext h
  rw [coeff_smul, coeff_convolution_eq_sum_of_support_subset β v w fun u u' hu hu' => ?_,
    coeff_convolution_eq_sum_of_support_subset β v w fun u u' hu hu' => ⟨hu, hu'⟩, smul_sum]
  · simp only [coeff_smul, map_smul, LinearMap.smul_apply]
  · exact ⟨fun hv => hu (by rw [coeff_smul, hv, smul_zero]), hu'⟩

/-- Convolution along a bilinear map commutes with scalars in the second series. -/
private theorem convolution_smul_right (c : R) (v : NovikovSeries V H N)
    (w : NovikovSeries W H N) :
    convolution (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom) v (c • w) =
      c • convolution (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom) v w := by
  ext h
  rw [coeff_smul, coeff_convolution_eq_sum_of_support_subset β v w fun u u' hu hu' => ?_,
    coeff_convolution_eq_sum_of_support_subset β v w fun u u' hu hu' => ⟨hu, hu'⟩, smul_sum]
  · simp only [coeff_smul, map_smul]
  · exact ⟨hu, fun hw => hu' (by rw [coeff_smul, hw, smul_zero])⟩

/-- **The convolution of Novikov series along a bilinear map.** For an `R`-bilinear map
`β : V → W → U`, the coefficient of `convolutionₗ β v w` at `h` is
`∑_(u + u' = h) β (v_u) (w_u')`, a finite sum: it is the convolution
`TauCeti.NovikovSeries.convolution` along the underlying biadditive map of `β`. For `β` the
multiplication of `R` this is the product of Novikov series, and for the tensor product
`V → W → V ⊗ W` it is the Cauchy product of Novikov series with coefficients in `V` and `W`. -/
def convolutionₗ :
    NovikovSeries V H N →ₗ[R] NovikovSeries W H N →ₗ[R] NovikovSeries U H N :=
  LinearMap.mk₂ R (convolution (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom))
    (convolution_add_left _) (convolution_smul_left β) (convolution_add_right _)
    (convolution_smul_right β)

/-- The bilinear convolution is the convolution along the underlying biadditive map. -/
theorem convolutionₗ_apply (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    convolutionₗ β v w = convolution (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom) v w :=
  (rfl)

/-- A coefficient of the convolution is the sum of `β (v_u) (w_u')` over the finite set of pairs
of support exponents with `u + u' = h`. -/
theorem coeff_convolutionₗ (v : NovikovSeries V H N) (w : NovikovSeries W H N) (h : H) :
    (convolutionₗ β v w).coeff h =
      ∑ p ∈ (finite_setOf_add_eq v w h).toFinset, β (v.coeff p.1) (w.coeff p.2) :=
  coeff_convolution _ v w h

/-- A coefficient of the convolution is the sum of `β (v_u) (w_u')` over any finite set of pairs
`(u, u')` with `u + u' = h` containing every such pair of support exponents. -/
theorem coeff_convolutionₗ_eq_sum {v : NovikovSeries V H N} {w : NovikovSeries W H N} {h : H}
    {s : Finset (H × H)} (hs : ∀ p ∈ s, p.1 + p.2 = h)
    (hvw : ∀ u u', u + u' = h → v.coeff u ≠ 0 → w.coeff u' ≠ 0 → (u, u') ∈ s) :
    (convolutionₗ β v w).coeff h = ∑ p ∈ s, β (v.coeff p.1) (w.coeff p.2) :=
  coeff_convolution_eq_sum hs hvw

/-- A coefficient of the convolution as a sum over a finite set `F`, mapped injectively by `f` to
pairs adding up to `h`, whose image contains every such pair of support exponents. -/
theorem coeff_convolutionₗ_eq_sum_of_injOn {ι : Type*} {v : NovikovSeries V H N}
    {w : NovikovSeries W H N} {h : H} {F : Finset ι} {f : ι → H × H}
    (hf : ∀ t ∈ F, (f t).1 + (f t).2 = h)
    (hvw : ∀ u u', u + u' = h → v.coeff u ≠ 0 → w.coeff u' ≠ 0 → ∃ t ∈ F, f t = (u, u'))
    (hinj : Set.InjOn f F) :
    (convolutionₗ β v w).coeff h = ∑ t ∈ F, β (v.coeff (f t).1) (w.coeff (f t).2) :=
  coeff_convolution_eq_sum_of_injOn hf hvw hinj

/-- Convolving monomials adds their exponents. -/
@[simp]
theorem convolutionₗ_single_single (g g' : H) (x : V) (y : W) :
    convolutionₗ β (single g x : NovikovSeries V H N) (single g' y) = single (g + g') (β x y) :=
  convolution_single_single _ g g' x y

/-- Convolution along the multiplication of `R` is the product of Novikov series. -/
theorem convolutionₗ_mul (a b : NovikovSeries R H N) :
    convolutionₗ (LinearMap.mul R R) a b = a * b := by
  have hβ : LinearMap.toAddMonoidHom'.comp (LinearMap.mul R R).toAddMonoidHom =
      AddMonoidHom.mul := by
    ext x y
    simp
  rw [convolutionₗ_apply, mul_eq_convolution, hβ]

end NovikovSeries

namespace NovikovSeries

section NovikovScalars

variable {R H : Type*} [CommSemiring R] {V W U : Type*} [AddCommMonoid V] [Module R V]
  [AddCommMonoid W] [Module R W] [AddCommMonoid U] [Module R U] (β : V →ₗ[R] W →ₗ[R] U)

/-- **Novikov scalars in the first series.** Convolution along a bilinear map commutes with the
action of the Novikov ring on the first series. -/
theorem convolutionₗ_smul_left [AddMonoid H] {N : H →+ ℝ} (c : NovikovSeries R H N)
    (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    letI := module R V N
    letI := module R U N
    convolutionₗ β (c • v) w = c • convolutionₗ β v w := by
  rw [convolutionₗ_apply, convolutionₗ_apply, smul_eq_convolution, smul_eq_convolution]
  exact convolution_assoc _ _ _ _ (fun r x y => by simp) c v w

/-- **Novikov scalars in the second series.** Over a commutative exponent monoid, convolution
along a bilinear map commutes with the action of the Novikov ring on the second series. -/
theorem convolutionₗ_smul_right [AddCommMonoid H] {N : H →+ ℝ} (c : NovikovSeries R H N)
    (v : NovikovSeries V H N) (w : NovikovSeries W H N) :
    letI := module R W N
    letI := module R U N
    convolutionₗ β v (c • w) = c • convolutionₗ β v w := by
  let := module R V N
  -- move `c` from `w` to `v`, where it acts through the flipped scalar multiplication
  have hvc : convolution (smulAddHom R V).flip v c = c • v := by
    rw [smul_eq_convolution]
    exact convolution_flip _ c v
  rw [← convolutionₗ_smul_left, ← hvc, convolutionₗ_apply, convolutionₗ_apply, smul_eq_convolution]
  exact (convolution_assoc _ _ _ _ (fun x r y => by simp) v c w).symm

end NovikovScalars

section Associativity

variable {R H : Type*} [CommSemiring R] {V₁ V₂ V₃ W W' U : Type*} [AddCommMonoid V₁]
  [Module R V₁] [AddCommMonoid V₂] [Module R V₂] [AddCommMonoid V₃] [Module R V₃]
  [AddCommMonoid W] [Module R W] [AddCommMonoid W'] [Module R W'] [AddCommMonoid U] [Module R U]

/-- **Associativity of bilinear convolution.** Convolving along `β₁` and then `β` agrees with
convolving along `β₂` and then `β'` whenever `β (β₁ x y) z = β' x (β₂ y z)`. -/
theorem convolutionₗ_assoc [AddMonoid H] {N : H →+ ℝ} (β₁ : V₁ →ₗ[R] V₂ →ₗ[R] W)
    (β : W →ₗ[R] V₃ →ₗ[R] U) (β₂ : V₂ →ₗ[R] V₃ →ₗ[R] W') (β' : V₁ →ₗ[R] W' →ₗ[R] U)
    (hβ : ∀ x y z, β (β₁ x y) z = β' x (β₂ y z)) (a : NovikovSeries V₁ H N)
    (b : NovikovSeries V₂ H N) (c : NovikovSeries V₃ H N) :
    convolutionₗ β (convolutionₗ β₁ a b) c = convolutionₗ β' a (convolutionₗ β₂ b c) := by
  simp only [convolutionₗ_apply]
  exact convolution_assoc _ _ _ _ (fun x y z => by simpa using hβ x y z) a b c

/-- **Convolution along the flipped bilinear map.** Over a commutative exponent monoid, convolving
`w` and `v` along `β.flip` is convolving `v` and `w` along `β`. -/
theorem convolutionₗ_flip [AddCommMonoid H] {N : H →+ ℝ} (β : V₁ →ₗ[R] V₂ →ₗ[R] U)
    (v : NovikovSeries V₁ H N) (w : NovikovSeries V₂ H N) :
    convolutionₗ β.flip w v = convolutionₗ β v w := by
  have hβ : LinearMap.toAddMonoidHom'.comp β.flip.toAddMonoidHom =
      (LinearMap.toAddMonoidHom'.comp β.toAddMonoidHom).flip := by
    ext y x
    simp
  rw [convolutionₗ_apply, convolutionₗ_apply, hβ, convolution_flip]

end Associativity

section Map

variable {R H H' : Type*} [CommSemiring R] [AddZeroClass H] [AddZeroClass H'] {N : H →+ ℝ}
  {N' : H' →+ ℝ} {V W U V' W' U' : Type*} [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W] [AddCommMonoid U] [Module R U] [AddCommMonoid V'] [Module R V'] [AddCommMonoid W']
  [Module R W'] [AddCommMonoid U'] [Module R U']

/-- **Pushforward is natural for bilinear convolution.** If the coefficient maps `ρ`, `σ` and `τ`
intertwine the bilinear maps, `τ (β x y) = β' (ρ x) (σ y)`, then pushing a convolution forward
along a period-rescaling exponent homomorphism `φ` is the convolution of the pushforwards. -/
theorem map_convolutionₗ (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    {β : V →ₗ[R] W →ₗ[R] U} {β' : V' →ₗ[R] W' →ₗ[R] U'} {ρ : V →+ V'} {σ : W →+ W'}
    {τ : U →+ U'} (hβ : ∀ x y, τ (β x y) = β' (ρ x) (σ y)) (v : NovikovSeries V H N)
    (w : NovikovSeries W H N) :
    map τ φ hφ (convolutionₗ β v w) = convolutionₗ β' (map ρ φ hφ v) (map σ φ hφ w) := by
  rw [convolutionₗ_apply, convolutionₗ_apply]
  exact map_convolution φ hφ (fun x y => by simpa using hβ x y) v w

end Map

end NovikovSeries

end TauCeti
