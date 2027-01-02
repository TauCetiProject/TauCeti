/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.InfiniteSum.ConvolutionRing
public import TauCeti.Topology.Algebra.Valued.Integer

/-!
# Convolution rings over the valuation ring of a nonarchimedean field

Let `K` be a nonarchimedean normed field with valuation ring `𝒪[K]`. If a convolution ring `S` over
`𝒪[K]` (`TauCeti.IsConvolutionRing`) consists of the families in `𝒪[K]` that belong to a convolution
ring `T` over `K`, it is the integral subring of `T`, the ring of series in `T` with coefficients in
the closed unit ball.

## Main definitions

* `TauCeti.IsConvolutionRing.integralEquiv`: series over `𝒪[K]` are the integral series over `K`.
-/

public section

open scoped NormedField Valued

namespace TauCeti

namespace IsConvolutionRing

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {S : Submodule 𝒪[K] (ℤ → 𝒪[K])}
  [IsConvolutionRing S] {T : Submodule K (ℤ → K)} [IsConvolutionRing T]

/-- **Series over the valuation ring are the integral series**: if a family of elements of `𝒪[K]`
belongs to `S` exactly when it belongs to `T` as a family of elements of `K`, then the convolution
ring `S` is the integral subring of the convolution ring `T`. -/
def integralEquiv (h : ∀ a : ℤ → 𝒪[K], a ∈ S ↔ (fun n ↦ (a n : K)) ∈ T) : S ≃+* integral T where
  toFun f := ⟨⟨fun n ↦ ((f : ℤ → 𝒪[K]) n : K), (h f).1 f.property⟩,
    mem_integral.2 fun n ↦ Valued.integer.mem_iff_norm_le_one.1 ((f : ℤ → 𝒪[K]) n).property⟩
  invFun f := ⟨fun n ↦ ⟨(f.val : ℤ → K) n,
      Valued.integer.mem_iff_norm_le_one.2 (mem_integral.1 f.property n)⟩,
    (h _).2 f.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' f g := Subtype.ext <| ext fun n ↦ by
    refine ((hasSum_coeff_mul f g n).map (algebraMap 𝒪[K] K) continuous_subtypeVal).unique ?_
    simpa [Function.comp_def, Algebra.algebraMap_ofSubsemiring_apply] using
      hasSum_coeff_mul (S := T) ⟨_, (h f).1 f.property⟩ ⟨_, (h g).1 g.property⟩ n
  map_add' _ _ := rfl

@[simp]
theorem coe_integralEquiv_apply {h : ∀ a : ℤ → 𝒪[K], a ∈ S ↔ (fun n ↦ (a n : K)) ∈ T} (f : S)
    (n : ℤ) : ((integralEquiv h f : T) : ℤ → K) n = ((f : ℤ → 𝒪[K]) n : K) := (rfl)

@[simp]
theorem coe_integralEquiv_symm_apply {h : ∀ a : ℤ → 𝒪[K], a ∈ S ↔ (fun n ↦ (a n : K)) ∈ T}
    (f : integral T) (n : ℤ) :
    ((((integralEquiv h).symm f : S) : ℤ → 𝒪[K]) n : K) = ((f : T) : ℤ → K) n := (rfl)

end IsConvolutionRing

end TauCeti
