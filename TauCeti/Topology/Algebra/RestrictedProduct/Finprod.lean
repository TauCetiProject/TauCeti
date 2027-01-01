/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Box

/-!
# Products of local test functions on a restricted product

Let `Πʳ i, [R i, A i]` be the restricted product of topological spaces `R i` with respect to subsets
`A i`, and let `f i : R i → M` be functions with `f i = 1_{A i}` for all but finitely many `i`. Then
`x ↦ ∏ᶠ i, f i (x i)` is a finite product at every point
(`RestrictedProduct.hasFiniteMulSupport_apply_of_eventually_eq_indicator`). If `f i = 1_{A i}` for
all `i` outside a finite set `S`, it is the product over `S` when `x i ∈ A i` for all `i ∉ S`
(`RestrictedProduct.finprod_eq_prod_of_forall_mem`), and `0` otherwise
(`RestrictedProduct.finprod_eq_zero_of_notMem`). If every `f i` is locally constant, so is this
product (`RestrictedProduct.isLocallyConstant_finprod`), and if every `f i` has compact support and
almost every `A i` is closed, the product has compact support
(`RestrictedProduct.hasCompactSupport_finprod`).

For the finite adeles, these are the restricted tensor products `⊗_v f_v` of local test functions.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels
  and A. Fröhlich, eds., *Algebraic Number Theory* (1967), §3.2.
-/

public section

open Filter Function Set Topology
open scoped RestrictedProduct

namespace RestrictedProduct

variable {ι : Type*} {R : ι → Type*} {A : ∀ i, Set (R i)} {M : Type*}

/-- If `f i = 1_{A i}` for all but finitely many `i`, then at every point `x` of the restricted
product `Πʳ i, [R i, A i]` the factors `f i (x i)` are `1` for all but finitely many `i`. -/
theorem hasFiniteMulSupport_apply_of_eventually_eq_indicator [Zero M] [One M]
    {f : ∀ i, R i → M} (hf : ∀ᶠ i in cofinite, f i = (A i).indicator 1)
    (x : Πʳ i, [R i, A i]) :
    HasFiniteMulSupport fun i ↦ f i (x i) :=
  (eventually_cofinite.mp (hf.and x.property)).subset fun i hi ⟨h₁, h₂⟩ ↦ mem_mulSupport.mp hi <| by
    -- `x.property` is stated for the underlying function of `x`, whose value at `i` is `x i`,
    -- and `indicator_of_mem` returns `(1 : R i → M) (x i)`, which is `1`.
    rw [h₁]
    exact indicator_of_mem h₂ 1

/-- If `f i = 1_{A i}` for all `i` outside a finite set `S`, then at a point `x` with `x i ∈ A i`
for all `i ∉ S` the product `∏ᶠ i, f i (x i)` is the product over `S`. -/
theorem finprod_eq_prod_of_forall_mem [Zero M] [CommMonoid M] {f : ∀ i, R i → M} {S : Finset ι}
    (hf : ∀ i ∉ S, f i = (A i).indicator 1) {x : Πʳ i, [R i, A i]} (hx : ∀ i ∉ S, x i ∈ A i) :
    ∏ᶠ i, f i (x i) = ∏ i ∈ S, f i (x i) :=
  finprod_eq_prod_of_mulSupport_subset _ <| mulSupport_subset_iff'.2 fun i hi ↦ by
    rw [hf i hi, indicator_of_mem (hx i hi), Pi.one_apply]

/-- If `f i = 1_{A i}` for all `i` outside a finite set `S`, then the product `∏ᶠ i, f i (x i)`
vanishes at every point `x` with `x i ∉ A i` for some `i ∉ S`. -/
theorem finprod_eq_zero_of_notMem [CommMonoidWithZero M] {f : ∀ i, R i → M} {S : Finset ι}
    (hf : ∀ i ∉ S, f i = (A i).indicator 1) {x : Πʳ i, [R i, A i]} {i : ι} (hi : i ∉ S)
    (hx : x i ∉ A i) :
    ∏ᶠ i, f i (x i) = 0 :=
  finprod_eq_zero _ i (by rw [hf i hi, indicator_of_notMem hx])
    (hasFiniteMulSupport_apply_of_eventually_eq_indicator
      (S.eventually_cofinite_notMem.mono hf) x)

variable [∀ i, TopologicalSpace (R i)]

/-- **Restricted products of locally constant functions are locally constant.** If every `f i` is
locally constant on `R i` and `f i = 1_{A i}` for all but finitely many `i`, then
`x ↦ ∏ᶠ i, f i (x i)` is locally constant on `Πʳ i, [R i, A i]`. -/
theorem isLocallyConstant_finprod [CommMonoidWithZero M] {f : ∀ i, R i → M}
    (hf : ∀ i, IsLocallyConstant (f i)) (hfA : ∀ᶠ i in cofinite, f i = (A i).indicator 1) :
    IsLocallyConstant fun x : Πʳ i, [R i, A i] ↦ ∏ᶠ i, f i (x i) := by
  cases subsingleton_or_nontrivial M
  · exact IsLocallyConstant.of_constant _ fun _ _ ↦ Subsingleton.elim _ _
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x ↦ ?_
  -- Outside the finite set `S`, `A i` is the fibre of `f i` over `1`, hence open, and contains
  -- `x i`; so near `x` all of these coordinates stay in `A i`, where `f i` is `1`.
  let S : Set ι := {i | ¬(f i = (A i).indicator 1 ∧ x i ∈ A i)}
  have hS : S.Finite := eventually_cofinite.mp (hfA.and x.property)
  have hA (i : ι) (hi : i ∉ S) : IsOpen (A i) := by
    convert (hf i).isOpen_fiber (1 : M) using 1
    ext a
    by_cases ha : a ∈ A i <;> simp [(not_not.mp hi).1, ha]
  have hfar : ∀ᶠ y in 𝓝 x, ∀ i ∉ S, y i ∈ A i :=
    eventually_forall_notMem_mem_of_isOpen hA fun i hi ↦ (not_not.mp hi).2
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i ∈ S, f i (y i) = f i (x i) :=
    (eventually_all_finite hS).mpr fun i _ ↦
      (continuous_eval i).continuousAt.eventually ((hf i).eventually_eq (x i))
  filter_upwards [hfar, hnear] with y hy₁ hy₂
  refine finprod_congr fun i ↦ ?_
  by_cases hi : i ∈ S
  · exact hy₂ i hi
  · obtain ⟨h₁, h₂⟩ := not_not.mp hi
    rw [h₁, indicator_of_mem h₂, indicator_of_mem (hy₁ i hi), Pi.one_apply, Pi.one_apply]

/-- **Restricted products of compactly supported functions have compact support.** If every
`f i` has compact support on `R i`, `f i = 1_{A i}` and `A i` is closed for all but finitely many
`i`, then `x ↦ ∏ᶠ i, f i (x i)` has compact support on `Πʳ i, [R i, A i]`. -/
theorem hasCompactSupport_finprod [CommMonoidWithZero M] {f : ∀ i, R i → M}
    (hfc : ∀ i, HasCompactSupport (f i)) (hA : ∀ᶠ i in cofinite, IsClosed (A i))
    (hfA : ∀ᶠ i in cofinite, f i = (A i).indicator 1) :
    HasCompactSupport fun x : Πʳ i, [R i, A i] ↦ ∏ᶠ i, f i (x i) := by
  -- The support lies in the box of the topological supports of the `f i`.
  refine .intro' (K := box fun i ↦ tsupport (f i))
    (isCompact_box hfc ((hfA.and hA).mono fun i ⟨h, hc⟩ ↦ ?_))
    (isClosed_box fun i ↦ isClosed_tsupport _) fun x hx ↦ ?_
  · rw [h, tsupport]
    exact closure_minimal support_indicator_subset hc
  · obtain ⟨i, hi⟩ := not_forall.mp (mt mem_box.mpr hx)
    exact finprod_eq_zero _ i (image_eq_zero_of_notMem_tsupport hi)
      (hasFiniteMulSupport_apply_of_eventually_eq_indicator hfA x)

end RestrictedProduct
