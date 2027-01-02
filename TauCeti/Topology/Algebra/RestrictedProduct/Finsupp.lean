/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic

/-!
# Restricted products and finitely supported functions

With the trivial submonoid at each coordinate, the cofinite restriction requires precisely
that only finitely many coordinates differ from the identity.
`RestrictedProduct.addEquivFinsupp` expresses this identification in additive notation.

## Valuation vectors

Let `v i : G i → A` be homomorphisms to an additive monoid that are trivial on the subgroups `U i`.
Almost all coordinates of an element `x` of the restricted product `Πʳ i, [G i, U i]` lie in the
`U i`, so the family `v i (x i)` has finite support, and `x ↦ (v i (x i))_i` is a homomorphism from
the restricted product to `ι →₀ A`. It is surjective when every `v i` is, and if `U i` is the kernel
of `v i` for every `i`, its kernel is the subgroup of integral points.

The example to keep in mind is the vector of valuations of a finite idele, whose kernel is the group
of ideles that are units at every finite place.

## Main definitions

* `RestrictedProduct.addEquivFinsupp`: the restricted power relative to the trivial submonoid, as
  finitely supported functions.
* `TauCeti.restrictedProductFinsupp`: the homomorphism `x ↦ (v i (x i))_i`.
* `TauCeti.restrictedProductFinsuppQuotientEquiv`: the isomorphism that it induces on the
  quotient by the integral points.
* `TauCeti.restrictedProductZPow`: the family of the `t i ^ n i`, for finitely supported exponents
  `n i`.

## Main results

* `TauCeti.ker_restrictedProductFinsupp`: its kernel is the subgroup of integral points.
* `TauCeti.restrictedProductFinsupp_surjective`: it is surjective when every `v i` is.
* `TauCeti.restrictedProductFinsupp_restrictedProductZPow`: if `v i (t i) = 1` for every `i`, the
  valuation vector of the family of the `t i ^ n i` is `n`.

## References

* A. Weil, *Basic Number Theory*, Chapter IV.
-/

public section

open scoped RestrictedProduct

namespace RestrictedProduct

open Filter

variable (ι H : Type*) [MulOneClass H]

/-- The restricted power relative to the trivial submonoid, written as finitely
supported functions in additive notation. -/
noncomputable def addEquivFinsupp :
    Additive (Πʳ _ : ι, [H, (⊥ : Submonoid H)]) ≃+ (ι →₀ Additive H) where
  toFun f := Finsupp.ofSupportFinite (fun i ↦ Additive.ofMul (f.toMul i))
    (mem_cofinite.mp (f.toMul.eventually.mono fun _ hi ↦ Submonoid.mem_bot.mp hi))
  invFun f := Additive.ofMul (RestrictedProduct.mk (fun i ↦ (f i).toMul)
    (mem_cofinite.mpr (f.support.finite_toSet.subset fun {_} hi ↦
      Finsupp.mem_support_iff.mpr fun h ↦
        hi (Submonoid.mem_bot.mpr (congrArg Additive.toMul h)))))
  left_inv _ := Additive.toMul.injective (DFunLike.ext _ _ fun _ ↦ rfl)
  right_inv _ := Finsupp.ext fun _ ↦ rfl
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl

/-- The finitely supported function records each coordinate in additive notation. -/
@[simp]
theorem addEquivFinsupp_apply_apply
    (f : Additive (Πʳ _ : ι, [H, (⊥ : Submonoid H)])) (i : ι) :
    (addEquivFinsupp ι H f i).toMul = f.toMul i :=
  -- Finsupp.ofSupportFinite retains the given coordinate function.
  (rfl)

/-- The inverse equivalence reads each coordinate in multiplicative notation. -/
@[simp]
theorem addEquivFinsupp_symm_apply_apply (f : ι →₀ Additive H) (i : ι) :
    ((addEquivFinsupp ι H).symm f).toMul i = (f i).toMul :=
  -- RestrictedProduct.mk retains the given coordinate function.
  (rfl)

end RestrictedProduct

namespace TauCeti

variable {ι A : Type*} {G : ι → Type*} [∀ i, Group (G i)] [AddMonoid A] {U : ∀ i, Subgroup (G i)}
  (v : ∀ i, G i →* Multiplicative A)

/-- **The homomorphism `x ↦ (v i (x i))_i`** from a restricted product of the `G i` with respect to
subgroups on which the `v i` are trivial to the finitely supported functions. -/
noncomputable def restrictedProductFinsupp (hv : ∀ i, U i ≤ (v i).ker) :
    (Πʳ i, [G i, (U i : Set (G i))]) →* Multiplicative (ι →₀ A) where
  toFun x := .ofAdd <| Finsupp.ofSupportFinite (fun i ↦ (v i (x i)).toAdd) <|
    (Filter.eventually_cofinite.mp x.eventually).subset fun i hi h ↦
      hi (congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp (hv i h)))
  map_one' := Multiplicative.toAdd.injective <| Finsupp.ext fun i ↦ by
    simp [Finsupp.ofSupportFinite_coe]
  map_mul' x y := Multiplicative.toAdd.injective <| Finsupp.ext fun i ↦ by
    simp [Finsupp.ofSupportFinite_coe]

/-- The coordinates of `restrictedProductFinsupp`. -/
@[simp]
theorem toAdd_restrictedProductFinsupp_apply (hv : ∀ i, U i ≤ (v i).ker)
    (x : Πʳ i, [G i, (U i : Set (G i))]) (i : ι) :
    (restrictedProductFinsupp v hv x).toAdd i = (v i (x i)).toAdd :=
  (rfl)

/-- On an element supported at one index, `restrictedProductFinsupp` is supported there. -/
@[simp]
theorem restrictedProductFinsupp_mulSingle [DecidableEq ι] (hv : ∀ i, U i ≤ (v i).ker) (i : ι)
    (g : G i) :
    restrictedProductFinsupp v hv (RestrictedProduct.mulSingle U i g) =
      .ofAdd (Finsupp.single i (v i g).toAdd) := by
  refine Multiplicative.toAdd.injective (Finsupp.ext fun j ↦ ?_)
  rw [toAdd_restrictedProductFinsupp_apply, toAdd_ofAdd]
  obtain rfl | hj := eq_or_ne j i
  · simp
  · simp [hj]

/-- **The kernel of `restrictedProductFinsupp` is the subgroup of integral points** when `U i` is
the kernel of `v i` for every `i`. -/
theorem ker_restrictedProductFinsupp (hv : ∀ i, (v i).ker = U i) :
    (restrictedProductFinsupp v fun i ↦ (hv i).ge).ker = integralSubgroup U := by
  ext x
  simp [mem_integralSubgroup, ← hv, MonoidHom.mem_ker, ← toAdd_eq_zero, Finsupp.ext_iff]

/-- `restrictedProductFinsupp` is surjective when every `v i` is. -/
theorem restrictedProductFinsupp_surjective (hv : ∀ i, U i ≤ (v i).ker)
    (h : ∀ i, Function.Surjective (v i)) : Function.Surjective (restrictedProductFinsupp v hv) := by
  classical
  intro n
  choose g hg using fun i ↦ h i (.ofAdd (n.toAdd i))
  have hn : ∀ᶠ i in Filter.cofinite, n.toAdd i = 0 :=
    Filter.eventually_cofinite.mpr <| by
      simpa [Function.HasFiniteSupport, Function.support] using n.toAdd.hasFiniteSupport
  have hx : ∀ᶠ i in Filter.cofinite, (if n.toAdd i = 0 then 1 else g i) ∈ (U i : Set (G i)) :=
    hn.mono fun i hi ↦ by simp [hi]
  refine ⟨.mk _ hx, Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)⟩
  rw [toAdd_restrictedProductFinsupp_apply, RestrictedProduct.mk_apply]
  split_ifs with hi
  · rw [map_one, hi, toAdd_one]
  · rw [hg, toAdd_ofAdd]

section Quotient

variable {B : Type*} [AddGroup B] {w : ∀ i, G i →* Multiplicative B}

/-- **The restricted product modulo its integral points is the group of finitely supported
functions**, by the valuation vector `restrictedProductFinsupp`, when `U i` is the kernel of a
surjection `w i` for every `i`. For the finite ideles of a number field and the valuations, this
identifies the quotient by the ideles that are units at every finite place with the group of
fractional ideals. -/
noncomputable def restrictedProductFinsuppQuotientEquiv [(integralSubgroup U).Normal]
    (hw : ∀ i, Function.Surjective (w i)) (hU : ∀ i, (w i).ker = U i) :
    RestrictedProductGroup U ⧸ integralSubgroup U ≃* Multiplicative (ι →₀ B) :=
  QuotientGroup.liftEquiv _ (restrictedProductFinsupp_surjective w (fun i ↦ (hU i).ge) hw)
    (ker_restrictedProductFinsupp w hU).symm

/-- `restrictedProductFinsuppQuotientEquiv` sends the class of `x` to its valuation vector. -/
@[simp]
theorem restrictedProductFinsuppQuotientEquiv_coe [(integralSubgroup U).Normal]
    (hw : ∀ i, Function.Surjective (w i)) (hU : ∀ i, (w i).ker = U i)
    (x : RestrictedProductGroup U) :
    restrictedProductFinsuppQuotientEquiv hw hU x =
      restrictedProductFinsupp w (fun i ↦ (hU i).ge) x :=
  QuotientGroup.liftEquiv_coe ..

end Quotient

section ZPow

variable (U) (t : ∀ i, G i)

/-- **The family of the `t i ^ n i`**, for a finitely supported family of exponents `n i`, in the
restricted product. -/
def restrictedProductZPow (n : ι →₀ ℤ) : RestrictedProductGroup U :=
  ⟨fun i ↦ t i ^ n i, (Filter.eventually_cofinite.mpr n.hasFiniteSupport).mono
    fun i (hi : n i = 0) ↦ by simp [hi]⟩

/-- The coordinates of `restrictedProductZPow`. -/
@[simp]
theorem restrictedProductZPow_apply (n : ι →₀ ℤ) (i : ι) :
    restrictedProductZPow U t n i = t i ^ n i :=
  (rfl)

/-- The family with all exponents `0` is the identity. -/
@[simp]
theorem restrictedProductZPow_zero : restrictedProductZPow U t 0 = 1 :=
  RestrictedProduct.ext _ _ fun i ↦ by simp

/-- `restrictedProductZPow` sends sums of exponents to products. -/
theorem restrictedProductZPow_add (n n' : ι →₀ ℤ) :
    restrictedProductZPow U t (n + n') =
      restrictedProductZPow U t n * restrictedProductZPow U t n' :=
  RestrictedProduct.ext _ _ fun i ↦ by simp [zpow_add]

/-- The family with the single exponent `k` at `i` is `t i ^ k` placed at `i`. -/
@[simp]
theorem restrictedProductZPow_single [DecidableEq ι] (i : ι) (k : ℤ) :
    restrictedProductZPow U t (Finsupp.single i k) = RestrictedProduct.mulSingle U i (t i ^ k) := by
  refine RestrictedProduct.ext _ _ fun j ↦ ?_
  obtain rfl | hj := eq_or_ne j i
  · simp
  · simp [hj]

variable {U t} in
/-- **If `v i (t i) = 1` for every `i`, the valuation vector of the family of the `t i ^ n i` is
`n`.** -/
theorem restrictedProductFinsupp_restrictedProductZPow (v : ∀ i, G i →* Multiplicative ℤ)
    (hv : ∀ i, U i ≤ (v i).ker) (ht : ∀ i, v i (t i) = .ofAdd 1) (n : ι →₀ ℤ) :
    restrictedProductFinsupp v hv (restrictedProductZPow U t n) = .ofAdd n :=
  Multiplicative.toAdd.injective <| Finsupp.ext fun i ↦ by simp [ht]

end ZPow

end TauCeti
