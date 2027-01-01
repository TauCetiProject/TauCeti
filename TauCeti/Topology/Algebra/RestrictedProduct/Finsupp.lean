/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic

/-!
# Valuation vectors on a restricted product

Let `v i : G i → A` be homomorphisms to an additive monoid that are trivial on the subgroups `U i`.
Almost all coordinates of an element `x` of the restricted product `Πʳ i, [G i, U i]` lie in the
`U i`, so the family `v i (x i)` has finite support, and `x ↦ (v i (x i))_i` is a homomorphism from
the restricted product to `ι →₀ A`. It is surjective when every `v i` is, and if `U i` is the kernel
of `v i` for every `i`, its kernel is the subgroup of integral points.

The example to keep in mind is the vector of valuations of a finite idele, whose kernel is the group
of ideles that are units at every finite place.

## Main definitions

* `TauCeti.restrictedProductFinsupp`: the homomorphism `x ↦ (v i (x i))_i`.

## Main results

* `TauCeti.ker_restrictedProductFinsupp`: its kernel is the subgroup of integral points.
* `TauCeti.restrictedProductFinsupp_surjective`: it is surjective when every `v i` is.

## References

* A. Weil, *Basic Number Theory*, Chapter IV.
-/

public section

open scoped RestrictedProduct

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
  rw [MonoidHom.mem_ker, mem_integralSubgroup, ← Multiplicative.toAdd.injective.eq_iff,
    Finsupp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [toAdd_restrictedProductFinsupp_apply, ← hv i, MonoidHom.mem_ker,
    ← Multiplicative.toAdd.injective.eq_iff]
  rfl

/-- `restrictedProductFinsupp` is surjective when every `v i` is. -/
theorem restrictedProductFinsupp_surjective (hv : ∀ i, U i ≤ (v i).ker)
    (h : ∀ i, Function.Surjective (v i)) : Function.Surjective (restrictedProductFinsupp v hv) := by
  classical
  intro n
  choose g hg using fun i ↦ h i (.ofAdd (n.toAdd i))
  have hn : ∀ᶠ i in Filter.cofinite, n.toAdd i = 0 :=
    Filter.eventually_cofinite.mpr <| by
      simpa [Function.HasFiniteSupport, Function.support] using n.toAdd.hasFiniteSupport
  let x : Πʳ i, [G i, (U i : Set (G i))] := ⟨fun i ↦ if n.toAdd i = 0 then 1 else g i,
    hn.mono fun i hi ↦ by
      beta_reduce
      rw [ite_eq_left hi]
      exact one_mem (U i)⟩
  refine ⟨x, Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)⟩
  rw [toAdd_restrictedProductFinsupp_apply]
  change (v i (if n.toAdd i = 0 then 1 else g i)).toAdd = _
  split_ifs with hi
  · rw [map_one, hi, toAdd_one]
  · rw [hg, toAdd_ofAdd]

end TauCeti
