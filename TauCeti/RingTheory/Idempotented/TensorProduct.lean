/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic
public import TauCeti.RingTheory.Idempotented.Basic
public import TauCeti.RingTheory.Idempotents.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Tensor products and idempotented algebras

## The multiplication map `H ⊗_H M → M` over a nonunital algebra

Let `A` be a commutative ring, `H` a nonunital `A`-algebra and `M` a module over the unitization
`A ⊕ H` (a left `H`-module) whose `A`-module structure is the restriction of scalars. The tensor
product `H ⊗_H M` is the quotient of `H ⊗_A M` by the elements `h h' ⊗ m - h ⊗ h' m`
(`TauCeti.TensorOverSelf A H M`). It is the tensor product `TauCeti.BalancedTensorProduct` balanced
over the unitization, which acts on `H` on the right by multiplication, so the `A`-part of the
relations holds already in `H ⊗_A M`. Linear maps out of it are induced by bilinear maps balanced
over `H` (`TauCeti.TensorOverSelf.lift`). The action of `H` on `M` induces the multiplication map
`TauCeti.TensorOverSelf.mulMap : H ⊗_H M → M`, `h ⊗ m ↦ h m`, whose range is the nondegenerate part
`H M` (`TauCeti.TensorOverSelf.range_mulMap`).

Suppose `H` has left local units: for each `h : H` there is some `e : H` with `e * h = h`.
This holds in particular for idempotented `H`, but neither `h * e = h` nor `e * e = e` is needed.
The multiplication map is then injective for every `M`: an element of `H ⊗_H M` is `g ⊗ x`
where `g` is a common left unit of its left factors and `x` its image in `M`.
So it is bijective when `M` is nondegenerate (`TauCeti.TensorOverSelf.mulMap_bijective`), and its
inverse sends `m` to `e ⊗ m` for any `e : H` with `e m = m`
(`TauCeti.TensorOverSelf.mulLinearEquiv_symm_apply`). The relations
`h h' ⊗ m - h ⊗ h' m` are needed for this: in `H ⊗_A M` itself, `e ⊗ m` can depend on the local
unit `e`.

## The tensor product of two idempotented algebras

Finitely many elements of `H ⊗_A H'` involve finitely many elements of `H` and of `H'`. If `e` and
`f` are local units of these, then `e ⊗ f` is a local unit of the given elements. So `H ⊗_A H'` is
idempotented if `H` and `H'` are.

## Main definitions

* `TauCeti.TensorOverSelf A H M`: the tensor product `H ⊗_H M`.
* `TauCeti.TensorOverSelf.lift`: the linear map `H ⊗_H M → N` induced by a balanced bilinear map.
* `TauCeti.TensorOverSelf.mulMap`: the multiplication map `H ⊗_H M → M`.
* `TauCeti.TensorOverSelf.mulLinearEquiv`: the isomorphism `H ⊗_H M ≃ M` for `H` with left local
  units and nondegenerate `M`.

## Main results

* `TauCeti.TensorOverSelf.range_mulMap`: `mulMap` has range `H M`, the nondegenerate part.
* `TauCeti.TensorOverSelf.mulMap_injective`: `mulMap` is injective if `H` has left local units.
* `TauCeti.TensorOverSelf.mulMap_bijective`: it is then bijective for nondegenerate `M`.
* `TauCeti.TensorOverSelf.mulLinearEquiv_symm_apply_smul`: the inverse sends `h m` to `h ⊗ m`.
* `TauCeti.TensorOverSelf.mulLinearEquiv_symm_apply`: in particular, it sends `m` to `e ⊗ m` for
  any `e` fixing `m`.
* `TauCeti.exists_finset_forall_tmul_mul_eq_self`: local units of `H ⊗_A H'` of the form `e ⊗ f`.
* `TauCeti.isIdempotented_tensorProduct`: `H ⊗_A H'` is idempotented if `H` and `H'` are.

## References

* J. N. Bernstein, *Le "centre" de Bernstein*, edited by P. Deligne, in *Représentations des groupes
  réductifs sur un corps local*, Hermann, Paris (1984), §1.1–§1.2.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable (A H : Type*) [CommRing A] [NonUnitalRing H] [Module A H] [IsScalarTower A H H]
  [SMulCommClass A H H] (M : Type*) [AddCommGroup M] [Module (Unitization A H) M] [Module A M]

/-- **The tensor product `H ⊗_H M`**: the quotient of `H ⊗_A M` by the elements
`h h' ⊗ m - h ⊗ h' m`, as the tensor product balanced over the unitization `A ⊕ H`, which acts on
`H` on the right by multiplication (`Unitization.instModuleMulOpposite`). -/
abbrev TensorOverSelf := BalancedTensorProduct A (Unitization A H) H M

namespace TensorOverSelf

open BalancedTensorProduct (tmul)

variable {A H M}

/-- `h h' ⊗ m = h ⊗ h' m` in `H ⊗_H M`. -/
theorem tmul_mul (h h' : H) (m : M) :
    tmul A (Unitization A H) (h * h') m =
      tmul A (Unitization A H) h ((h' : Unitization A H) • m) := by
  rw [← Unitization.op_inr_smul (R := A), BalancedTensorProduct.balance]

/-- If `g g₁ = g₁` and `g₁ x = x`, then `g₁ ⊗ x = g ⊗ x`. -/
theorem tmul_eq_tmul_of_mul_eq {g g₁ : H} {x : M} (hg : g * g₁ = g₁)
    (hx : (g₁ : Unitization A H) • x = x) :
    tmul A (Unitization A H) g₁ x = tmul A (Unitization A H) g x := by
  conv_lhs => rw [← hg, tmul_mul, hx]

variable [IsScalarTower A (Unitization A H) M]

/-- **The universal property of `H ⊗_H M`**: a bilinear map `f : H → M → N` which is balanced,
`f (h h') m = f h (h' m)`, induces a linear map `H ⊗_H M → N`, `h ⊗ m ↦ f h m`. -/
def lift {N : Type*} [AddCommGroup N] [Module A N] (f : H →ₗ[A] M →ₗ[A] N)
    (hf : ∀ (h h' : H) (m : M), f (h * h') m = f h ((h' : Unitization A H) • m)) :
    TensorOverSelf A H M →ₗ[A] N :=
  BalancedTensorProduct.lift f fun r h m ↦ by
    -- `r = a + h'` with `a : A` and `h' : H`, and `A` acts on `M` by restriction of scalars
    conv_rhs => rw [← r.inl_fst_add_inr_snd_eq, add_smul, ← Unitization.algebraMap_eq_inl,
      algebraMap_smul]
    simp [Unitization.op_smul_eq, hf]

@[simp]
theorem lift_tmul {N : Type*} [AddCommGroup N] [Module A N] (f : H →ₗ[A] M →ₗ[A] N)
    (hf : ∀ (h h' : H) (m : M), f (h * h') m = f h ((h' : Unitization A H) • m)) (h : H)
    (m : M) : lift f hf (tmul A (Unitization A H) h m) = f h m :=
  BalancedTensorProduct.lift_tmul _ _ _ _

variable (A H M) in
/-- **The multiplication map `H ⊗_H M → M`**, `h ⊗ m ↦ h m`. -/
def mulMap : TensorOverSelf A H M →ₗ[A] M :=
  lift ((Algebra.lsmul A A M).toLinearMap ∘ₗ Unitization.inrHom A A H) fun h h' m ↦ by
    simp [Unitization.inr_mul]

@[simp]
theorem mulMap_tmul (h : H) (m : M) :
    mulMap A H M (tmul A (Unitization A H) h m) = (h : Unitization A H) • m :=
  lift_tmul _ _ h m

/-- **The range of the multiplication map is the nondegenerate part `H M`.** -/
theorem range_mulMap :
    LinearMap.range (mulMap A H M) = (nondegeneratePart A H M).restrictScalars A := by
  -- the range is stable under `A ⊕ H`, as `r (h m) = (r h) m`
  let N : Submodule (Unitization A H) M :=
    { LinearMap.range (mulMap A H M) with
      smul_mem' := by
        rintro r _ ⟨z, rfl⟩
        induction z using BalancedTensorProduct.induction_on with
        | ht h m =>
          exact ⟨tmul A (Unitization A H) (r.fst • h + r.snd * h) m, by
            rw [mulMap_tmul, mulMap_tmul, smul_smul, Unitization.mul_inr]⟩
        | ha x y hx hy =>
          rw [map_add, smul_add]
          exact (LinearMap.range (mulMap A H M)).add_mem hx hy }
  refine le_antisymm ?_ fun x hx ↦ (nondegeneratePart_le_iff (N := N)).2
    (fun h m ↦ ⟨tmul A (Unitization A H) h m, mulMap_tmul h m⟩) hx
  rintro _ ⟨z, rfl⟩
  induction z using BalancedTensorProduct.induction_on with
  | ht h m => simp
  | ha x y hx hy => simpa only [map_add] using add_mem hx hy

variable (hH : ∀ x : H, ∃ e : H, e * x = x)

include hH

/-- If `H` has left local units, every element of `H ⊗_H M` is `g ⊗ x`, for `x` its image in `M`
and some `g : H` with `g x = x`. -/
theorem exists_eq_tmul_mulMap (z : TensorOverSelf A H M) :
    ∃ g : H, z = tmul A (Unitization A H) g (mulMap A H M z) ∧
      (g : Unitization A H) • mulMap A H M z = mulMap A H M z := by
  induction z using BalancedTensorProduct.induction_on with
  | ht h m =>
    obtain ⟨g, hgh⟩ := hH h
    refine ⟨g, ?_, ?_⟩
    · rw [mulMap_tmul, ← tmul_mul, hgh]
    · rw [mulMap_tmul, smul_smul, ← Unitization.inr_mul, hgh]
  | ha z₁ z₂ ih₁ ih₂ =>
    obtain ⟨g₁, h₁, hg₁⟩ := ih₁
    obtain ⟨g₂, h₂, hg₂⟩ := ih₂
    -- Correct `a` on the part of `g₂` it misses without changing its action on `g₁`.
    obtain ⟨a, ha⟩ := hH g₁
    obtain ⟨b, hb⟩ := hH (g₂ - a * g₂)
    let g := b - b * a + a
    have hg (x : H) : g * x = b * (x - a * x) + a * x := by
      simp only [g, add_mul, sub_mul, mul_assoc, mul_sub]
    have e₁ : g * g₁ = g₁ := by rw [hg, ha, sub_self, mul_zero, zero_add]
    have e₂ : g * g₂ = g₂ := by rw [hg, hb, sub_add_cancel]
    refine ⟨g, ?_, ?_⟩
    · conv_lhs => rw [h₁, h₂, tmul_eq_tmul_of_mul_eq e₁ hg₁,
        tmul_eq_tmul_of_mul_eq e₂ hg₂]
      rw [map_add, BalancedTensorProduct.tmul_add]
    · rw [map_add, smul_add, inr_smul_eq_of_mul_eq hg₁ e₁, inr_smul_eq_of_mul_eq hg₂ e₂]

/-- **The multiplication map `H ⊗_H M → M` is injective** if `H` has left local units. -/
theorem mulMap_injective : Function.Injective (mulMap A H M) := by
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨g, hg, -⟩ := exists_eq_tmul_mulMap hH z
  rw [hg, hz, BalancedTensorProduct.tmul_zero]

/-- If `H` has left local units and `M` is nondegenerate, multiplication is bijective. -/
theorem mulMap_bijective (hM : IsNondegenerate A H M) : Function.Bijective (mulMap A H M) :=
  ⟨mulMap_injective hH, LinearMap.range_eq_top.1 <| by
    rw [range_mulMap, hM.nondegeneratePart_eq_top, Submodule.restrictScalars_top]⟩

/-- **The isomorphism `H ⊗_H M ≃ M`** given by multiplication when `H` has left local units and
`M` is nondegenerate. -/
noncomputable def mulLinearEquiv (hM : IsNondegenerate A H M) : TensorOverSelf A H M ≃ₗ[A] M :=
  LinearEquiv.ofBijective (mulMap A H M) (mulMap_bijective hH hM)

@[simp]
theorem mulLinearEquiv_apply (hM : IsNondegenerate A H M) (z : TensorOverSelf A H M) :
    mulLinearEquiv hH hM z = mulMap A H M z :=
  LinearEquiv.ofBijective_apply _ _

/-- The inverse of multiplication sends `h m` to the pure tensor `h ⊗ m`. -/
@[simp]
theorem mulLinearEquiv_symm_apply_smul (hM : IsNondegenerate A H M) (h : H) (m : M) :
    (mulLinearEquiv hH hM).symm ((h : Unitization A H) • m) = tmul A (Unitization A H) h m := by
  rw [LinearEquiv.symm_apply_eq, mulLinearEquiv_apply, mulMap_tmul]

/-- **The inverse of `H ⊗_H M ≃ M` is `m ↦ e ⊗ m`** for any `e : H` with `e m = m`. -/
theorem mulLinearEquiv_symm_apply (hM : IsNondegenerate A H M) {e : H} {m : M}
    (he : (e : Unitization A H) • m = m) :
    (mulLinearEquiv hH hM).symm m = tmul A (Unitization A H) e m := by
  simpa only [he] using mulLinearEquiv_symm_apply_smul hH hM e m

end TensorOverSelf

/-! ### The tensor product of two idempotented algebras -/

section Algebra

variable {A H H' : Type*} [CommSemiring A] [NonUnitalSemiring H] [Module A H]
  [IsScalarTower A H H] [SMulCommClass A H H] [NonUnitalSemiring H'] [Module A H']
  [IsScalarTower A H' H'] [SMulCommClass A H' H']

/-- **Local units of a tensor product.** For finitely many elements `t` of `H ⊗ H'` there are finite
subsets `u` of `H` and `v` of `H'` such that `e ⊗ f` is a two-sided local unit of all `t` as soon as
`e` is a two-sided local unit of all elements of `u` and `f` of all elements of `v`. -/
theorem exists_finset_forall_tmul_mul_eq_self (s : Finset (H ⊗[A] H')) :
    ∃ (u : Finset H) (v : Finset H'), ∀ (e : H) (f : H'), (∀ x ∈ u, e * x = x ∧ x * e = x) →
      (∀ y ∈ v, f * y = y ∧ y * f = y) →
        ∀ t ∈ s, (e ⊗ₜ[A] f) * t = t ∧ t * (e ⊗ₜ[A] f) = t := by
  classical
  choose F hF using TensorProduct.exists_finset (R := A) (M := H) (N := H')
  refine ⟨s.biUnion fun t ↦ (F t).image Prod.fst, s.biUnion fun t ↦ (F t).image Prod.snd,
    fun e f he hf t ht ↦ ?_⟩
  have h (p) (hp : p ∈ F t) : (e * p.1 = p.1 ∧ p.1 * e = p.1) ∧ f * p.2 = p.2 ∧ p.2 * f = p.2 :=
    ⟨he _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ hp⟩),
      hf _ (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image_of_mem _ hp⟩)⟩
  rw [hF t, Finset.mul_sum, Finset.sum_mul]
  constructor <;> refine Finset.sum_congr rfl fun p hp ↦ ?_ <;>
    simp [Algebra.TensorProduct.tmul_mul_tmul, h p hp]

/-- **The tensor product of two idempotented algebras is idempotented.** -/
instance isIdempotented_tensorProduct [IsIdempotented H] [IsIdempotented H'] :
    IsIdempotented (H ⊗[A] H') where
  exists_isIdempotentElem s := by
    obtain ⟨u, v, h⟩ := exists_finset_forall_tmul_mul_eq_self s
    obtain ⟨e, he, heu⟩ := IsIdempotented.exists_isIdempotentElem u
    obtain ⟨f, hf, hfv⟩ := IsIdempotented.exists_isIdempotentElem v
    exact ⟨e ⊗ₜ f, he.tmul hf, h e f heu hfv⟩

end Algebra

end TauCeti
