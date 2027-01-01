/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.Coset.SubgroupOf

/-!
# Constant terms of Hecke functions

Let `K` and `H` be subgroups of a group `G`, and let `f` be a Hecke function of level `K` with
values in a commutative semiring `A`. The *constant term* of `f` along `H` at `g : G` is the finite
sum

`∑ f (g * u)`, over `u` in `H ⧸ (K ∩ H)`.

It depends only on the double coset `K g H`. Let `G` be the group of points of an unramified
reductive group over a nonarchimedean local field, `T` a maximal split torus, `H` the unipotent
radical of a minimal parabolic subgroup containing `T`, and `K` the hyperspecial maximal compact
subgroup attached to a hyperspecial vertex in the apartment of `T`. For `g` in `T`, these are the
coefficients of the unnormalized Satake transform of `f`.

This generalizes the constant terms on `GL_n` of
`TauCeti.NumberTheory.HeckeRing.GLn.ConstantTerm.Basic`, where `H` is the group of upper
unitriangular matrices and `g` a diagonal matrix of powers of a uniformizer.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.constantTerm`: the constant terms along `H`, as a linear map.

## Main results

* `Subgroup.HeckeFunctionAlgebra.constantTerm_mul_left` and
  `Subgroup.HeckeFunctionAlgebra.constantTerm_mul_right`: invariance under `K` and `H`.
* `Subgroup.HeckeFunctionAlgebra.constantTerm_eq_self`: for `H ≤ K`, in particular for `H = 1`, the
  constant terms of `f` are its values.
* `Subgroup.HeckeFunctionAlgebra.constantTerm_one`: the constant term of the unit of the Hecke
  algebra is the indicator function of `K * H`.
* `Subgroup.HeckeFunctionAlgebra.finite_support_constantTerm_comp`: a Hecke function has only
  finitely many nonzero constant terms along a family of elements `g` for which the sets `g H K` are
  pairwise disjoint.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over `p`-adic fields*,
  Publ. Math. IHÉS 18 (1963), 5–69.
-/

public section

open TauCeti
open scoped Pointwise

namespace Subgroup.HeckeFunctionAlgebra

variable {G A : Type*} [Group G] [CommSemiring A] {K : Subgroup G} (H : Subgroup G)

/-- The constant terms of a Hecke function `f` of level `K` along a subgroup `H`: the value at `g`
is the sum of `f (g * u)` over `u` in `H ⧸ (K ∩ H)`, a sum with finitely many nonzero terms. -/
noncomputable def constantTerm : K.HeckeFunctionAlgebra A →ₗ[A] G → A where
  toFun f g := ∑ᶠ u : H ⧸ K.subgroupOf H, f (g * (u.out : G))
  map_add' f f' := funext fun g ↦ by
    simp only [add_apply, Pi.add_apply, finsum_add_distrib (f.finite_support_apply_mul_out H g)
      (f'.finite_support_apply_mul_out H g)]
  map_smul' c f := funext fun g ↦ by
    simp only [smul_apply, Pi.smul_apply, RingHom.id_apply,
      smul_finsum' c (f.finite_support_apply_mul_out H g)]

/-- The defining sum of the constant term at `g`. -/
theorem constantTerm_apply (f : K.HeckeFunctionAlgebra A) (g : G) :
    constantTerm H f g = ∑ᶠ u : H ⧸ K.subgroupOf H, f (g * (u.out : G)) :=
  (rfl)

/-- Constant terms are invariant under the level on the left. -/
@[simp]
theorem constantTerm_mul_left (f : K.HeckeFunctionAlgebra A) {k : G} (hk : k ∈ K) (g : G) :
    constantTerm H f (k * g) = constantTerm H f g := by
  simp only [constantTerm_apply, mul_assoc k, f.isHeckeFunction.mul_left _ hk]

/-- Constant terms along `H` are invariant under `H` on the right. -/
@[simp]
theorem constantTerm_mul_right (f : K.HeckeFunctionAlgebra A) (g : G) {h : G} (hh : h ∈ H) :
    constantTerm H f (g * h) = constantTerm H f g := by
  lift h to H using hh
  rw [constantTerm_apply, constantTerm_apply]
  refine (finsum_congr fun u ↦ ?_).trans (finsum_comp_equiv (MulAction.toPerm h))
  -- The elements `g * h * u.out` and `g * (h • u).out` lie in the same coset of `K`.
  rw [← f.apply_out, ← QuotientGroup.mk_mul_out_smul, f.apply_out, MulAction.toPerm_apply]

/-- If `H` is contained in the level, the constant terms of a Hecke function are its values. -/
theorem constantTerm_eq_self {H : Subgroup G} (hH : H ≤ K) (f : K.HeckeFunctionAlgebra A) :
    constantTerm H f = f := by
  ext g
  have : Subsingleton (H ⧸ K.subgroupOf H) := by
    rw [subgroupOf_eq_top.mpr hH]
    exact QuotientGroup.subsingleton_quotient_top
  rw [constantTerm_apply, finsum_eq_single _ (QuotientGroup.mk 1) fun u hu ↦
    (hu (Subsingleton.elim _ _)).elim, apply_mul_out_subgroupOf, OneMemClass.coe_one, mul_one]

/-- The constant terms of a Hecke function along the trivial subgroup are its values. -/
@[simp]
theorem constantTerm_bot (f : K.HeckeFunctionAlgebra A) : constantTerm ⊥ f = f :=
  constantTerm_eq_self bot_le f

/-- A nonzero constant term at `g` comes from a nonzero value on `g H`. -/
theorem exists_apply_mul_ne_zero_of_constantTerm_ne_zero {f : K.HeckeFunctionAlgebra A} {g : G}
    (h : constantTerm H f g ≠ 0) : ∃ u ∈ H, f (g * u) ≠ 0 := by
  rw [constantTerm_apply] at h
  obtain ⟨u, hu⟩ := exists_ne_zero_of_finsum_ne_zero h
  exact ⟨u.out, u.out.property, hu⟩

/-- The constant term of the unit of the Hecke algebra is the indicator function of `K * H`. -/
@[simp]
theorem constantTerm_one :
    constantTerm H (1 : K.HeckeFunctionAlgebra A) = Set.indicator (K * H : Set G) 1 := by
  ext g
  by_cases hg : g ∈ (K * H : Set G)
  · obtain ⟨k, hk, h, hh, rfl⟩ := hg
    -- By invariance the value is that at `1`, where only the trivial coset contributes.
    have hne (u : H ⧸ K.subgroupOf H) (hu : u ≠ QuotientGroup.mk 1) :
        (1 : K.HeckeFunctionAlgebra A) (1 * (u.out : G)) = 0 := by
      rw [coe_one, one_mul, Set.indicator_of_notMem]
      exact fun h ↦ hu (QuotientGroup.out_mem_iff.1 (mem_subgroupOf.2 h))
    rw [Set.indicator_of_mem (Set.mul_mem_mul hk hh), Pi.one_apply, constantTerm_mul_right H _ _ hh,
      ← mul_one k, constantTerm_mul_left H _ hk, constantTerm_apply, finsum_eq_single _ _ hne,
      apply_mul_out_subgroupOf]
    simp
  · rw [Set.indicator_of_notMem hg]
    by_contra hne
    obtain ⟨u, hu, hgu⟩ := exists_apply_mul_ne_zero_of_constantTerm_ne_zero H hne
    rw [coe_one] at hgu
    exact hg ⟨g * u, Set.mem_of_indicator_ne_zero hgu, u⁻¹, H.inv_mem hu, mul_inv_cancel_right g u⟩

/-- Let `t` be a family of elements of `G` such that the sets `t a * H * K` are pairwise disjoint.
Then only finitely many of the constant terms of a Hecke function at the elements `t a` are nonzero.
-/
theorem finite_support_constantTerm_comp {Λ : Type*} {t : Λ → G}
    (ht : ∀ ⦃a b u u'⦄, u ∈ H → u' ∈ H → (t a * u)⁻¹ * (t b * u') ∈ K → a = b)
    (f : K.HeckeFunctionAlgebra A) :
    (Function.support fun a ↦ constantTerm H f (t a)).Finite :=
  (finite_setOf_exists_apply_mul_ne_zero ht (fun g _ hk ↦ f.isHeckeFunction.mul_right g hk)
    f.isHeckeFunction.finite_support).subset
      fun _ ha ↦ exists_apply_mul_ne_zero_of_constantTerm_ne_zero H ha

end Subgroup.HeckeFunctionAlgebra
