/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Birkbeck
-/
module

public import Mathlib.Algebra.Order.Group.Cyclic
public import Mathlib.Algebra.Order.Hom.MonoidWithZero
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.Extension
import Mathlib.Algebra.Order.Monoid.Submonoid
import TauCeti.Algebra.GroupWithZero.Range

/-!
# Transporting the value group along an equivalence of valuations

Mathlib's `Valuation.IsEquiv.orderMonoidIso` transports value groups along an equivalence
of valuations. This file records its functoriality, using the corresponding results for
`Valuation.IsEquiv.orderMonoidIso₀` on value groups with zero adjoined, its compatibility with
restricting a valuation along a ring homomorphism, and its rigidity for cyclic value groups: two
equivalent valuations into a linearly ordered commutative group with zero whose value groups are
the same cyclic subgroup of the units of the target are equal. That the value groups are
isomorphic as ordered groups is not enough: equivalence always provides such an isomorphism.

It also moves values from an extension to the base: an extension of `vK` some positive power of
whose values are values of `vK` is equivalent to a valuation with values in the codomain of `vK`.

## Main results

* `Valuation.IsEquiv.orderMonoidIso_symm_eq`,
  `Valuation.IsEquiv.orderMonoidIso_self` and
  `Valuation.IsEquiv.orderMonoidIso_trans_eq` : the transport respects inverses, identities
  and composition.
* `Valuation.valueMonoid_comap_le`, `Valuation.valueGroup_comap_le`,
  `Valuation.valueGroup_comap_eq_of_forall_exists_map_eq`,
  `Valuation.valueGroup_comap_eq_of_surjective`, `Valuation.val_valueGroup_mk_comap`, and
  `Valuation.IsEquiv.map_orderMonoidIso_subgroupOf_valueGroup_comap` : restriction of value
  monoids and value groups along ring homomorphisms, and transport of restricted value subgroups
  under valuation equivalence.
* `Valuation.eq_of_isEquiv_of_valueGroup_eq`: two equivalent valuations into a linearly ordered
  commutative group with zero `Γ₀` whose value groups are equal and cyclic, as subgroups of `Γ₀ˣ`,
  are equal.
* `Valuation.HasExtension.exists_isEquiv_map_algebraMap_eq_pow`: if `vL` extends `vK` and, for some
  `n ≠ 0`, the `n`-th power of every value of `vL` is attained on `K`, then `vL` is equivalent to a
  valuation with values in the codomain of `vK` that restricts to `vK ^ n` on `K`. Extensions that
  admit a common such `n` thus become comparable, with the same restriction to `K`.

-/

public section

namespace Valuation

open MonoidWithZeroHom LinearOrderedCommGroup

section MonoidWithZero

variable {R S Γ : Type*} [LinearOrderedCommMonoidWithZero Γ]

/-- Restricting a valuation along a ring homomorphism shrinks its value monoid. -/
theorem valueMonoid_comap_le [Ring R] [Ring S] (w : Valuation S Γ) (f : R →+* S) :
    (w.comap f).valueMonoid ≤ w.valueMonoid := by
  intro γ hγ
  simp only [mem_valueMonoid_iff, Set.mem_preimage, Set.mem_range,
    _root_.Valuation.coe_toMonoidWithZeroHom] at hγ ⊢
  obtain ⟨r, hr⟩ := hγ
  exact ⟨f r, by simpa only [comap_apply] using hr⟩

/-- Restricting a valuation along a ring homomorphism shrinks its value group. -/
theorem valueGroup_comap_le [Ring R] [Ring S] (w : Valuation S Γ) (f : R →+* S) :
    (w.comap f).valueGroup ≤ w.valueGroup :=
  Subgroup.closure_mono (w.valueMonoid_comap_le f)

/-- Restricting a valuation along a ring homomorphism preserves its value group when every
nonzero value is attained on the image. -/
theorem valueGroup_comap_eq_of_forall_exists_map_eq [Ring R] [Ring S] (w : Valuation S Γ)
    {f : R →+* S} (h : ∀ s, w s ≠ 0 → ∃ r, w (f r) = w s) :
    (w.comap f).valueGroup = w.valueGroup := by
  rcases subsingleton_or_nontrivial Γ with _ | _
  · exact Subsingleton.elim _ _
  refine le_antisymm (w.valueGroup_comap_le f) (Subgroup.closure_mono fun γ hγ ↦ ?_)
  simp only [SetLike.mem_coe, mem_valueMonoid_iff, Set.mem_preimage, Set.mem_range,
    _root_.Valuation.coe_toMonoidWithZeroHom] at hγ ⊢
  obtain ⟨s, hs⟩ := hγ
  obtain ⟨r, hr⟩ := h s (hs ▸ γ.ne_zero)
  exact ⟨r, by simpa only [comap_apply, hr] using hs⟩

/-- Restricting a valuation along a surjective ring homomorphism preserves its value group. -/
theorem valueGroup_comap_eq_of_surjective [Ring R] [Ring S] (w : Valuation S Γ) {f : R →+* S}
    (hf : Function.Surjective f) : (w.comap f).valueGroup = w.valueGroup :=
  w.valueGroup_comap_eq_of_forall_exists_map_eq fun s _ ↦ (hf s).imp fun r hr ↦ by rw [hr]

/-- **Extensions with values in the base value monoid.** Let `vL` extend `vK`, and suppose that
the `n`-th power of every value of `vL` is the value of an element of `K`, where `n ≠ 0`. Then `vL`
is equivalent to a valuation `u` with values in the codomain of `vK` that restricts to the `n`-th
power of `vK`. Different extensions of `vK` thereby become comparable. -/
theorem HasExtension.exists_isEquiv_map_algebraMap_eq_pow {K L Γ₀ Γ₁ : Type*}
    [CommRing K] [Ring L] [Algebra K L]
    [LinearOrderedCommMonoidWithZero Γ₀] [LinearOrderedCommMonoidWithZero Γ₁]
    (vK : Valuation K Γ₀) (vL : Valuation L Γ₁) [vK.HasExtension vL] {n : ℕ} (hn : n ≠ 0)
    (h : ∀ x : L, ∃ a : K, vL (algebraMap K L a) = vL x ^ n) :
    ∃ u : Valuation L Γ₀, u.IsEquiv vL ∧ ∀ a : K, u (algebraMap K L a) = vK a ^ n := by
  choose f hf using h
  have hle {x y : L} : vK (f x) ≤ vK (f y) ↔ vL x ≤ vL y := by
    rw [← val_map_le_iff vK vL, hf, hf, pow_le_pow_iff_left₀ zero_le zero_le hn]
  let u : Valuation L Γ₀ :=
    { toFun x := vK (f x)
      map_zero' := by
        rw [← map_zero vK, ← val_map_eq_iff vK vL]
        simp only [hf, map_zero, zero_pow hn]
      map_one' := by
        rw [← map_one vK, ← val_map_eq_iff vK vL]
        simp only [hf, map_one, one_pow]
      map_mul' x y := by
        rw [← map_mul, ← val_map_eq_iff vK vL]
        simp only [hf, map_mul, mul_pow]
      map_add_le_max' x y := by
        simp only [le_max_iff, hle]
        exact le_max_iff.1 (vL.map_add x y) }
  have hu (x : L) : u x = vK (f x) := rfl
  refine ⟨u, fun x y ↦ hle, fun a ↦ ?_⟩
  rw [hu, ← map_pow, ← val_map_eq_iff vK vL]
  simp only [hf, map_pow]

end MonoidWithZero

variable {A : Type*} [Ring A] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {Γ₀' : Type*} [LinearOrderedCommGroupWithZero Γ₀']

/-- Transport along the inverse equivalence is the inverse transport. Mirrors Mathlib's
`Valuation.IsEquiv.orderMonoidIso₀_symm`. -/
theorem IsEquiv.orderMonoidIso_symm_eq {v : Valuation A Γ₀}
    {w : Valuation A Γ₀'} (h : v.IsEquiv w) (h' : w.IsEquiv v) :
    h.orderMonoidIso.symm = h'.orderMonoidIso :=
  (rfl)

/-- Transport along a valuation's equivalence with itself is the identity. Mirrors Mathlib's
`Valuation.IsEquiv.orderMonoidIso₀_eq_refl`. -/
@[simp]
theorem IsEquiv.orderMonoidIso_self {v : Valuation A Γ₀}
    (h : v.IsEquiv v) : h.orderMonoidIso = .refl _ := by
  ext1 γ
  apply WithZero.coe_injective
  simpa only [Valuation.IsEquiv.orderMonoidIso₀_coe, OrderMonoidIso.coe_refl, id_eq] using
    congrArg (fun e : v.ValueGroup₀ ≃*o v.ValueGroup₀ ↦ e γ) h.orderMonoidIso₀_eq_refl

/-- Transport along a composite equivalence is the composite transport. Mirrors Mathlib's
`Valuation.IsEquiv.orderMonoidIso₀_trans`. -/
@[simp]
theorem IsEquiv.orderMonoidIso_trans_eq {Γ₀'' : Type*}
    [LinearOrderedCommGroupWithZero Γ₀''] {v : Valuation A Γ₀} {w : Valuation A Γ₀'}
    {u : Valuation A Γ₀''} (h : v.IsEquiv w) (h' : w.IsEquiv u) :
    h.orderMonoidIso.trans h'.orderMonoidIso = (h.trans h').orderMonoidIso := by
  ext1 γ
  apply WithZero.coe_injective
  simpa only [OrderMonoidIso.trans_apply, Valuation.IsEquiv.orderMonoidIso₀_coe] using
    congrArg (fun e : v.ValueGroup₀ ≃*o u.ValueGroup₀ ↦ e γ) (h.orderMonoidIso₀_trans h')

/-- An element `valueGroup.mk (w.comap f) r s` of `(w.comap f).valueGroup` has the same
underlying unit as `valueGroup.mk w (f r) (f s)` in `w.valueGroup`. -/
theorem val_valueGroup_mk_comap {R L Γ₁ : Type*} [Ring R] [Ring L]
    [LinearOrderedCommGroupWithZero Γ₁] (w : Valuation L Γ₁) (f : R →+* L)
    {r s : R} (hr : (w.comap f : R →*₀ Γ₁) r ≠ 0) (hs : (w.comap f : R →*₀ Γ₁) s ≠ 0) :
    (valueGroup.mk (w.comap f : R →*₀ Γ₁) r s hr hs : Γ₁ˣ) =
      (valueGroup.mk (w : L →*₀ Γ₁) (f r) (f s)
        (by simpa only [coe_toMonoidWithZeroHom, comap_apply] using hr)
        (by simpa only [coe_toMonoidWithZeroHom, comap_apply] using hs) : Γ₁ˣ) :=
  Units.ext <| by simp only [valueGroup.mk_eq_div, coe_toMonoidWithZeroHom, comap_apply]

private theorem map_orderMonoidIso_subgroupOf_valueGroup_comap_le {R L Γ₁ Γ₂ : Type*}
    [Ring R] [Ring L] [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {w₁ : Valuation L Γ₁} {w₂ : Valuation L Γ₂} (h : w₁.IsEquiv w₂) (f : R →+* L) :
    Subgroup.map (h.orderMonoidIso.toMulEquiv : w₁.valueGroup →* w₂.valueGroup)
        (((w₁.comap f).valueGroup).subgroupOf w₁.valueGroup) ≤
      ((w₂.comap f).valueGroup).subgroupOf w₂.valueGroup := by
  rintro _ ⟨γ, hγ, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_subgroupOf] at hγ
  obtain ⟨r, s, hr, hs, hmk⟩ := (mem_valueGroup_iff_exists_mk_of_comm (w₁.comap f : R →*₀ Γ₁)).mp hγ
  have hrL : w₁ (f r) ≠ 0 := by simpa only [coe_toMonoidWithZeroHom, comap_apply] using hr
  have hsL : w₁ (f s) ≠ 0 := by simpa only [coe_toMonoidWithZeroHom, comap_apply] using hs
  have hγ' : γ = valueGroup.mk (w₁ : L →*₀ Γ₁) (f r) (f s) hrL hsL :=
    Subtype.ext (hmk.trans (val_valueGroup_mk_comap w₁ f hr hs))
  have hmap : (h.orderMonoidIso.toMulEquiv : w₁.valueGroup →* w₂.valueGroup) γ =
      valueGroup.mk (w₂ : L →*₀ Γ₂) (f r) (f s) (h.eq_zero.ne.mp hrL) (h.eq_zero.ne.mp hsL) :=
    hγ' ▸ h.orderMonoidIso_spec hrL hsL
  rw [Subgroup.mem_subgroupOf, hmap]
  have hr₂ : (w₂.comap f : R →*₀ Γ₂) r ≠ 0 := by
    simpa only [coe_toMonoidWithZeroHom, comap_apply] using h.eq_zero.ne.mp hrL
  have hs₂ : (w₂.comap f : R →*₀ Γ₂) s ≠ 0 := by
    simpa only [coe_toMonoidWithZeroHom, comap_apply] using h.eq_zero.ne.mp hsL
  exact (mem_valueGroup_iff_exists_mk_of_comm (w₂.comap f : R →*₀ Γ₂)).mpr
    ⟨r, s, hr₂, hs₂, (val_valueGroup_mk_comap w₂ f hr₂ hs₂).symm⟩

/-- The value-group isomorphism induced by an equivalence of valuations carries the restricted
value subgroup of a ring homomorphism to the corresponding restricted value subgroup. -/
theorem IsEquiv.map_orderMonoidIso_subgroupOf_valueGroup_comap {R L Γ₁ Γ₂ : Type*}
    [Ring R] [Ring L] [LinearOrderedCommGroupWithZero Γ₁] [LinearOrderedCommGroupWithZero Γ₂]
    {w₁ : Valuation L Γ₁} {w₂ : Valuation L Γ₂} (h : w₁.IsEquiv w₂) (f : R →+* L) :
    Subgroup.map (h.orderMonoidIso.toMulEquiv : w₁.valueGroup →* w₂.valueGroup)
        (((w₁.comap f).valueGroup).subgroupOf w₁.valueGroup) =
      ((w₂.comap f).valueGroup).subgroupOf w₂.valueGroup := by
  refine le_antisymm (map_orderMonoidIso_subgroupOf_valueGroup_comap_le h f) fun γ hγ ↦ ?_
  exact ⟨_, map_orderMonoidIso_subgroupOf_valueGroup_comap_le h.symm f ⟨γ, hγ, rfl⟩,
    h.orderMonoidIso.apply_symm_apply γ⟩

/-- **Equivalent valuations with equal cyclic value groups are equal**, for valuations into a
linearly ordered commutative group with zero `Γ₀`. The value groups must be equal as subgroups of
`Γ₀ˣ`. Equivalence always induces an order-preserving isomorphism between
them, so isomorphic value groups would not suffice: the `p`-adic valuation and its square are
equivalent and not equal. When the two subgroups are equal and cyclic, that isomorphism is an
order-preserving automorphism of a cyclic group. It fixes the generator below one, hence every
element, so the two valuations agree.

Cyclicity cannot be dropped: a valuation and its square are equivalent and, for a surjective
valuation onto `ℝ≥0`, share the value group, without being equal. -/
theorem eq_of_isEquiv_of_valueGroup_eq {v w : Valuation A Γ₀} [IsCyclic v.valueGroup]
    (h : v.IsEquiv w) (hvw : v.valueGroup = w.valueGroup) : v = w := by
  -- An order-preserving isomorphism between two equal cyclic subgroups of `Γ₀ˣ` fixes the
  -- generator below one, which generates, so it fixes every element.
  have rigid : ∀ (H K : Subgroup Γ₀ˣ) [IsCyclic H] (e : H ≃*o K), H = K →
      ∀ γ : H, ((e γ : K) : Γ₀ˣ) = γ := by
    rintro H K _ e rfl γ
    rcases subsingleton_or_nontrivial H with _ | _
    · rw [Subsingleton.elim γ 1, map_one]
    have he : e.toMulEquiv = MulEquiv.refl H :=
      (MulEquiv.eq_iff_eq_on_generator
        (fun x ↦ (Subgroup.genLTOne_zpowers_eq_top (⊤ : Subgroup H)).symm ▸ Subgroup.mem_top x)
        _ _).mpr e.map_genLTOne
    exact congrArg Subtype.val (DFunLike.congr_fun he γ)
  -- Write `v x` through `v.restrict x`, and `w x` through
  -- `w.restrict x = h.orderMonoidIso₀ (v.restrict x)`.
  refine Valuation.ext fun x ↦ ?_
  rw [← v.embedding_restrict, ← w.embedding_restrict, ← h.orderMonoidIso₀_spec]
  generalize v.restrict x = a
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe γ =>
    rw [IsEquiv.orderMonoidIso₀_coe, ValueGroup₀.embedding_coe, ValueGroup₀.embedding_coe,
      rigid _ _ h.orderMonoidIso hvw γ]

end Valuation
