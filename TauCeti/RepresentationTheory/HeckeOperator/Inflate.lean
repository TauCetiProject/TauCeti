/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import TauCeti.RepresentationTheory.HeckeOperator
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Hecke operators of functions inflated from a quotient of a subgroup

Let `ρ` be a representation of a group `G` on an `A`-module `W`, let `H ≤ G` be a subgroup, and
let `red : H →* Q` be a group homomorphism with kernel `N = red.ker.map H.subtype ≤ G`.

When `red` is surjective, `ρ|_H` descends via `Representation.weightSpaceLift` to a representation
`ρ.weightSpaceQuotient red hred` of `Q` on `W^N = Representation.weightSpace (ρ.comp N.subtype) 1`.
Extending `f : Q → A` along `red` by zero outside `H` gives `Function.extend H.subtype (f ∘ red) 0`.
Its Hecke operator at level `N` acts on `W^N` as a sum over lifts of the support of `f`
(`Representation.heckeOperator_extend_apply_eq_sum`), agrees on `a : MonoidAlgebra A Q` with
`(ρ.weightSpaceQuotient red hred).asAlgebraHom a` (`Representation.heckeOperator_extend_apply`),
and preserves `W^N` without assuming `red` is surjective
(`Representation.heckeOperator_extend_apply_mem_weightSpace`).

## References

* G. Shimura, *Introduction to the arithmetic theory of automorphic functions*, Princeton
  University Press, 1971, ch. 3.

## Provenance

Adapted and generalized from `New.inflateConj` and `New.exists_representation_heckeFun_inflateConj`
in `src/Lib/GaloisRep/BaseChange/ShintaniLift.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from `GL n` of a local field over `ℂ` with
finite residue quotient to arbitrary groups `H ≤ G`, `red : H →* Q`, commutative semiring scalars
`A`, and finitely supported elements `a : MonoidAlgebra A Q`.
-/

public section

namespace Representation

variable {A G Q W : Type*} [CommSemiring A] [Group G] [Group Q] [AddCommMonoid W] [Module A W]

/-- The quotient representation of `Q` on the invariants of `red.ker.map H.subtype`, induced by a
surjective homomorphism `red : H →* Q` from a subgroup `H ≤ G`. -/
noncomputable def weightSpaceQuotient (ρ : Representation A G W) {H : Subgroup G}
    (red : H →* Q) (hred : Function.Surjective red) :
    Representation A Q (weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :=
  let e :
      weightSpace ((ρ.comp H.subtype).comp ((⊥ : Subgroup Q).comap red).subtype)
        ((1 : (⊥ : Subgroup Q) →* A).comp (red.subgroupComap ⊥)) ≃ₗ[A]
      weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1 :=
    LinearEquiv.ofEq _ _ <| by
      ext w
      simp only [mem_weightSpace, MonoidHom.comp_apply, MonoidHom.one_apply, one_smul,
        Subgroup.coe_subtype, Subtype.forall, Subgroup.mem_comap, Subgroup.mem_bot,
        Subgroup.mem_map, MonoidHom.mem_ker, forall_exists_index, and_imp]
      exact ⟨fun h _ a ha hr ha' ↦ ha' ▸ h a ha hr, fun h a ha hr ↦ h a a ha hr rfl⟩
  let ρ' := Representation.weightSpaceLift (ρ.comp H.subtype) red (1 : (⊥ : Subgroup Q) →* A)
    (MonoidHom.id Q) hred fun _ h ↦ ⟨1, by simp [Subgroup.mem_bot.mp h.property], rfl⟩
  { toFun q := (e : _ →ₗ[A] _).comp ((ρ' q).comp (e.symm : _ →ₗ[A] _))
    map_one' := LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, map_one, one_apply_eq_self, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply]
    map_mul' q₁ q₂ := LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply] }

/-- Evaluating `ρ.weightSpaceQuotient red hred` at `q : Q` agrees with applying `ρ` to any lift
`h : H` of `q`. -/
theorem weightSpaceQuotient_apply (ρ : Representation A G W) {H : Subgroup G}
    (red : H →* Q) (hred : Function.Surjective red) (q : Q)
    (v : weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) {h : H} (hh : red h = q) :
    (ρ.weightSpaceQuotient red hred q v : W) = ρ h v := by
  simp only [weightSpaceQuotient, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply]
  exact (Representation.weightSpaceLift_apply (ρ.comp H.subtype) red (1 : (⊥ : Subgroup Q) →* A)
      (MonoidHom.id Q) hred (fun _ k ↦ ⟨1, by simp [Subgroup.mem_bot.mp k.property], rfl⟩) q _ hh)
    |>.trans (congrArg (ρ h) (LinearEquiv.coe_ofEq_apply _ v))

/-- On invariants of `N = red.ker.map H.subtype`, the Hecke operator of the inflated function
`Function.extend H.subtype (f ∘ red) 0` is the finite sum `∑ q ∈ s, f q • ρ (r q) v` over lifts
of any finite set `s` covering the support of `f` in the image of `red`. -/
theorem heckeOperator_extend_apply_eq_sum (ρ : Representation A G W) {H : Subgroup G}
    (red : H →* Q) (f : Q → A) {v : W}
    (hv : v ∈ weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1)
    {s : Finset Q} {r : Q → H} (hr : ∀ q ∈ s, red (r q) = q)
    (hs : ∀ h : H, f (red h) ≠ 0 → red h ∈ s) :
    ρ.heckeOperator (red.ker.map H.subtype) (Function.extend H.subtype (f ∘ red) 0) v =
      ∑ q ∈ s, f q • ρ (r q) v := by
  set N : Subgroup G := red.ker.map H.subtype
  have hright : ∀ g, ∀ k ∈ N,
      Function.extend H.subtype (f ∘ red) 0 (g * k) =
        Function.extend H.subtype (f ∘ red) 0 g := by
    rintro g _ ⟨k, hk, rfl⟩
    by_cases hg : g ∈ H
    · have h1 := H.subtype_injective.extend_apply (f ∘ red) 0 (⟨g, hg⟩ * k)
      have h2 : Function.extend H.subtype (f ∘ red) 0 g = (f ∘ red) ⟨g, hg⟩ :=
        H.subtype_injective.extend_apply (f ∘ red) 0 ⟨g, hg⟩
      have hgk : g * H.subtype k = H.subtype (⟨g, hg⟩ * k) := rfl
      rw [hgk, h1, h2]
      simp [MonoidHom.mem_ker.mp hk]
    · have hgk : g * H.subtype k ∉ Set.range H.subtype := by
        simpa [Subgroup.coe_subtype, H.mul_mem_cancel_right k.property] using hg
      have hg' : g ∉ Set.range H.subtype := by simpa [Subgroup.coe_subtype] using hg
      rw [Function.extend_apply' _ _ _ hgk, Function.extend_apply' _ _ _ hg']
      rfl
  have hinj : Set.InjOn (fun q ↦ ((r q : G) : G ⧸ N)) s := by
    intro q₁ hq₁ q₂ hq₂ hEq
    obtain ⟨k, hk, hmul⟩ := QuotientGroup.eq.mp hEq
    have hker : red ((r q₁)⁻¹ * r q₂) = 1 :=
      (Subtype.ext hmul.symm : (r q₁)⁻¹ * r q₂ = k) ▸ MonoidHom.mem_ker.mp hk
    simpa [hr q₁ hq₁, hr q₂ hq₂, inv_mul_eq_one] using hker
  have hcov : ∀ g : G, Function.extend H.subtype (f ∘ red) 0 g ≠ 0 →
      ∃ q ∈ s, ((r q : G) : G ⧸ N) = g := by
    intro g hg
    have hgH : g ∈ H := by
      by_contra hnot
      exact hg (Function.extend_apply' _ _ _ (by simpa [Subgroup.coe_subtype] using hnot))
    have hf : f (red ⟨g, hgH⟩) ≠ 0 := by
      have hg' : g = H.subtype ⟨g, hgH⟩ := rfl
      rwa [hg', H.subtype_injective.extend_apply] at hg
    refine ⟨red ⟨g, hgH⟩, hs ⟨g, hgH⟩ hf, QuotientGroup.eq.mpr ⟨(r (red ⟨g, hgH⟩))⁻¹ * ⟨g, hgH⟩,
      ?_, rfl⟩⟩
    simp [MonoidHom.mem_ker, hr _ (hs ⟨g, hgH⟩ hf)]
  rw [ρ.heckeOperator_apply_eq_sum hright hv (r := fun q ↦ (r q : G)) hinj hcov]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hrq : (r q : G) = H.subtype (r q) := rfl
  rw [hrq, H.subtype_injective.extend_apply, Function.comp_apply, hr q hq]

/-- On invariants of `N = red.ker.map H.subtype`, the Hecke operator of the inflation of
`a : MonoidAlgebra A Q` agrees with the monoid-algebra action of `a` through
`ρ.weightSpaceQuotient red hred`. -/
theorem heckeOperator_extend_apply (ρ : Representation A G W) {H : Subgroup G}
    (red : H →* Q) (hred : Function.Surjective red) (a : MonoidAlgebra A Q)
    (v : weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :
    ρ.heckeOperator (red.ker.map H.subtype) (Function.extend H.subtype (a.coeff ∘ red) 0) v =
      ((ρ.weightSpaceQuotient red hred).asAlgebraHom a v : W) := by
  rw [ρ.heckeOperator_extend_apply_eq_sum red a.coeff v.property (s := a.coeff.support)
    (r := Function.surjInv hred) (fun q _ ↦ Function.surjInv_eq hred q)
    (fun h hh ↦ Finsupp.mem_support_iff.mpr hh),
    asAlgebraHom_apply, Finsupp.sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Submodule.coe_smul_of_tower,
    ρ.weightSpaceQuotient_apply red hred q v (Function.surjInv_eq hred q)]

/-- The Hecke operator of the inflation of `a : MonoidAlgebra A Q` preserves the invariants of
`red.ker.map H.subtype`, without assuming `red` is surjective. -/
theorem heckeOperator_extend_apply_mem_weightSpace (ρ : Representation A G W) {H : Subgroup G}
    (red : H →* Q) (a : MonoidAlgebra A Q) {v : W}
    (hv : v ∈ weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :
    ρ.heckeOperator (red.ker.map H.subtype) (Function.extend H.subtype (a.coeff ∘ red) 0) v ∈
      weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1 := by
  classical
  set N : Subgroup G := red.ker.map H.subtype
  set s : Finset Q := a.coeff.support.filter fun q ↦ ∃ h : H, red h = q
  let r : Q → H := fun q ↦ if hq : ∃ h : H, red h = q then hq.choose else 1
  have hr : ∀ q ∈ s, red (r q) = q := fun q hq ↦ by
    have hex : ∃ h : H, red h = q := (Finset.mem_filter.mp hq).right
    simp only [r, dite_eq_left hex]
    exact hex.choose_spec
  rw [ρ.heckeOperator_extend_apply_eq_sum red a.coeff hv hr
    (fun h hh ↦ Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hh, ⟨h, rfl⟩⟩)]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
  rw [mem_weightSpace_comp_subgroup_subtype_one_iff]
  rintro _ ⟨k, hk, rfl⟩
  have hfix : ρ ((r q : G)⁻¹ * k * r q) v = v :=
    (mem_weightSpace_comp_subgroup_subtype_one_iff.mp hv) _
      ⟨(r q)⁻¹ * k * r q, by simp [MonoidHom.mem_ker, MonoidHom.mem_ker.mp hk], rfl⟩
  have hmul : H.subtype k * r q = r q * ((r q : G)⁻¹ * k * r q) := by simp [mul_assoc]
  rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp, hfix]

end Representation
