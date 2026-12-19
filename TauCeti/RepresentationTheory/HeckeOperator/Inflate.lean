/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Hecke operators of functions inflated from a quotient of a subgroup

Let `ρ` be a representation of a group `G` on an `A`-module `W`, let `H ≤ G` be a subgroup, and
let `red : H →* Q` be a group homomorphism with kernel `N = red.ker.map H.subtype ≤ G`.

When `red` is surjective, `ρ|_H` descends to the quotient representation
`ρ.quotientToKerInvariants red hred` of `Q` on
`W^N = Representation.weightSpace (ρ.comp N.subtype) 1`.
Extending `f : Q → A` along `red` by zero outside `H` gives `Function.extend H.subtype (f ∘ red) 0`,
which is right-invariant under `N` (`MonoidHom.extend_subtype_comp_mul_of_mem_map_ker`).
Its Hecke operator at level `N` acts on `W^N` as a sum over lifts of the support of `f`
(`Representation.heckeOperator_extend_apply_eq_sum`), agrees on `a : MonoidAlgebra A Q` with
`(ρ.quotientToKerInvariants red hred).asAlgebraHom a`
(`Representation.heckeOperator_extend_apply`),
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
  have hinj : Set.InjOn (fun q ↦ ((r q : G) : G ⧸ N)) s := by
    intro q₁ hq₁ q₂ hq₂ hEq
    obtain ⟨k, hk, hmul⟩ := QuotientGroup.eq.mp hEq
    have hEqH : (r q₁)⁻¹ * r q₂ = k := by
      ext
      simpa using hmul.symm
    have hker : red ((r q₁)⁻¹ * r q₂) = 1 := by
      rw [hEqH]
      exact MonoidHom.mem_ker.mp hk
    simpa [hr q₁ hq₁, hr q₂ hq₂, inv_mul_eq_one] using hker
  have hcov : ∀ g : G, Function.extend H.subtype (f ∘ red) 0 g ≠ 0 →
      ∃ q ∈ s, ((r q : G) : G ⧸ N) = g := by
    intro g hg
    have hgH : g ∈ H := by
      by_contra hnot
      exact hg (by simp [hnot])
    lift g to H using hgH
    have hf : f (red g) ≠ 0 := by simpa using hg
    refine ⟨red g, hs g hf, QuotientGroup.eq.mpr ⟨(r (red g))⁻¹ * g, ?_, rfl⟩⟩
    simp [MonoidHom.mem_ker, hr _ (hs g hf)]
  rw [ρ.heckeOperator_apply_eq_sum (red.extend_subtype_comp_mul_of_mem_map_ker f) hv
    (r := fun q ↦ (r q : G)) hinj hcov]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp [hr q hq]

/-- On invariants of `N = red.ker.map H.subtype`, the Hecke operator of the inflation of
`a : MonoidAlgebra A Q` agrees with the monoid-algebra action of `a` through
`ρ.quotientToKerInvariants red hred`. -/
theorem heckeOperator_extend_apply (ρ : Representation A G W) {H : Subgroup G}
    (red : H →* Q) (hred : Function.Surjective red) (a : MonoidAlgebra A Q)
    (v : weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :
    ρ.heckeOperator (red.ker.map H.subtype) (Function.extend H.subtype (a.coeff ∘ red) 0) v =
      ((ρ.quotientToKerInvariants red hred).asAlgebraHom a v : W) := by
  rw [ρ.heckeOperator_extend_apply_eq_sum red a.coeff v.property (s := a.coeff.support)
    (r := Function.surjInv hred) (fun q _ ↦ Function.surjInv_eq hred q)
    (fun h hh ↦ Finsupp.mem_support_iff.mpr hh),
    asAlgebraHom_apply, Finsupp.sum, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Submodule.coe_smul_of_tower,
    ρ.quotientToKerInvariants_apply red hred q v (Function.surjInv_eq hred q)]

/-- The Hecke operator of the inflation of `a : MonoidAlgebra A Q` preserves the invariants of
`red.ker.map H.subtype`, without assuming `red` is surjective. -/
theorem heckeOperator_extend_apply_mem_weightSpace (ρ : Representation A G W) {H : Subgroup G}
    (red : H →* Q) (a : MonoidAlgebra A Q) {v : W}
    (hv : v ∈ weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1) :
    ρ.heckeOperator (red.ker.map H.subtype) (Function.extend H.subtype (a.coeff ∘ red) 0) v ∈
      weightSpace (ρ.comp (red.ker.map H.subtype).subtype) 1 := by
  classical
  set s : Finset Q := a.coeff.support.filter fun q ↦ ∃ h : H, red h = q
  let r : Q → H := fun q ↦ if hq : ∃ h : H, red h = q then hq.choose else 1
  have hr : ∀ q ∈ s, red (r q) = q := fun q hq ↦ by
    have hex : ∃ h : H, red h = q := (Finset.mem_filter.mp hq).right
    simp only [r, dite_eq_left hex]
    exact hex.choose_spec
  rw [ρ.heckeOperator_extend_apply_eq_sum red a.coeff hv hr
    (fun h hh ↦ Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hh, ⟨h, rfl⟩⟩)]
  refine Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ ?_
  exact ρ.apply_mem_weightSpace_comp_ker_map_subtype_one red (r q) hv

end Representation
