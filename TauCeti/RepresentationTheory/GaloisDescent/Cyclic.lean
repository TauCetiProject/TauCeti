/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Descent along a single semilinear operator

Let the scalar automorphism of a field have finite order `e`. If the `e`th iterate of a
semilinear operator is the identity, its fixed vectors span over the field. The operator need
only be given as a map, and the characteristic of the field can divide the order.
This is cyclic descent for the power centralizer in
Lawrence–Venkatesh, *Diophantine problems and p-adic period mappings*, Lemma 2.1.
-/

public section

namespace TauCeti.GaloisDescent

/-- For a field automorphism of finite order `e`, the fixed vectors of a semilinear map
span over the field if its `e`th iterate is the identity. -/
theorem span_fixed_eq_top_of_iterate_eq_id {E W : Type*} [Field E] [AddCommMonoid W] [Module E W]
    (σ : E ≃+* E) (hσ : IsOfFinOrder σ)
    (T : W →ₛₗ[σ.toRingHom] W) (hT : ∀ w, T^[orderOf σ] w = w) :
    Submodule.span E {w : W | T w = w} = ⊤ := by
  let := Module.addCommMonoidToAddCommGroup E (M := W)
  let L : Module.End ℤ W := T.toAddMonoidHom.toIntLinearMap
  have hL : L ^ orderOf σ = 1 := by
    ext w
    rw [pow_apply_eq_iterate]
    exact hT w
  have hn := (orderOf_pos_iff.mpr hσ).ne'
  have hb : Function.Bijective L :=
    ⟨Module.End.injective_of_iterate_injective hn (by rw [hL]; exact Function.injective_id),
     Module.End.surjective_of_iterate_surjective hn (by rw [hL]; exact Function.surjective_id)⟩
  let P := LinearEquiv.ofBijective L hb
  have hP : P ^ orderOf σ = 1 := by
    apply LinearEquiv.toLinearMap_injective
    exact (map_pow LinearEquiv.automorphismGroup.toLinearMapMonoidHom P (orderOf σ)).trans hL
  let G := Subgroup.zpowers σ
  let s : G := ⟨σ, Subgroup.mem_zpowers σ⟩
  have : Finite G := hσ.finite_zpowers
  have hpow (g : G) : ∃ n : ℕ, s ^ n = g := by
    obtain ⟨n, hn⟩ := hσ.mem_powers_iff_mem_zpowers.mpr g.property
    exact ⟨n, Subtype.ext hn⟩
  have hgen (g : G) : g ∈ Subgroup.zpowers s :=
    (Subgroup.zpowers_mk_self_eq_top σ).ge (Subgroup.mem_top g)
  have hdiv : orderOf P ∣ orderOf s := by
    rw [← Subgroup.orderOf_coe s]
    exact orderOf_dvd_iff_pow_eq_one.mpr hP
  let H := monoidHomOfForallMemZpowers hgen hdiv
  let ρ : Representation ℤ G W := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H
  have hs (w : W) : ρ s w = T w := by
    exact congrArg (fun e : W ≃ₗ[ℤ] W ↦ e w) (monoidHomOfForallMemZpowers_apply_gen hgen hdiv)
  have hρ (g : G) (a : E) (w : W) : ρ g (a • w) = (g • a) • ρ g w := by
    obtain ⟨n, rfl⟩ := hpow g
    rw [map_pow, pow_apply_eq_iterate, pow_apply_eq_iterate, funext hs, ← smul_iterate_apply]
    exact TauCeti.iterate_map_smulₛₗ T n a w
  have h := span_invariants_eq_top (L := E) (ρ := ρ) hρ
  refine eq_top_iff.mpr (h ▸ Submodule.span_mono ?_)
  exact fun w hw ↦ (hs w).symm.trans (hw s)

end TauCeti.GaloisDescent
