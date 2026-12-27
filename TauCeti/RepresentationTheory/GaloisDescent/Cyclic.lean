/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Span.Defs
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.RepresentationTheory.Cyclic.Operator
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
  have hLT (w : W) : L w = T w := by
    unfold L
    rw [AddMonoidHom.coe_toIntLinearMap, LinearMap.toAddMonoidHom_coe]
  have : Finite (Subgroup.zpowers σ) := hσ.finite_zpowers
  let s : Subgroup.zpowers σ := ⟨σ, Subgroup.mem_zpowers σ⟩
  have hs (g : Subgroup.zpowers σ) : g ∈ Subgroup.zpowers s :=
    (Subgroup.zpowers_mk_self_eq_top σ).ge (Subgroup.mem_top g)
  have hL : L ^ orderOf s = 1 := LinearMap.ext fun w ↦ by
    have hso : orderOf s = orderOf σ := Subgroup.orderOf_mk σ (Subgroup.mem_zpowers σ)
    rw [hso, pow_apply_eq_iterate, funext hLT, hT w, one_apply_eq_self]
  have hLs (a : E) (w : W) : L (a • w) = (s • a) • L w := by
    have hsa : s • a = σ a :=
      (Subgroup.mk_smul σ (Subgroup.mem_zpowers σ) a).trans (RingAut.smul_def σ a)
    rw [hLT, hLT, map_smulₛₗ, RingEquiv.coe_toRingHom, hsa]
  let ρ := Representation.ofForallMemZpowers hs hL
  have hρ (g : Subgroup.zpowers σ) (a : E) (w : W) : ρ g (a • w) = (g • a) • ρ g w :=
    Representation.ofForallMemZpowers_apply_smul hs hL hLs g a w
  have h := span_invariants_eq_top (L := E) (ρ := ρ) hρ
  refine eq_top_iff.mpr (h ▸ Submodule.span_mono fun w hw ↦ ?_)
  rw [Set.mem_ofPred_eq, ← hLT, ← Representation.ofForallMemZpowers_apply_gen hs hL]
  exact (Representation.mem_invariants _ _).1 hw s

end TauCeti.GaloisDescent
