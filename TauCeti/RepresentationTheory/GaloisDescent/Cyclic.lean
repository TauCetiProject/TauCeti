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
import TauCeti.RepresentationTheory.GaloisDescent.Span

/-!
# Descent along a single semilinear operator

If a semilinear operator returns to the identity after the order of its scalar automorphism,
its fixed vectors span. The operator itself need not be given as an equivalence, and the order
can vanish in the field. This is cyclic descent for the power centralizer in
Lawrence–Venkatesh, *Diophantine problems and p-adic period mappings*, Lemma 2.1.
-/

public section

namespace TauCeti.GaloisDescent

/-- Fixed vectors span if the order-th iterate of a semilinear map is the identity. -/
theorem span_fixed_eq_top_of_iterate_eq_id {F E W : Type*} [CommSemiring F] [Field E]
    [Algebra F E] [AddCommMonoid W] [Module E W] (σ : E ≃ₐ[F] E) (hσ : IsOfFinOrder σ)
    (T : W →ₛₗ[(σ.toRingEquiv : E →+* E)] W) (hT : ∀ w, T^[orderOf σ] w = w) :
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
    ext w
    rw [pow_apply_eq_iterate]
    exact hT w
  let G := Subgroup.zpowers σ
  let s : G := ⟨σ, Subgroup.mem_zpowers σ⟩
  have : Finite G := (hσ.powers_eq_zpowers ▸ hσ.finite_powers).to_subtype
  have hpow (g : G) : ∃ n : ℕ, s ^ n = g := by
    obtain ⟨n, hn⟩ := hσ.mem_powers_iff_mem_zpowers.mpr g.property
    exact ⟨n, Subtype.ext hn⟩
  have hgen (g : G) : g ∈ Subgroup.zpowers s := by
    obtain ⟨n, rfl⟩ := hpow g
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers s) _
  have hdiv : orderOf P ∣ orderOf s := by
    rw [← Subgroup.orderOf_coe s]
    exact orderOf_dvd_iff_pow_eq_one.mpr hP
  let H := monoidHomOfForallMemZpowers hgen hdiv
  let ρ : Representation ℤ G W := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp H
  have hs (w : W) : ρ s w = T w := by
    change H s w = P w
    rw [monoidHomOfForallMemZpowers_apply_gen]
  have hρ (g : G) (a : E) (w : W) : ρ g (a • w) = (g • a) • ρ g w := by
    obtain ⟨n, rfl⟩ := hpow g
    induction n generalizing a w with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ih, hs, hs, T.map_smulₛₗ,
        mul_smul]
      rfl
  have h := span_invariants_eq_top (L := E) hρ
  refine eq_top_iff.mpr (h ▸ Submodule.span_mono ?_)
  exact fun w hw ↦ (hs w).symm.trans (hw s)

end TauCeti.GaloisDescent
