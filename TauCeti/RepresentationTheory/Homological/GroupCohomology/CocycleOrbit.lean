/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Orbits of cocycles modulo coboundaries

If the action on a space of cocycles subtracts all coboundaries, its orbits are the classes in H¹.
-/

public section

namespace groupCohomology

universe u

variable {R Γ : Type u} [CommRing R] [Group Γ] {M : Rep.{u} R Γ}
  {K X : Type*} [Group K] [MulAction K X] (e : cocycles₁ M ≃ X)
  (k : M → K) (hk : Function.Surjective k)
  (h : ∀ x m, ⇑(e.symm (k m • x)) = e.symm x - (d₀₁.{u, u} M).hom m)

include hk h in
/-- Two points lie in the same orbit exactly when their cohomology classes agree. -/
theorem orbitRel_iff_H1π_eq (x y : X) :
    MulAction.orbitRel K X x y ↔ H1π M (e.symm x) = H1π M (e.symm y) := by
  rw [MulAction.orbitRel_apply, H1π_eq_iff]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨m, rfl⟩ := hk t
    refine ⟨-m, ?_⟩
    dsimp only
    rw [h, map_neg, sub_sub_cancel_left]
  · rintro ⟨m, hm⟩
    refine ⟨k (-m), e.symm.injective ?_⟩
    apply DFunLike.coe_injective
    dsimp only
    rw [h, map_neg, hm]
    abel

/-- A cocycle parametrization with all coboundaries as translations identifies the orbits
with first cohomology. -/
noncomputable def orbitEquivH1 (hk : Function.Surjective k)
    (h : ∀ x m, ⇑(e.symm (k m • x)) = e.symm x - (d₀₁.{u, u} M).hom m) :
    MulAction.orbitRel.Quotient K X ≃ H1 M :=
  Equiv.ofBijective
    (Quotient.lift (fun x ↦ H1π M (e.symm x)) fun x y hxy ↦
      (orbitRel_iff_H1π_eq e k hk h x y).mp hxy)
    ⟨by
      rintro ⟨x⟩ ⟨y⟩ hxy
      exact Quotient.sound ((orbitRel_iff_H1π_eq e k hk h x y).mpr hxy), fun y ↦ by
      induction y using H1_induction_on with | h c =>
      exact ⟨Quotient.mk _ (e c), congrArg (H1π M) (e.symm_apply_apply c)⟩⟩

@[simp]
theorem orbitEquivH1_mk (x : X) :
    orbitEquivH1 e k hk h (Quotient.mk'' x) = H1π M (e.symm x) :=
  (rfl)

@[simp]
theorem orbitEquivH1_symm_H1π (c : cocycles₁ M) :
    (orbitEquivH1 e k hk h).symm (H1π M c) = Quotient.mk'' (e c) :=
  (orbitEquivH1 e k hk h).symm_apply_eq.2 (by rw [orbitEquivH1_mk, Equiv.symm_apply_apply])

end groupCohomology
