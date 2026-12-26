/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle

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
  rw [MulAction.orbitRel_apply]
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨m, rfl⟩ := hk t
    have hm : e.symm (k m • y) = e.symm y - d₀₁ToCocycles₁ M m :=
      DFunLike.coe_injective (by rw [h, cocycles₁.coe_sub, coe_d₀₁ToCocycles₁])
    exact (congrArg (H1π M) hm).trans (H1π_sub_d₀₁ToCocycles₁ _ _)
  · rw [H1π_eq_iff]
    rintro ⟨m, hm⟩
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
  (Quotient.congr e.symm (orbitRel_iff_H1π_eq e k hk h)).trans
    (Setoid.quotientKerEquivOfSurjective (H1π M).hom (H1π_surjective M))

/-- The orbit of `x` goes to the class of its cocycle. -/
@[simp]
theorem orbitEquivH1_mk (x : X) :
    orbitEquivH1 e k hk h (Quotient.mk'' x) = H1π M (e.symm x) :=
  (rfl)

/-- The class of a cocycle `c` comes from the orbit of the point with cocycle `c`. -/
@[simp]
theorem orbitEquivH1_symm_H1π (c : cocycles₁ M) :
    (orbitEquivH1 e k hk h).symm (H1π M c) = Quotient.mk'' (e c) :=
  (orbitEquivH1 e k hk h).symm_apply_eq.2 (by rw [orbitEquivH1_mk, Equiv.symm_apply_apply])

end groupCohomology
