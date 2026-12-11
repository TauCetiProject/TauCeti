/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.PathSpace.Moore.Comparison.Trans
public import TauCeti.Topology.Homotopy.HomotopyGroup.LoopSpace

import TauCeti.AlgebraicTopology.FundamentalGroup.Basic

/-!
# Moore loop components and the fundamental group

The path components of the Moore loop space identify with the fundamental group. The map on
loops is multiplicative when a loop is sent to the inverse of its fixed-interval homotopy class:
Mathlib multiplies endomorphisms by reversed categorical composition
(`FundamentalGroup.mul_def`), while Moore loops concatenate in traversal order.

The component identification uses the Moore/fixed-interval homotopy equivalence and
`HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup`. This convention gives the
multiplicative comparison needed for the degree-zero Pontryagin algebra.
In particular, Moore loops are path connected exactly when the fundamental group is trivial.
The multiplicative class is natural under based maps
(`TauCeti.MooreLoopSpace.fundamentalGroupHom_map`), and so are the values of a family of characters
of the fundamental groups (`TauCeti.MooreLoopSpace.apply_fundamentalGroupHom_congr_map`).

See W. S. Massey, *Singular Homology Theory*, Chapter VII, and
Barraud--Damian--Humilière--Oancea, *Floer homology with DG coefficients*, §2.2,
https://arxiv.org/html/2404.07953v3#S2.SS2.
-/

public section

noncomputable section

namespace TauCeti.MooreLoopSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- The multiplicative class of a Moore loop. The inverse compensates for Mathlib's convention
that the product of fundamental-group elements traverses the right factor first. -/
def fundamentalGroupHom (x : X) : MooreLoopSpace X x →* FundamentalGroup X x where
  toFun γ := Inv.inv (α := FundamentalGroup X x)
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.toPath))
  map_one' := by
    rw [toPath_one]
    exact inv_one
  map_mul' γ δ := by
    let a : FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.toPath)
    let b : FundamentalGroup X x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ.toPath)
    have h : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ * δ).toPath) = b * a := by
      rw [FundamentalGroup.mul_def]
      refine CategoryTheory.End.ext ?_
      dsimp only [a, b, FundamentalGroup.fromPath, FundamentalGroup.fromArrow]
      rw [← Path.Homotopic.Quotient.mk_trans]
      apply Quotient.sound
      apply Path.joined_iff_homotopic.mp
      exact ⟨((mulToPathHomotopy x).evalAt (γ, δ)).symm.cast
        (mulToPath_apply (γ, δ)).symm (transToPath_apply (γ, δ)).symm⟩
    exact (congrArg (Inv.inv (α := FundamentalGroup X x)) h).trans (mul_inv_rev b a)

/-- The generator equation for the multiplicative Moore-loop class. -/
@[simp]
theorem fundamentalGroupHom_apply (γ : MooreLoopSpace X x) :
    fundamentalGroupHom x γ =
      Inv.inv (α := FundamentalGroup X x)
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.toPath)) :=
  (rfl)

/-- A Moore loop whose fixed-interval reparametrization stays at the base point has class `1`. -/
theorem fundamentalGroupHom_eq_one_of_toPath_eq {γ : MooreLoopSpace X x}
    (h : ∀ s, γ.toPath s = x) : fundamentalGroupHom x γ = 1 := by
  have h' : γ.toPath = (1 : MooreLoopSpace X x).toPath := by
    rw [toPath_one]
    ext s
    exact h s
  rw [fundamentalGroupHom_apply, h', ← fundamentalGroupHom_apply, map_one]

/-- A loop on the unit interval, read as a Moore loop, has the inverse of its class as
multiplicative class. -/
theorem fundamentalGroupHom_toMooreLoop (γ : Path x x) :
    fundamentalGroupHom x γ.toMooreLoop =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ := by
  rw [fundamentalGroupHom_apply, Path.toPath_toMooreLoop]

/-- The reversed Moore loop has the inverse class. -/
@[simp↓]
theorem fundamentalGroupHom_symm (γ : MooreLoopSpace X x) :
    fundamentalGroupHom x γ.symm = (fundamentalGroupHom x γ)⁻¹ := by
  rw [fundamentalGroupHom_apply, fundamentalGroupHom_apply, toPath_symm,
    Path.Homotopic.Quotient.mk_symm, inv_inj, FundamentalGroup.inv_def]

/-- Moore loops with the same underlying Moore path have the same value under a family of
homomorphisms out of the fundamental groups, even when their base points are only propositionally
equal. -/
theorem apply_fundamentalGroupHom_congr {G : Type*} [MulOneClass G]
    (χ : ∀ x : X, FundamentalGroup X x →* G) {x' : X} {α : MooreLoopSpace X x'}
    {β : MooreLoopSpace X x} (h : α.toMoorePath = β.toMoorePath) :
    χ x' (fundamentalGroupHom x' α) = χ x (fundamentalGroupHom x β) := by
  obtain rfl : x' = x := by rw [← α.source_eq, h, β.source_eq]
  rw [MooreLoopSpace.ext h]

/-- Path components of Moore loops identify with the fundamental group, in the multiplicative
convention of `fundamentalGroupHom`. -/
def zerothHomotopyEquivFundamentalGroup (x : X) :
    ZerothHomotopy (MooreLoopSpace X x) ≃ FundamentalGroup X x :=
  ({ toFun := Quotient.map toPath (fun _ _ h ↦ h.map continuous_toPath)
     invFun := Quotient.map Path.toMooreLoop (fun _ _ h ↦ h.map Path.continuous_toMooreLoop)
     left_inv := fun q ↦ Quotient.inductionOn q fun γ ↦
       by
         exact Quotient.sound ⟨((unitHomotopy (X := X) (x := x)).evalAt γ).cast
           (toLengthOne_apply γ).symm rfl⟩
     right_inv := fun q ↦ Quotient.inductionOn q fun p ↦
       congrArg ZerothHomotopy.mk (Path.toPath_toMooreLoop p) } :
      ZerothHomotopy (MooreLoopSpace X x) ≃ ZerothHomotopy (Path x x)).trans
    (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup.trans (Equiv.inv _))

/-- The component equivalence agrees with the multiplicative class on loops. -/
@[simp]
theorem zerothHomotopyEquivFundamentalGroup_mk (γ : MooreLoopSpace X x) :
    zerothHomotopyEquivFundamentalGroup x (.mk γ) = fundamentalGroupHom x γ := by
  exact congrArg (Inv.inv (α := FundamentalGroup X x))
    (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup_mk γ.toPath)

/-- Every element of the fundamental group is the multiplicative class of a Moore loop. -/
theorem fundamentalGroupHom_surjective (x : X) : Function.Surjective (fundamentalGroupHom x) :=
  fun g ↦ by
    obtain ⟨q, rfl⟩ := (zerothHomotopyEquivFundamentalGroup x).surjective g
    induction q using Quotient.inductionOn with
    | h γ => exact ⟨γ, (zerothHomotopyEquivFundamentalGroup_mk γ).symm⟩

/-- Two homomorphisms out of the fundamental group agree once they agree on the classes of Moore
loops. -/
theorem fundamentalGroup_hom_ext {M : Type*} [Monoid M] {χ ψ : FundamentalGroup X x →* M}
    (h : ∀ γ : MooreLoopSpace X x, χ (fundamentalGroupHom x γ) = ψ (fundamentalGroupHom x γ)) :
    χ = ψ :=
  MonoidHom.ext fun g ↦ by
    obtain ⟨γ, rfl⟩ := fundamentalGroupHom_surjective x g
    exact h γ

/-- Two Moore loops have the same multiplicative class exactly when they are joined by a path in
the Moore loop space. -/
theorem fundamentalGroupHom_eq_iff_joined {γ δ : MooreLoopSpace X x} :
    fundamentalGroupHom x γ = fundamentalGroupHom x δ ↔ Joined γ δ := by
  rw [← zerothHomotopyEquivFundamentalGroup_mk, ← zerothHomotopyEquivFundamentalGroup_mk,
    (zerothHomotopyEquivFundamentalGroup x).apply_eq_iff_eq]
  exact Quotient.eq

/-- Moore loops are path connected exactly when the fundamental group at their
basepoint is trivial. -/
theorem pathConnectedSpace_iff (x : X) :
    PathConnectedSpace (MooreLoopSpace X x) ↔ Subsingleton (FundamentalGroup X x) := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  have hne : Nonempty (ZerothHomotopy (MooreLoopSpace X x)) := ⟨ZerothHomotopy.mk 1⟩
  simp only [hne, true_and]
  exact (zerothHomotopyEquivFundamentalGroup x).subsingleton_congr

/-- The multiplicative loop class is natural under based continuous maps. -/
@[simp↓]
theorem fundamentalGroupHom_map (f : C(X, Y)) (hf : f x = y) (γ : MooreLoopSpace X x) :
    fundamentalGroupHom y (map f hf γ) =
      FundamentalGroup.mapOfEq f hf (fundamentalGroupHom x γ) := by
  rw [fundamentalGroupHom_apply, fundamentalGroupHom_apply, map_inv,
    FundamentalGroup.mapOfEq_apply]
  congr 1
  refine CategoryTheory.End.ext ?_
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  simp [toPath_apply, Path.cast_coe, toMoorePath_map, MoorePath.map_apply]

/-- **Characters of Moore loops are natural under maps.** For a family `χ` of homomorphisms out of
the fundamental groups of `Y` and a map `f : X → Y`, the value of `χ` on a Moore loop `α` with the
same underlying Moore path as the image of a loop `β` at `x` is the value at `β` of the pulled-back
character `χ (f x) ∘ f_*`. -/
theorem apply_fundamentalGroupHom_congr_map {G : Type*} [MulOneClass G]
    (χ : ∀ y : Y, FundamentalGroup Y y →* G) (f : C(X, Y)) {α : MooreLoopSpace Y y}
    {β : MooreLoopSpace X x}
    (h : α.toMoorePath = (map f rfl β).toMoorePath) :
    χ y (fundamentalGroupHom y α) =
      χ (f x) (FundamentalGroup.map f x (fundamentalGroupHom x β)) := by
  rw [apply_fundamentalGroupHom_congr χ h, fundamentalGroupHom_map, FundamentalGroup.mapOfEq_rfl]

end TauCeti.MooreLoopSpace
