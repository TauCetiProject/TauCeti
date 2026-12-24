/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import TauCeti.Topology.PathComponent
import Mathlib.GroupTheory.Index

/-!
# Finiteness criteria for homotopy groups

In an exact sequence of homotopy groups in positive degree, the middle group is finite
if its two neighbours are finite. At the level of path components, a finite target set
of components suffices if only finitely many source components lie over each one.
-/

public section

open Set
open scoped Topology Topology.Homotopy

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If the target has finitely many path components and only finitely many components
of the source map into each of them, the source has finitely many path components.
It suffices to check target components meeting the image. -/
theorem ContinuousMap.finite_zerothHomotopy_of_finite_image_preimage_pathComponent (f : C(X, Y))
    [Finite (ZerothHomotopy Y)]
    (h : ∀ x, (ZerothHomotopy.mk '' (f ⁻¹' pathComponent (f x))).Finite) :
    Finite (ZerothHomotopy X) := by
  let q : ZerothHomotopy X → ZerothHomotopy Y :=
    ZerothHomotopy.lift (fun x ↦ .mk (f x))
      fun _ _ γ ↦ ZerothHomotopy.sound (γ.map f.continuous)
  refine finite_univ_iff.mp (Finite.of_finite_fibers q (toFinite _) ?_)
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
  refine (h x).subset ?_
  rintro c ⟨-, hc⟩
  obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective c
  have heq := mem_singleton_iff.mp hc
  simp only [q, ZerothHomotopy.lift_mk] at heq
  exact ⟨y, mem_pathComponent_iff.mpr (ZerothHomotopy.mk_eq_mk_iff.mp heq.symm), rfl⟩

/-- In positive degrees, the source homotopy group is finite if the target group is finite
and the kernel of the induced map is contained in the image of a finite type.
The map into the source group need not be a homomorphism. -/
theorem HomotopyGroup.finite_of_exact {N A : Type*} {x : X} {y : Y} [Nonempty N] [Finite A]
    [Finite (HomotopyGroup N Y y)] (g : A → HomotopyGroup N X x) (f : C(X, Y)) (hf : f x = y)
    (hex : ∀ a, HomotopyGroup.map f hf a = (⟦GenLoop.const⟧ : HomotopyGroup N Y y) →
      a ∈ range g) : Finite (HomotopyGroup N X x) := by
  classical
  let φ := HomotopyGroup.mapHom (N := N) f hf
  refine φ.finite_iff_finite_ker_range.mpr ⟨finite_coe_iff.mpr ((finite_range g).subset ?_),
    inferInstance⟩
  intro a ha
  apply hex
  simpa only [φ, HomotopyGroup.mapHom_apply, HomotopyGroup.one_def] using
    (MonoidHom.mem_ker.mp ha : φ a = 1)
