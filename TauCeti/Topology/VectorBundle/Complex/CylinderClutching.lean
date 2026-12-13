/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complex.TorusClutching
import TauCeti.Topology.VectorBundle.FiberCast

/-!
# The relative first Chern number of a complex vector bundle over a cylinder

Let `E` be a complex vector bundle over a space `X`, with finite-dimensional model fibre `F`. A map
of the cylinder `[0, 1] × S¹` to `X` is read as a map `u : I² → X` of the square that agrees on the
top and bottom edges, `u (s, 1) = u (s, 0)`: the coordinate `s` runs along the cylinder and `t`
around it. Its two ends are the loops `t ↦ u (0, t)` and `t ↦ u (1, t)`. Given frames `τ₀` and
`τ₁` of `E` along these two loops (`TauCeti.IsLoopFrame`), that is, trivializations of the
pulled-back bundle over the two boundary circles of the cylinder, this file defines the
**relative first Chern number** `c₁^τ(u^* E)` of the cylinder relative to them,
`TauCeti.cylinderClutchingNumber u τ₀ τ₁`. It vanishes when the two end frames extend to a frame
over the whole cylinder. This is the number `c₁^τ` that enters the index formula
`ind D = n χ + 2 c₁^τ(E) - CZ^τ(A₊) + CZ^τ(A₋)` for Cauchy–Riemann operators on surfaces with
cylindrical ends, here on the cylinder itself.

It is computed by clutching. A **boundary frame of the cylinder** along `u`
(`TauCeti.IsCylinderBoundaryFrame`) is a frame of `E` along `u`, continuous on the boundary `∂I²` of
the square, that takes the same values on the top and bottom edges, so that it is a frame over the
two ends together with the seam `s ↦ u (s, 0)` along which the cylinder is cut open into the square.
The relative clutching number `TauCeti.relativeClutchingNumber u τ` of the square relative to such a
frame only depends on its restrictions to the two ends: the seam is run along once in each
direction by the boundary of the square.

* **Change of end frames.** For two boundary frames `τ` and `τ'` of the cylinder, `2π` times the
  difference of their relative clutching numbers is the winding of `det (τ₁⁻¹ τ'₁)` along the end
  `s = 1` minus the winding of `det (τ₀⁻¹ τ'₀)` along the end `s = 0`
  (`TauCeti.IsCylinderBoundaryFrame.relativeClutchingNumber_mul_two_pi_eq`), measured as the
  angles `Circle.sweptAngle` they sweep. In particular two boundary frames with the same ends have
  the same relative clutching number
  (`TauCeti.IsCylinderBoundaryFrame.relativeClutchingNumber_eq`).
* **Existence.** Every pair of frames along the two ends of a map of the cylinder is the pair of
  ends of a boundary frame of the cylinder (`TauCeti.exists_isCylinderBoundaryFrame`). Starting
  from a frame `φ` over the whole square, the end frames are read in `φ`, and along the seam a path
  of automorphisms of `F` joins them, which exists because the group of automorphisms of `F` is
  path connected; on the top edge this path is carried over by the transition from `φ (s, 0)` to
  `φ (s, 1)`.

So `TauCeti.cylinderClutchingNumber u τ₀ τ₁` is the relative clutching number relative to any
boundary frame of the cylinder with ends `τ₀` and `τ₁`
(`TauCeti.IsCylinderBoundaryFrame.cylinderClutchingNumber_eq`), and it has the laws of a relative
first Chern number:

* **change of trivialization:** replacing the end frames `τ₀`, `τ₁` by `τ'₀`, `τ'₁` adds the
  winding of `det (τ₁⁻¹ τ'₁)` and subtracts that of `det (τ₀⁻¹ τ'₀)`
  (`TauCeti.cylinderClutchingNumber_mul_two_pi_eq`). The end `s = 1` is oriented as the boundary
  of the cylinder and the end `s = 0` against it;
* **normalization:** rotating the frame along the end `s = 1` once around by the scalars
  `e^{2π i t}` adds the complex rank `dim_ℂ F` (`TauCeti.cylinderClutchingNumber_eq_add_finrank`);
* **extension:** it vanishes when the end frames are the ends of a frame over the whole cylinder
  (`TauCeti.cylinderClutchingNumber_eq_zero_of_continuous`), in particular on the trivial cylinder
  `(s, t) ↦ γ t` over a loop `γ` with the same frame at both ends
  (`TauCeti.cylinderClutchingNumber_eq_zero_of_apply_eq`). Rotating the frame at the end `s = 1`
  of the trivial cylinder by `e^{2π i t}` gives the value `dim_ℂ F`
  (`TauCeti.cylinderClutchingNumber_eq_finrank`). Relative to any end frames, `2π` times it is the
  angle swept by the determinant of the transition from the frame over the cylinder along the end
  `s = 1`, minus the angle it sweeps along the end `s = 0`
  (`TauCeti.cylinderClutchingNumber_mul_two_pi_eq_of_continuous`);
* **reparametrization:** it does not change under a reparametrization `(s, t) ↦ (φ s, t)` along
  the cylinder with `φ 0 = 0` and `φ 1 = 1` (`TauCeti.cylinderClutchingNumber_reparam`);
* **excision:** cutting the cylinder along the loop `s = 1/2` with a frame along it writes the
  relative first Chern number as the sum of those of the two halves
  (`TauCeti.cylinderClutchingNumber_eq_add`);
* **clutching:** when `u` also agrees on the left and right edges, so that it is a map of the torus,
  and the two end frames agree, gluing the ends of the cylinder gives the first Chern number of the
  torus (`TauCeti.cylinderClutchingNumber_eq_torusClutchingNumber`).

## Main definitions

* `TauCeti.IsLoopFrame γ ρ`: `ρ` is a continuous frame of `E` along a loop `γ : I → X`, with the
  same values at both ends.
* `TauCeti.IsCylinderBoundaryFrame u τ`: `τ` is a frame of `E` along `u`, continuous on `∂I²` and
  agreeing on the top and bottom edges.
* `TauCeti.cylinderClutchingNumber u τ₀ τ₁`: the relative first Chern number of `E` along the
  cylinder `u` relative to the end frames `τ₀` and `τ₁`.

## Main results

* `TauCeti.IsCylinderBoundaryFrame.relativeClutchingNumber_mul_two_pi_eq`,
  `TauCeti.IsCylinderBoundaryFrame.relativeClutchingNumber_eq`: the relative clutching number of a
  boundary frame of the cylinder only depends on its ends, through their windings.
* `TauCeti.exists_isCylinderBoundaryFrame`: boundary frames of the cylinder with prescribed ends.
* `TauCeti.IsCylinderBoundaryFrame.cylinderClutchingNumber_eq`: the relative first Chern number of
  the cylinder from any boundary frame with the given ends.
* `TauCeti.cylinderClutchingNumber_mul_two_pi_eq`: change of end frames.
* `TauCeti.cylinderClutchingNumber_eq_add_finrank`, `TauCeti.cylinderClutchingNumber_eq_finrank`:
  rotating an end frame by the scalars `e^{2π i t}`.
* `TauCeti.cylinderClutchingNumber_eq_zero_of_continuous`,
  `TauCeti.cylinderClutchingNumber_eq_zero_of_apply_eq`: extension and the trivial cylinder.
* `TauCeti.cylinderClutchingNumber_mul_two_pi_eq_of_continuous`: the relative first Chern number
  from a frame over the whole cylinder.
* `TauCeti.cylinderClutchingNumber_reparam`: invariance under reparametrization along the
  cylinder.
* `TauCeti.cylinderClutchingNumber_eq_add`: excision along the middle loop.
* `TauCeti.cylinderClutchingNumber_eq_torusClutchingNumber`: comparison with the torus.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS (2012),
  Appendix C.1 (the relative first Chern number of a bundle over a surface with boundary relative
  to a trivialization over the boundary, by clutching).
* C. Wendl, *Lectures on Symplectic Field Theory*, arXiv:1612.01009 (the relative first Chern
  number `c₁^τ` of a bundle over a punctured surface relative to trivializations along its ends,
  and its role in the Riemann–Roch formula for Cauchy–Riemann operators with cylindrical ends).
-/

public section

noncomputable section

open Bundle Set
open scoped unitInterval Topology.Homotopy

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {E : X → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-! ### Frames along loops and along the boundary of a cylinder -/

/-- A **frame along a loop** `γ : I → X`: a family of complex-linear isomorphisms
`ρ t : F ≃ E (γ t)` that is continuous in `t`, read in the total space, and takes the same values at
`t = 1` and at `t = 0`. Then `γ 1 = γ 0` (`TauCeti.IsLoopFrame.apply_one_eq_zero`), and `ρ` is a
trivialization of the bundle pulled back to the circle by `γ`. -/
structure IsLoopFrame (γ : I → X) (ρ : ∀ t, F ≃L[ℂ] E (γ t)) : Prop where
  /-- The frame is continuous. -/
  continuous : Continuous fun q : I × F ↦ TotalSpace.mk' F (γ q.1) (ρ q.1 q.2)
  /-- The frame takes the same values at both ends of the loop. -/
  one_eq_zero (v : F) : TotalSpace.mk' F (γ 1) (ρ 1 v) = TotalSpace.mk' F (γ 0) (ρ 0 v)

omit [TopologicalSpace X] in
/-- A loop carrying a frame is a loop. -/
theorem IsLoopFrame.apply_one_eq_zero {γ : I → X} {ρ : ∀ t, F ≃L[ℂ] E (γ t)}
    (hρ : IsLoopFrame γ ρ) : γ 1 = γ 0 :=
  congrArg TotalSpace.proj (hρ.one_eq_zero 0)

omit [TopologicalSpace X] in
/-- A family of isomorphisms along a second map `γ'` with the same values as a frame `ρ` along a
loop `γ`, read in the total space, is a frame along the loop `γ'`. -/
theorem IsLoopFrame.of_totalSpaceMk'_eq {γ γ' : I → X} {ρ : ∀ t, F ≃L[ℂ] E (γ t)}
    {ρ' : ∀ t, F ≃L[ℂ] E (γ' t)} (hρ : IsLoopFrame γ ρ)
    (h : ∀ t v, TotalSpace.mk' F (γ' t) (ρ' t v) = TotalSpace.mk' F (γ t) (ρ t v)) :
    IsLoopFrame γ' ρ' where
  continuous := hρ.continuous.congr fun q ↦ (h q.1 q.2).symm
  one_eq_zero v := ((h 1 v).trans (hρ.one_eq_zero v)).trans (h 0 v).symm

/-- A **boundary frame of a cylinder** along a map `u : I² → X` of the square: a family of
complex-linear isomorphisms `τ y : F ≃ E (u y)`, continuous along the boundary `∂I²` of the square,
that takes the same values on the top and bottom edges, read as points of the total space. When
`u` agrees on the top and bottom edges, so that it is a map of the cylinder `[0, 1] × S¹`, such a
`τ` is a frame of the pulled-back bundle over the two ends of the cylinder and the seam
`s ↦ u (s, 0)` along which it is cut open. -/
structure IsCylinderBoundaryFrame (u : C(Fin 2 → I, X)) (τ : ∀ y, F ≃L[ℂ] E (u y)) : Prop where
  /-- The frame is continuous along the boundary of the square. -/
  continuousOn :
    ContinuousOn (fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (τ q.1 q.2))
      (Cube.boundary (Fin 2) ×ˢ univ)
  /-- The frame agrees on the top and bottom edges. -/
  top_eq_bottom (s : I) (v : F) :
    TotalSpace.mk' F (u ![s, 1]) (τ ![s, 1] v) = TotalSpace.mk' F (u ![s, 0]) (τ ![s, 0] v)

variable {u : C(Fin 2 → I, X)} {τ τ' : ∀ y, F ≃L[ℂ] E (u y)}

/-- A map of the square with a boundary frame of the cylinder agrees on the top and bottom
edges. -/
theorem IsCylinderBoundaryFrame.apply_top_eq_bottom (hτ : IsCylinderBoundaryFrame u τ) (s : I) :
    u ![s, 1] = u ![s, 0] :=
  congrArg TotalSpace.proj (hτ.top_eq_bottom s 0)

/-- A torus frame is a boundary frame of the cylinder. -/
theorem IsTorusFrame.isCylinderBoundaryFrame (hτ : IsTorusFrame u τ) :
    IsCylinderBoundaryFrame u τ :=
  ⟨hτ.continuousOn, hτ.top_eq_bottom⟩

/-- The end `s = 0` of a boundary frame of the cylinder is a frame along the loop
`t ↦ u (0, t)`. -/
theorem IsCylinderBoundaryFrame.isLoopFrame_left (hτ : IsCylinderBoundaryFrame u τ) :
    IsLoopFrame (fun t ↦ u ![0, t]) fun t ↦ τ ![0, t] where
  continuous := hτ.continuousOn.comp_continuous
    (by fun_prop : Continuous fun q : I × F ↦ (![0, q.1], q.2))
      fun _ ↦ ⟨⟨0, Or.inl rfl⟩, mem_univ _⟩
  one_eq_zero v := hτ.top_eq_bottom 0 v

/-- The end `s = 1` of a boundary frame of the cylinder is a frame along the loop
`t ↦ u (1, t)`. -/
theorem IsCylinderBoundaryFrame.isLoopFrame_right (hτ : IsCylinderBoundaryFrame u τ) :
    IsLoopFrame (fun t ↦ u ![1, t]) fun t ↦ τ ![1, t] where
  continuous := hτ.continuousOn.comp_continuous
    (by fun_prop : Continuous fun q : I × F ↦ (![1, q.1], q.2))
      fun _ ↦ ⟨⟨0, Or.inr rfl⟩, mem_univ _⟩
  one_eq_zero v := hτ.top_eq_bottom 1 v

variable [FiniteDimensional ℂ F] [FiberBundle F E] [VectorBundle ℂ F E]
  [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℂ (E x)]

/-! ### The relative clutching number of a boundary frame of the cylinder -/

/-- **Change of end frames.** For two boundary frames `τ` and `τ'` of the cylinder along `u`, `2π`
times the relative clutching number relative to `τ'` is `2π` times that relative to `τ`, plus the
angle swept by the determinant of the transition `τ⁻¹ τ'` along the end `s = 1`, minus the angle it
sweeps along the end `s = 0`. Along each end the transition is a loop, so these angles are `2π`
times the windings of the determinants. -/
theorem IsCylinderBoundaryFrame.relativeClutchingNumber_mul_two_pi_eq
    (hτ : IsCylinderBoundaryFrame u τ) (hτ' : IsCylinderBoundaryFrame u τ') :
    (relativeClutchingNumber u τ' : ℝ) * (2 * Real.pi) =
      relativeClutchingNumber u τ * (2 * Real.pi) +
        Circle.sweptAngle (fun t ↦ ((τ' ![1, t]).trans (τ ![1, t]).symm).normalizedDet) -
        Circle.sweptAngle (fun t ↦ ((τ' ![0, t]).trans (τ ![0, t]).symm).normalizedDet) := by
  -- The transition from `τ` to `τ'` agrees on the top and bottom edges, so its degree is read
  -- from the two ends.
  have hseam := squareBoundaryDegree_mul_two_pi_eq_sweptAngle_sub
    (continuousOn_normalizedDet_trans_symm hτ.continuousOn hτ'.continuousOn) fun s ↦ by
      rw [frame_trans_symm_eq_of_totalSpaceMk'_eq (hτ'.top_eq_bottom s) (hτ.top_eq_bottom s)]
  rw [relativeClutchingNumber_eq_add_squareBoundaryDegree u hτ.continuousOn hτ'.continuousOn,
    Int.cast_add, add_mul, hseam]
  ring

/-- **Independence of the seam.** Two boundary frames of the cylinder with the same ends have the
same relative clutching number. -/
theorem IsCylinderBoundaryFrame.relativeClutchingNumber_eq (hτ : IsCylinderBoundaryFrame u τ)
    (hτ' : IsCylinderBoundaryFrame u τ') (h₀ : ∀ t, τ' ![0, t] = τ ![0, t])
    (h₁ : ∀ t, τ' ![1, t] = τ ![1, t]) :
    relativeClutchingNumber u τ' = relativeClutchingNumber u τ := by
  have h := hτ.relativeClutchingNumber_mul_two_pi_eq hτ'
  simp only [h₀, h₁, ContinuousLinearEquiv.self_trans_symm,
    ContinuousLinearEquiv.normalizedDet_refl, Circle.sweptAngle_const, add_zero, sub_zero] at h
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h

/-! ### Boundary frames with prescribed ends -/

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace F E)] [FiniteDimensional ℂ F]
  [FiberBundle F E] [VectorBundle ℂ F E] [∀ x, IsTopologicalAddGroup (E x)]
  [∀ x, ContinuousSMul ℂ (E x)] in
/-- Along a loop `γ` with a frame `ρ`, let `φ₀` and `φ₁` be frames at `γ 0` and `γ 1` with
`φ₁ ∘ C = φ₀` in the total space. Then `ρ` read in `φ₁` at `t = 1` is `ρ` read in `φ₀` at `t = 0`,
followed by `C`. -/
private theorem trans_symm_one_eq {γ : I → X} {ρ : ∀ t, F ≃L[ℂ] E (γ t)}
    (hρ : ∀ v, TotalSpace.mk' F (γ 1) (ρ 1 v) = TotalSpace.mk' F (γ 0) (ρ 0 v))
    {φ₀ : F ≃L[ℂ] E (γ 0)} {φ₁ : F ≃L[ℂ] E (γ 1)} {C : F ≃L[ℂ] F}
    (hC : ∀ v, TotalSpace.mk' F (γ 1) (φ₁ (C v)) = TotalSpace.mk' F (γ 0) (φ₀ v)) :
    (ρ 1).trans φ₁.symm = ((ρ 0).trans φ₀.symm).trans C := by
  ext v
  have h : φ₁ (C (φ₀.symm (ρ 0 v))) = ρ 1 v := TotalSpace.mk_inj.1
    ((hC _).trans (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact (hρ v).symm))
  simp only [ContinuousLinearEquiv.trans_apply]
  rw [← h, ContinuousLinearEquiv.symm_apply_apply]

/-- **Boundary frames of the cylinder with prescribed ends.** Let `u` be a map of the cylinder,
`u (s, 1) = u (s, 0)`, and `τ₀`, `τ₁` frames along its two ends `t ↦ u (0, t)` and
`t ↦ u (1, t)`. Then there is a boundary frame of the cylinder along `u` that is `τ₀` on the left
edge and `τ₁` on the right edge. -/
theorem exists_isCylinderBoundaryFrame (hu : ∀ s, u ![s, 1] = u ![s, 0])
    {τ₀ : ∀ t, F ≃L[ℂ] E (u ![0, t])} {τ₁ : ∀ t, F ≃L[ℂ] E (u ![1, t])}
    (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀) (h₁ : IsLoopFrame (fun t ↦ u ![1, t]) τ₁) :
    ∃ τ : ∀ y, F ≃L[ℂ] E (u y), IsCylinderBoundaryFrame u τ ∧ (∀ t, τ ![0, t] = τ₀ t) ∧
      ∀ t, τ ![1, t] = τ₁ t := by
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous u)
  -- The end frames read in `φ`.
  set A₀ : I → F ≃L[ℂ] F := fun t ↦ (τ₀ t).trans (φ ![0, t]).symm
  set A₁ : I → F ≃L[ℂ] F := fun t ↦ (τ₁ t).trans (φ ![1, t]).symm
  have hA₀c : Continuous fun t ↦ (A₀ t : F →L[ℂ] F) :=
    continuous_transition_of_totalSpaceMk'_eq (f := fun t ↦ u ![0, t])
      (g := fun t ↦ u ![0, t]) (ψ := fun t ↦ φ ![0, t]) (k := A₀) h₀.continuous
      (hφ.comp (by fun_prop : Continuous fun q : I × F ↦ (![0, q.1], q.2))) fun t v ↦ by simp [A₀]
  have hA₁c : Continuous fun t ↦ (A₁ t : F →L[ℂ] F) :=
    continuous_transition_of_totalSpaceMk'_eq (f := fun t ↦ u ![1, t])
      (g := fun t ↦ u ![1, t]) (ψ := fun t ↦ φ ![1, t]) (k := A₁) h₁.continuous
      (hφ.comp (by fun_prop : Continuous fun q : I × F ↦ (![1, q.1], q.2))) fun t v ↦ by simp [A₁]
  -- The transition `C` carrying `φ` from the bottom edge to the top edge.
  obtain ⟨C, hCc, hC⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun s : I ↦ u ![s, 0]) (g := fun s ↦ u ![s, 1]) (fun s ↦ (hu s).symm)
    (φ := fun s ↦ φ ![s, 0]) (ψ := fun s ↦ φ ![s, 1])
    (hφ.comp (by fun_prop : Continuous fun q : I × F ↦ (![q.1, 0], q.2)))
    (hφ.comp (by fun_prop : Continuous fun q : I × F ↦ (![q.1, 1], q.2)))
  -- At the corners, the end frames are carried along by `C`, since they are loops; so the end
  -- frames read in `φ` extend along the boundary, carried from the bottom edge to the top by `C`.
  obtain ⟨ψ, hψc, hψL, hψR, hψT⟩ := exists_boundary_automorphisms_eq_left_right hA₀c hA₁c hCc
    (trans_symm_one_eq (γ := fun t ↦ u ![0, t]) h₀.one_eq_zero (hC 0))
    (trans_symm_one_eq (γ := fun t ↦ u ![1, t]) h₁.one_eq_zero (hC 1))
  refine ⟨fun y ↦ (ψ y).trans (φ y), ⟨?_, fun s v ↦ ?_⟩, fun t ↦ ?_, fun t ↦ ?_⟩
  · exact hφ.comp_continuousOn (continuousOn_fst.prodMk
      ((hψc.comp continuousOn_fst
        fun q (hq : q ∈ Cube.boundary (Fin 2) ×ˢ univ) ↦ hq.1).clm_apply continuousOn_snd))
  · simp only [ContinuousLinearEquiv.trans_apply]
    rw [hψT]
    exact hC s _
  · ext v
    simp [hψL, A₀]
  · ext v
    simp [hψR, A₁]

/-! ### The relative first Chern number of a cylinder -/

open Classical in
/-- The **relative first Chern number of a cylinder**: for a map `u : I² → X` of the cylinder
(`u (s, 1) = u (s, 0)`) and frames `τ₀`, `τ₁` along its ends `t ↦ u (0, t)` and `t ↦ u (1, t)`, the
relative clutching number of `E` along `u` relative to any boundary frame of the cylinder with ends
`τ₀` and `τ₁` (`TauCeti.IsCylinderBoundaryFrame.cylinderClutchingNumber_eq`). It is the relative
first Chern number `c₁^τ(u^* E)` of the pulled-back bundle over `[0, 1] × S¹` relative to the
trivializations `τ₀` and `τ₁` over its boundary. Such boundary frames exist exactly when `u` is a
map of the cylinder and `τ₀`, `τ₁` are frames along its ends
(`TauCeti.exists_isCylinderBoundaryFrame`); otherwise the number is `0`
(`TauCeti.cylinderClutchingNumber_eq_zero_of_not_isLoopFrame`). -/
def cylinderClutchingNumber (u : C(Fin 2 → I, X)) (τ₀ : ∀ t, F ≃L[ℂ] E (u ![0, t]))
    (τ₁ : ∀ t, F ≃L[ℂ] E (u ![1, t])) : ℤ :=
  if h : ∃ τ : ∀ y, F ≃L[ℂ] E (u y), IsCylinderBoundaryFrame u τ ∧ (∀ t, τ ![0, t] = τ₀ t) ∧
    ∀ t, τ ![1, t] = τ₁ t then relativeClutchingNumber u h.choose
  else 0

variable {τ₀ τ₀' : ∀ t, F ≃L[ℂ] E (u ![0, t])} {τ₁ τ₁' : ∀ t, F ≃L[ℂ] E (u ![1, t])}

/-- The relative first Chern number of a cylinder is the relative clutching number relative to any
boundary frame of the cylinder with the given ends. -/
theorem IsCylinderBoundaryFrame.cylinderClutchingNumber_eq (hτ : IsCylinderBoundaryFrame u τ)
    (h₀ : ∀ t, τ ![0, t] = τ₀ t) (h₁ : ∀ t, τ ![1, t] = τ₁ t) :
    cylinderClutchingNumber u τ₀ τ₁ = relativeClutchingNumber u τ := by
  have h : ∃ τ : ∀ y, F ≃L[ℂ] E (u y), IsCylinderBoundaryFrame u τ ∧ (∀ t, τ ![0, t] = τ₀ t) ∧
      ∀ t, τ ![1, t] = τ₁ t := ⟨τ, hτ, h₀, h₁⟩
  obtain ⟨hτ', h₀', h₁'⟩ := h.choose_spec
  rw [cylinderClutchingNumber, dite_eq_left h]
  exact hτ.relativeClutchingNumber_eq hτ' (fun t ↦ (h₀' t).trans (h₀ t).symm)
    fun t ↦ (h₁' t).trans (h₁ t).symm

/-- The relative first Chern number of a cylinder is `0` unless `u` is a map of the cylinder and
`τ₀`, `τ₁` are frames along its ends. -/
theorem cylinderClutchingNumber_eq_zero_of_not_isLoopFrame
    (h : ¬((∀ s, u ![s, 1] = u ![s, 0]) ∧ IsLoopFrame (fun t ↦ u ![0, t]) τ₀ ∧
      IsLoopFrame (fun t ↦ u ![1, t]) τ₁)) :
    cylinderClutchingNumber u τ₀ τ₁ = 0 := by
  refine dite_eq_right fun ⟨τ, hτ, h₀, h₁⟩ ↦ h ⟨hτ.apply_top_eq_bottom, ?_, ?_⟩
  · simpa only [h₀] using hτ.isLoopFrame_left
  · simpa only [h₁] using hτ.isLoopFrame_right

/-- **Change of trivialization.** For a map `u` of the cylinder and frames `τ₀`, `τ'₀` along its
end `s = 0` and `τ₁`, `τ'₁` along its end `s = 1`, `2π` times the relative first Chern number
relative to `τ'₀` and `τ'₁` is `2π` times that relative to `τ₀` and `τ₁`, plus the angle swept by
the determinant of the transition `τ₁⁻¹ τ'₁` minus the angle swept by the determinant of
`τ₀⁻¹ τ'₀`. These angles are `2π` times the windings of the determinants of the loops of
automorphisms comparing the end frames. -/
theorem cylinderClutchingNumber_mul_two_pi_eq (hu : ∀ s, u ![s, 1] = u ![s, 0])
    (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀) (h₀' : IsLoopFrame (fun t ↦ u ![0, t]) τ₀')
    (h₁ : IsLoopFrame (fun t ↦ u ![1, t]) τ₁) (h₁' : IsLoopFrame (fun t ↦ u ![1, t]) τ₁') :
    (cylinderClutchingNumber u τ₀' τ₁' : ℝ) * (2 * Real.pi) =
      cylinderClutchingNumber u τ₀ τ₁ * (2 * Real.pi) +
        Circle.sweptAngle (fun t ↦ ((τ₁' t).trans (τ₁ t).symm).normalizedDet) -
        Circle.sweptAngle (fun t ↦ ((τ₀' t).trans (τ₀ t).symm).normalizedDet) := by
  obtain ⟨τ, hτ, hτ₀, hτ₁⟩ := exists_isCylinderBoundaryFrame hu h₀ h₁
  obtain ⟨τ', hτ', hτ₀', hτ₁'⟩ := exists_isCylinderBoundaryFrame hu h₀' h₁'
  rw [hτ.cylinderClutchingNumber_eq hτ₀ hτ₁, hτ'.cylinderClutchingNumber_eq hτ₀' hτ₁',
    hτ.relativeClutchingNumber_mul_two_pi_eq hτ']
  simp only [hτ₀, hτ₁, hτ₀', hτ₁']

/-- **Rotating an end frame.** For a map `u` of the cylinder and frames `τ₀`, `τ₁` along its ends,
replacing `τ₁` by its rotation `τ'₁ t = e^{2π i t} τ₁ t` by the scalars of the unit circle adds the
complex rank of `E` to the relative first Chern number: the determinant of the rotation winds
`dim_ℂ F` times around the circle. -/
theorem cylinderClutchingNumber_eq_add_finrank (hu : ∀ s, u ![s, 1] = u ![s, 0])
    (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀) (h₁ : IsLoopFrame (fun t ↦ u ![1, t]) τ₁)
    (h : ∀ t v, τ₁' t v = (Circle.exp (2 * Real.pi * t) : ℂ) • τ₁ t v) :
    cylinderClutchingNumber u τ₀ τ₁' = cylinderClutchingNumber u τ₀ τ₁ + Module.finrank ℂ F := by
  have hrot (t : I) (v : F) : τ₁' t v = τ₁ t ((Circle.exp (2 * Real.pi * t) : ℂ) • v) := by
    rw [h, map_smul]
  have hexp (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) : Circle.exp (2 * Real.pi * t) = 1 := by
    rcases ht with ht | ht <;> simp [ht]
  -- The rotated frame is a frame along the end `s = 1`.
  have h₁' : IsLoopFrame (fun t ↦ u ![1, t]) τ₁' := by
    refine ⟨(h₁.continuous.comp (by fun_prop : Continuous fun q : I × F ↦
      (q.1, (Circle.exp (2 * Real.pi * q.1) : ℂ) • q.2))).congr fun q ↦ by simp [hrot],
      fun v ↦ ?_⟩
    rw [hrot, hrot, hexp 1 (Or.inr rfl), hexp 0 (Or.inl rfl), Circle.coe_one, one_smul]
    exact h₁.one_eq_zero v
  have key := cylinderClutchingNumber_mul_two_pi_eq hu h₀ h₀ h₁ h₁'
  -- Along the end `s = 1` the transition is the rotation, whose determinant sweeps the angle
  -- `2π dim F`; along the end `s = 0` it is the identity.
  have hdet (t : I) : ((τ₁' t).trans (τ₁ t).symm).normalizedDet =
      Circle.exp (2 * Real.pi * t) ^ Module.finrank ℂ F :=
    ContinuousLinearEquiv.normalizedDet_eq_pow_finrank_of_apply_eq_smul fun v ↦ by simp [hrot]
  have hswept : Circle.sweptAngle (fun t : I ↦ Circle.exp (2 * Real.pi * t) ^ Module.finrank ℂ F) =
      Module.finrank ℂ F * (2 * Real.pi) := by
    rw [Circle.sweptAngle_eq_sub (by fun_prop)
      (θ := fun t : I ↦ Module.finrank ℂ F * (2 * Real.pi * t)) (by fun_prop)
      fun t ↦ by rw [← nsmul_eq_mul, Circle.exp_nsmul]]
    simp
  simp only [hdet, hswept, ContinuousLinearEquiv.self_trans_symm,
    ContinuousLinearEquiv.normalizedDet_refl, Circle.sweptAngle_const, sub_zero] at key
  have h2π : ((cylinderClutchingNumber u τ₀ τ₁' : ℤ) : ℝ) * (2 * Real.pi) =
      ((cylinderClutchingNumber u τ₀ τ₁ + Module.finrank ℂ F : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    linarith
  exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) h2π

/-- **Extension.** If the end frames `τ₀` and `τ₁` are the ends of a frame `Φ` of `E` along `u`
that is continuous on the whole square and agrees on the top and bottom edges, that is, a frame
over the whole cylinder, then the relative first Chern number vanishes. -/
theorem cylinderClutchingNumber_eq_zero_of_continuous {Φ : ∀ y, F ≃L[ℂ] E (u y)}
    (hΦ : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (Φ q.1 q.2))
    (hT : ∀ s v,
      TotalSpace.mk' F (u ![s, 1]) (Φ ![s, 1] v) = TotalSpace.mk' F (u ![s, 0]) (Φ ![s, 0] v))
    (h₀ : ∀ t, Φ ![0, t] = τ₀ t) (h₁ : ∀ t, Φ ![1, t] = τ₁ t) :
    cylinderClutchingNumber u τ₀ τ₁ = 0 := by
  rw [IsCylinderBoundaryFrame.cylinderClutchingNumber_eq ⟨hΦ.continuousOn, hT⟩ h₀ h₁]
  exact relativeClutchingNumber_eq_zero_of_continuous u hΦ

/-- **The relative first Chern number from a frame over the cylinder.** Let `Φ` be a frame of `E`
along a map `u` of the cylinder, continuous on the whole square and agreeing on its top and bottom
edges. For frames `τ₀`, `τ₁` along the two ends, `2π` times the relative first Chern number of `u`
relative to them is the angle swept by the determinant of `τ₁` read in `Φ` along the end `s = 1`,
minus the angle swept by the determinant of `τ₀` read in `Φ` along the end `s = 0`. -/
theorem cylinderClutchingNumber_mul_two_pi_eq_of_continuous {Φ : ∀ y, F ≃L[ℂ] E (u y)}
    (hΦ : Continuous fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (Φ q.1 q.2))
    (hT : ∀ s v,
      TotalSpace.mk' F (u ![s, 1]) (Φ ![s, 1] v) = TotalSpace.mk' F (u ![s, 0]) (Φ ![s, 0] v))
    (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀) (h₁ : IsLoopFrame (fun t ↦ u ![1, t]) τ₁) :
    (cylinderClutchingNumber u τ₀ τ₁ : ℝ) * (2 * Real.pi) =
      Circle.sweptAngle (fun t ↦ ((τ₁ t).trans (Φ ![1, t]).symm).normalizedDet) -
        Circle.sweptAngle (fun t ↦ ((τ₀ t).trans (Φ ![0, t]).symm).normalizedDet) := by
  have hΦ' : IsCylinderBoundaryFrame u Φ := ⟨hΦ.continuousOn, hT⟩
  rw [cylinderClutchingNumber_mul_two_pi_eq hΦ'.apply_top_eq_bottom hΦ'.isLoopFrame_left h₀
    hΦ'.isLoopFrame_right h₁,
    cylinderClutchingNumber_eq_zero_of_continuous hΦ hT (fun _ ↦ rfl) fun _ ↦ rfl]
  simp

/-- **Reparametrization.** Let `φ : I → I` be continuous with `φ 0 = 0` and `φ 1 = 1`. The
relative first Chern number of a map `u` of the cylinder is that of its reparametrization
`(s, t) ↦ u (φ s, t)` along the cylinder, relative to the same end frames. -/
theorem cylinderClutchingNumber_reparam {u' : C(Fin 2 → I, X)} (φ : C(I, I))
    (hφ₀ : φ 0 = 0) (hφ₁ : φ 1 = 1) (hu' : ∀ y, u' y = u ![φ (y 0), y 1])
    (hu : ∀ s, u ![s, 1] = u ![s, 0]) (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀)
    (h₁ : IsLoopFrame (fun t ↦ u ![1, t]) τ₁)
    {ρ₀ : ∀ t, F ≃L[ℂ] E (u' ![0, t])} {ρ₁ : ∀ t, F ≃L[ℂ] E (u' ![1, t])}
    (hρ₀ : ∀ t v, TotalSpace.mk' F (u' ![0, t]) (ρ₀ t v) = TotalSpace.mk' F (u ![0, t]) (τ₀ t v))
    (hρ₁ : ∀ t v, TotalSpace.mk' F (u' ![1, t]) (ρ₁ t v) = TotalSpace.mk' F (u ![1, t]) (τ₁ t v)) :
    cylinderClutchingNumber u' ρ₀ ρ₁ = cylinderClutchingNumber u τ₀ τ₁ := by
  obtain ⟨τ, hτ, hτ₀, hτ₁⟩ := exists_isCylinderBoundaryFrame hu h₀ h₁
  have hmk {y y' : Fin 2 → I} (h : y = y') (v : F) :
      TotalSpace.mk' F (u y) (τ y v) = TotalSpace.mk' F (u y') (τ y' v) :=
    congrArg (fun y ↦ TotalSpace.mk' F (u y) (τ y v)) h
  -- The boundary frame of the reparametrized cylinder read off from `τ`.
  let τ' : ∀ y, F ≃L[ℂ] E (u' y) := fun y ↦ (τ ![φ (y 0), y 1]).trans (fiberCast (hu' y).symm)
  have hτ'mk (y : Fin 2 → I) (v : F) :
      TotalSpace.mk' F (u' y) (τ' y v) = TotalSpace.mk' F (u ![φ (y 0), y 1]) (τ _ v) :=
    mk_fiberCast _ _
  have hτ' : IsCylinderBoundaryFrame u' τ' := by
    refine ⟨(hτ.continuousOn.comp (by fun_prop : Continuous fun q : (Fin 2 → I) × F ↦
      ((![φ (q.1 0), q.1 1] : Fin 2 → I), q.2)).continuousOn
        fun q (hq : q ∈ Cube.boundary (Fin 2) ×ˢ univ) ↦
          ⟨Cube.vecCons_comp_mem_boundary hφ₀ hφ₁ hq.1, mem_univ _⟩).congr fun q _ ↦ hτ'mk q.1 q.2,
      fun s v ↦ ?_⟩
    rw [hτ'mk, hτ'mk]
    exact ((hmk (by simp) v).trans (hτ.top_eq_bottom (φ s) v)).trans (hmk (by simp) v)
  -- Its ends are the given frames.
  have hend {t : I} {i : I} (hi : φ i = i) {ρ : F ≃L[ℂ] E (u' ![i, t])}
      {ρ₀ : F ≃L[ℂ] E (u ![i, t])} (hρ : ∀ v, TotalSpace.mk' F _ (ρ v) = TotalSpace.mk' F _ (ρ₀ v))
      (hρ₀ : τ ![i, t] = ρ₀) : τ' ![i, t] = ρ := by
    refine ContinuousLinearEquiv.ext <| funext fun v ↦ (TotalSpace.mk_inj (F := F)).1 ?_
    rw [hτ'mk, hρ, ← hρ₀]
    exact hmk (by simp [hi]) v
  rw [hτ'.cylinderClutchingNumber_eq (fun t ↦ hend hφ₀ (hρ₀ t) (hτ₀ t))
      (fun t ↦ hend hφ₁ (hρ₁ t) (hτ₁ t)),
    hτ.cylinderClutchingNumber_eq hτ₀ hτ₁]
  exact relativeClutchingNumber_reparam φ hφ₀ hφ₁ hu' hτ.continuousOn fun y _ v ↦ hτ'mk y v

/-- **The trivial cylinder.** Let `u` be constant along the cylinder, `u (s, t) = u (0, t)`, the
trivial cylinder over the loop `t ↦ u (0, t)`, and let `τ₀` be a frame along this loop and `τ₁` the
same frame at the other end. Then the relative first Chern number vanishes. -/
theorem cylinderClutchingNumber_eq_zero_of_apply_eq (hu : ∀ s t, u ![s, t] = u ![0, t])
    (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀)
    (h₁ : ∀ t v, TotalSpace.mk' F (u ![1, t]) (τ₁ t v) = TotalSpace.mk' F (u ![0, t]) (τ₀ t v)) :
    cylinderClutchingNumber u τ₀ τ₁ = 0 := by
  obtain ⟨φ, hφ⟩ := exists_continuous_frame (𝕜 := ℂ) (F := F) (E := E) (map_continuous u)
  -- The frame `τ₀` spread along the cylinder, read in `φ`.
  obtain ⟨A, hAc, hA⟩ := exists_continuous_transition_of_continuous_frame
    (f := fun y : Fin 2 → I ↦ u ![0, y 1]) (g := u)
    (fun y ↦ by rw [← hu (y 0) (y 1)]; congr 1; ext i; fin_cases i <;> rfl)
    (φ := fun y ↦ τ₀ (y 1)) (ψ := φ)
    (h₀.continuous.comp (by fun_prop : Continuous fun q : (Fin 2 → I) × F ↦ (q.1 1, q.2))) hφ
  have hΦ : Continuous fun q : (Fin 2 → I) × F ↦
      TotalSpace.mk' F (u q.1) (((A q.1).trans (φ q.1)) q.2) :=
    hφ.comp (continuous_fst.prodMk ((hAc.comp continuous_fst).clm_apply continuous_snd))
  refine cylinderClutchingNumber_eq_zero_of_continuous (Φ := fun y ↦ (A y).trans (φ y)) hΦ
    (fun s v ↦ ?_) (fun t ↦ ?_) fun t ↦ ?_
  · exact ((hA ![s, 1] v).trans (h₀.one_eq_zero v)).trans (hA ![s, 0] v).symm
  · ext v
    exact TotalSpace.mk_inj.1 (hA ![0, t] v)
  · ext v
    exact TotalSpace.mk_inj.1 ((hA ![1, t] v).trans (h₁ t v).symm)

/-- **The rotated trivial cylinder.** On the trivial cylinder `(s, t) ↦ u (0, t)` over a loop with a
frame `τ₀`, relative to `τ₀` at the end `s = 0` and its rotation `e^{2π i t} τ₀ t` by the scalars
of the unit circle at the end `s = 1`, the relative first Chern number is the complex rank of
`E`. -/
theorem cylinderClutchingNumber_eq_finrank (hu : ∀ s t, u ![s, t] = u ![0, t])
    (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀)
    (h₁ : ∀ t v, TotalSpace.mk' F (u ![1, t]) (τ₁ t v) = TotalSpace.mk' F (u ![0, t]) (τ₀ t v))
    (h : ∀ t v, τ₁' t v = (Circle.exp (2 * Real.pi * t) : ℂ) • τ₁ t v) :
    cylinderClutchingNumber u τ₀ τ₁' = Module.finrank ℂ F := by
  have hu' (s : I) : u ![s, 1] = u ![s, 0] := by
    rw [hu s 1, hu s 0]
    exact h₀.apply_one_eq_zero
  rw [cylinderClutchingNumber_eq_add_finrank hu' h₀ (h₀.of_totalSpaceMk'_eq h₁) h,
    cylinderClutchingNumber_eq_zero_of_apply_eq hu h₀ h₁, zero_add]

/-- **Excision.** Let `τ` be a frame of `E` along a map `u` of the square that is continuous on the
boundary and along the vertical segment `s = 1/2`, and agrees on the top and bottom edges. Then
the relative first Chern number of the cylinder `u` relative to the ends of `τ` is the sum of those
of its two halves `u ∘ cubeLeftHalf 0` and `u ∘ cubeRightHalf 0`, relative to the ends of `τ` on
them. The two halves meet along the loop `s = 1/2`, where both use the frame `τ`. -/
theorem cylinderClutchingNumber_eq_add
    (hτ : ContinuousOn (fun q : (Fin 2 → I) × F ↦ TotalSpace.mk' F (u q.1) (τ q.1 q.2))
      ((Cube.boundary (Fin 2) ∪ {y | (y 0 : ℝ) = 1 / 2}) ×ˢ univ))
    (hT : ∀ s v,
      TotalSpace.mk' F (u ![s, 1]) (τ ![s, 1] v) = TotalSpace.mk' F (u ![s, 0]) (τ ![s, 0] v)) :
    cylinderClutchingNumber u (fun t ↦ τ ![0, t]) (fun t ↦ τ ![1, t]) =
      cylinderClutchingNumber (u.comp (cubeLeftHalf 0)) (fun t ↦ τ (cubeLeftHalf 0 ![0, t]))
          (fun t ↦ τ (cubeLeftHalf 0 ![1, t])) +
        cylinderClutchingNumber (u.comp (cubeRightHalf 0)) (fun t ↦ τ (cubeRightHalf 0 ![0, t]))
          (fun t ↦ τ (cubeRightHalf 0 ![1, t])) := by
  -- The restriction of `τ` to a half is a boundary frame of the half-cylinder.
  have hhalf (k : C(Fin 2 → I, Fin 2 → I))
      (hk : MapsTo k (Cube.boundary (Fin 2)) (Cube.boundary (Fin 2) ∪ {y | (y 0 : ℝ) = 1 / 2}))
      (hkT : ∀ s, k ![s, 1] = ![k ![s, 0] 0, 1] ∧ k ![s, 0] = ![k ![s, 0] 0, 0]) :
      IsCylinderBoundaryFrame (u.comp k) fun y ↦ τ (k y) := by
    refine ⟨hτ.comp ((k.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq ↦ ⟨hk hq.1, mem_univ _⟩, fun s v ↦ ?_⟩
    -- Both edges of the half are read at the points `(c, 1)` and `(c, 0)` of the square.
    have key : ∀ y y' : Fin 2 → I, y = ![k ![s, 0] 0, 1] → y' = ![k ![s, 0] 0, 0] →
        TotalSpace.mk' F (u y) (τ y v) = TotalSpace.mk' F (u y') (τ y' v) := by
      rintro y y' rfl rfl
      exact hT _ v
    exact key _ _ (hkT s).1 (hkT s).2
  have hL := hhalf (cubeLeftHalf 0) mapsTo_cubeLeftHalf fun s ↦
    ⟨by ext i; fin_cases i <;> simp [cubeLeftHalf_apply_of_ne],
      by ext i; fin_cases i <;> simp [cubeLeftHalf_apply_of_ne]⟩
  have hR := hhalf (cubeRightHalf 0) mapsTo_cubeRightHalf fun s ↦
    ⟨by ext i; fin_cases i <;> simp [cubeRightHalf_apply_of_ne],
      by ext i; fin_cases i <;> simp [cubeRightHalf_apply_of_ne]⟩
  have hτ' : IsCylinderBoundaryFrame u τ :=
    ⟨hτ.mono (prod_mono subset_union_left subset_rfl), hT⟩
  rw [hτ'.cylinderClutchingNumber_eq (fun _ ↦ rfl) (fun _ ↦ rfl),
    hL.cylinderClutchingNumber_eq (fun _ ↦ rfl) (fun _ ↦ rfl),
    hR.cylinderClutchingNumber_eq (fun _ ↦ rfl) (fun _ ↦ rfl)]
  exact relativeClutchingNumber_eq_add u hτ

/-- **Clutching the ends.** Let `u` be a map of the cylinder that also agrees on the left and right
edges, so that it is a map of the torus, and let `τ₁` be the frame `τ₀` along the end `s = 0`, read
at the end `s = 1`. Gluing the two ends of the cylinder, the relative first Chern number relative to
`τ₀` and `τ₁` is the first Chern number of `E` on the torus. -/
theorem cylinderClutchingNumber_eq_torusClutchingNumber (hu : ∀ s, u ![s, 1] = u ![s, 0])
    (h₀ : IsLoopFrame (fun t ↦ u ![0, t]) τ₀)
    (h₁ : ∀ t v, TotalSpace.mk' F (u ![1, t]) (τ₁ t v) = TotalSpace.mk' F (u ![0, t]) (τ₀ t v)) :
    cylinderClutchingNumber u τ₀ τ₁ = torusClutchingNumber F E u := by
  obtain ⟨τ, hτ, hτ₀, hτ₁⟩ := exists_isCylinderBoundaryFrame hu h₀
    (h₀.of_totalSpaceMk'_eq (γ' := fun t ↦ u ![1, t]) h₁)
  have hτT : IsTorusFrame u τ := ⟨hτ.continuousOn, fun t v ↦ by rw [hτ₀, hτ₁]; exact h₁ t v,
    hτ.top_eq_bottom⟩
  rw [hτ.cylinderClutchingNumber_eq hτ₀ hτ₁, hτT.torusClutchingNumber_eq]

end TauCeti
