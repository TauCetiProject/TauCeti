/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Extension
public import TauCeti.Topology.VectorBundle.Associated.Circle.Character
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
public import TauCeti.Topology.VectorBundle.SpinStructure.IsoClass
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Topology.VectorBundle.Associated.Equiv
import TauCeti.Topology.VectorBundle.Associated.Extension
import TauCeti.Topology.VectorBundle.Associated.EulerClass
import TauCeti.Topology.VectorBundle.Associated.Pullback
import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv

/-!
# The first Chern class of a `Spinᶜ` structure

The **first Chern class** `c₁(𝔰) ∈ H²(X; ℤ)` of a `Spinᶜ` structure `𝔰` on a real vector bundle
`E → X` (`TauCeti.SpinCStructure.firstChernClass`) is the first Chern class of its determinant
line `L = P ×_{z²} ℂ` (`TauCeti.SpinCStructure.determinantLine`), the Euler class of the underlying
oriented real plane bundle (`TauCeti.lineFirstChernClass`). Since `Spinᶜ(n)` acts on the model of
`L` through the determinant character, it is also the first Chern class of that character
(`TauCeti.SpinCStructure.firstChernClass_eq_characterFirstChernClass`).

It is natural under pullback (`TauCeti.SpinCStructure.firstChernClass_pullback`): the determinant
line of the pulled-back structure `f^* 𝔰` is, fibre by fibre, the determinant line of `𝔰` at
`f y`, through the continuous linear comparison `[p, v] ↦ [p, v]` of associating and pulling back
(`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv`), so `c₁(f^* 𝔰) = f^* c₁(𝔰)`.

It depends only on the equivalence class of `𝔰`
(`TauCeti.OrthonormalFrameLift.Equiv.firstChernClass_eq`): an equivalence `φ : 𝔰 ≃ 𝔱` of
principal `Spinᶜ(n)`-bundles induces the continuous complex linear isomorphism `[p, v] ↦ [φ p, v]`
of their determinant lines (`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`).
So it is a function of isomorphism classes (`TauCeti.SpinCStructure.IsoClass.firstChernClass`).

The determinant model is `ℂ`, a type in the lowest universe, and the first Chern class of a line
bundle is defined for a base in the universe of the model fibre, so the base `X` is a type in the
lowest universe.

## Main definitions

* `TauCeti.SpinCStructure.firstChernClass`: the first Chern class `c₁(𝔰)` of a `Spinᶜ` structure.
* `TauCeti.SpinCStructure.IsoClass.firstChernClass`: the first Chern class of an isomorphism class
  of `Spinᶜ` structures.

## Main results

* `TauCeti.SpinCStructure.firstChernClass_eq_lineFirstChernClass_extend`: `c₁(𝔰)` is the first
  Chern class of the determinant circle bundle `P ×_det U(1)`.
* `TauCeti.SpinCStructure.firstChernClass_eq_characterFirstChernClass`: `c₁(𝔰)` is the first Chern
  class of the determinant character of `Spinᶜ(n)`.
* `TauCeti.SpinCStructure.firstChernClass_pullback`: `c₁(f^* 𝔰) = f^* c₁(𝔰)`.
* `TauCeti.OrthonormalFrameLift.Equiv.firstChernClass_eq`: equivalent `Spinᶜ` structures have the
  same first Chern class.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1.
* R. C. Kirby, *The topology of 4-manifolds*, Lecture Notes in Mathematics 1374, Springer, 1989,
  Chapter IV.
-/

public section

noncomputable section

open Bundle CliffordAlgebra Module

namespace TauCeti

namespace SpinCStructure

variable {n : ℕ} [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQn" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)

variable {X : Type} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- **The first Chern class of a `Spinᶜ` structure**: `c₁(𝔰) ∈ H²(X; ℤ)`, the first Chern class of
its determinant line. -/
def firstChernClass (s : SpinCStructure F E n) :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  lineFirstChernClass (DeterminantModel n) s.determinantLine (DeterminantModel.finrank_eq_one n)

/-- `c₁(𝔰)` is the first Chern class of the determinant line of `𝔰`. -/
theorem firstChernClass_def (s : SpinCStructure F E n) :
    s.firstChernClass =
      lineFirstChernClass (DeterminantModel n) s.determinantLine
        (DeterminantModel.finrank_eq_one n) :=
  (rfl)

/-- **`c₁(𝔰)` is the class of the determinant circle bundle**: the determinant line `P ×_det ℂ` of
`𝔰` is the line of the principal circle bundle `P ×_det U(1)`, by `[p, w] ↦ [[p, 1], w]`, so
`c₁(𝔰) = c₁((P ×_det U(1)) ×_{U(1)} ℂ)`. -/
theorem firstChernClass_eq_lineFirstChernClass_extend (s : SpinCStructure F E n) :
    s.firstChernClass =
      lineFirstChernClass ℂ
        (AssociatedBundle Circle (PrincipalBundle.Extend s.P
          (spinCGroup.detContinuousMonoidHom (realCliffordForm n 0) hQn).toMonoidHom
          (spinCGroup.detContinuousMonoidHom (realCliffordForm n 0) hQn).continuous_toFun) ℂ)
        (finrank_self ℂ) := by
  rw [firstChernClass_def, lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_of_fiberwise (finrank_self ℂ) (DeterminantModel.finrank_eq_one n)
    (PrincipalBundle.Extend.continuous_associatedEquivOfEquivariant (P := s.P) _ _
      DeterminantModel.toComplex.toContinuousLinearEquiv fun g w ↦ by
        simp [Circle.smul_def])

/-- **`c₁(𝔰)` is the first Chern class of the determinant character**: the determinant line is the
line `P ×_{det} ℂ` of the determinant character `[s, z] ↦ z²` of `Spinᶜ(n)`, so it has the first
Chern class of that character (`TauCeti.PrincipalBundle.characterFirstChernClass`). -/
theorem firstChernClass_eq_characterFirstChernClass {E : X → Type}
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] (s : SpinCStructure F E n) :
    s.firstChernClass = PrincipalBundle.characterFirstChernClass s.P
      (spinCGroup.detContinuousMonoidHom (realCliffordForm n 0) hQn) := by
  rw [firstChernClass_def]
  exact PrincipalBundle.lineFirstChernClass_eq_characterFirstChernClass s.P _
    (DeterminantModel.finrank_eq_one n) fun g w ↦ by
      rw [DeterminantModel.smul_eq_det_smul, spinCGroup.detContinuousMonoidHom_apply]

variable {Y : Type} [TopologicalSpace Y] (s : SpinCStructure F E n) (f : C(Y, X))

/-- **Naturality of the first Chern class**: `c₁(f^* 𝔰) = f^* c₁(𝔰)` for a continuous map
`f : Y → X`. -/
theorem firstChernClass_pullback :
    firstChernClass (s.pullback f) =
      TopCat.singularCohomologyMap (TopCat.ofHom f) 2 s.firstChernClass := by
  rw [firstChernClass_def, firstChernClass_def, lineFirstChernClass_def,
    lineFirstChernClass_def]
  -- `determinantLine (s.pullback f)` unfolds to `AssociatedBundle _ (f *ᵖ s.P) _` only at
  -- default transparency (`determinantLine` is an abbrev, but `s.pullback` is a def whose
  -- frame bundle is `f *ᵖ s.P`). So `φ` typechecks, and the final step uses `exact`, which
  -- unifies at that transparency, rather than `rw` or `simp`.
  refine complexEulerClass_eq_singularCohomologyMap_of_fiberwise (F := DeterminantModel n)
    (E := s.determinantLine) (F' := DeterminantModel n) (E' := determinantLine (s.pullback f))
    (g := f) (DeterminantModel.finrank_eq_one n) (DeterminantModel.finrank_eq_one n)
    (φ := fun y ↦ AssociatedBundle.pullbackContinuousLinearEquiv ℂ f y) ?_
  have h := (Pullback.continuous_lift (DeterminantModel n) s.determinantLine f).comp
    (AssociatedBundle.pullbackHomeomorph (G := spinCGroup (realCliffordForm n 0) hQn) (P := s.P)
      (F := DeterminantModel n) f).continuous
  refine h.congr fun v ↦ ?_
  rw [Function.comp_apply, AssociatedBundle.pullbackHomeomorph_apply]
  exact (Pullback.lift_mk (F := DeterminantModel n) _ _ _).trans (congrArg (TotalSpace.mk _)
    (AssociatedBundle.pullbackContinuousLinearEquiv_apply f v.proj v.snd).symm)

end SpinCStructure

namespace OrthonormalFrameLift

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- **Equivalent `Spinᶜ` structures have the same first Chern class.** An equivalence `φ : 𝔰 ≃ 𝔱`
induces the continuous complex linear isomorphism `[p, v] ↦ [φ p, v]` of the determinant lines, so
`c₁(𝔰) = c₁(𝔱)`. -/
theorem Equiv.firstChernClass_eq {s t : SpinCStructure F E n} (φ : s.Equiv t) :
    s.firstChernClass = t.firstChernClass := by
  rw [SpinCStructure.firstChernClass_def, SpinCStructure.firstChernClass_def,
    lineFirstChernClass_def, lineFirstChernClass_def]
  exact complexEulerClass_eq_of_fiberwise (SpinCStructure.DeterminantModel.finrank_eq_one n)
    (SpinCStructure.DeterminantModel.finrank_eq_one n)
    (φ.toPrincipalBundleEquiv.continuous_associatedContinuousLinearEquiv (𝕜 := ℂ)
      (F := SpinCStructure.DeterminantModel n))

end OrthonormalFrameLift

namespace SpinCStructure.IsoClass

variable {n : ℕ} [NeZero n] {X : Type} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- The **first Chern class of an isomorphism class** of `Spinᶜ` structures: that of every structure
in the class. -/
def firstChernClass (c : IsoClass F E n) :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 :=
  OrthonormalFrameLift.IsoClass.lift (fun s ↦ SpinCStructure.firstChernClass s)
    (fun _ _ ⟨φ⟩ ↦ φ.firstChernClass_eq) c

/-- The first Chern class of the class of `s` is that of `s`. -/
@[simp]
theorem firstChernClass_mk (s : SpinCStructure F E n) :
    firstChernClass (.mk s) = s.firstChernClass :=
  OrthonormalFrameLift.IsoClass.lift_mk _ _ s

end SpinCStructure.IsoClass

end TauCeti
