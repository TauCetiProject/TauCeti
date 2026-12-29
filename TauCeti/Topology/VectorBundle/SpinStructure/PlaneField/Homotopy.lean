/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.Section.Homotopy
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Pullback
import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Product
import TauCeti.Topology.VectorBundle.SpinStructure.Descent

/-!
# Homotopy invariance of the `Spinᶜ` structure of a vector field

Let `E → X` be an oriented rank-three real vector bundle with fibre inner products over a
paracompact R₁ space, such as the tangent bundle of an oriented Riemannian three-manifold. A
continuous nowhere vanishing section `V` has a `Spinᶜ` structure `𝔰(V)`
(`TauCeti.OrthonormalFrameBundle.vectorFieldSpinCStructure`), that of the oriented plane field
`V^⊥`. This file shows that sections homotopic through sections without zeros have equivalent
`Spinᶜ` structures (`nonempty_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn`). For
unit sections `R` and `R'` this is homotopy invariance of the `Spinᶜ` structure of an oriented plane
field, a homotopy of oriented plane fields being a homotopy of their unit normals
(`nonempty_planeFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn`). There is also a version over
a subset `A` of `X`, for the pullbacks along continuous maps from paracompact R₁ spaces with values
in `A` (`nonempty_pullback_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn`).
These names are in the namespace `TauCeti.OrthonormalFrameBundle`.

**The proof.** A homotopy `H` from `V` to `W` is a nowhere vanishing section of the pullback
`pr₁^* E` over the cylinder `X × I`, with its own `Spinᶜ` structure `𝔰(H)`. Over the slice `X × {0}`
it agrees with `pr₁^* 𝔰(V)`, and over `X × {1}` with `pr₁^* 𝔰(W)`. `Spinᶜ` structures over a
cylinder which agree over one slice are equivalent
(`TauCeti.SpinCStructure.nonempty_equiv_of_nonempty_pullback_slice_equiv`). So
`pr₁^* 𝔰(V)` and `pr₁^* 𝔰(W)` are equivalent, and restricting to a slice gives `𝔰(V) ≃ 𝔰(W)`.

## Main results

In the namespace `TauCeti.OrthonormalFrameBundle`:

* `nonempty_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn`,
  `nonempty_planeFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn`: homotopy invariance for
  nowhere vanishing vector fields and for oriented plane fields.
* `nonempty_pullback_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn`: sections homotopic
  over `A ⊆ X` have equivalent `Spinᶜ` structures over every paracompact R₁ space mapping to `A`.

## References

* P. B. Kronheimer and T. S. Mrowka, *Monopoles and contact structures*, Inventiones
  Mathematicae 130 (1997), 209–255 (the canonical `Spinᶜ` structure of an oriented plane field).
-/

public section

open Bundle Module Set
open scoped unitInterval

namespace TauCeti

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace OrthonormalFrameBundle

variable {X : Type*} [TopologicalSpace X] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
  [ContinuousFiberNorm F E] (s : VectorBundleOrientation F E (Fin 3))
  (o : Orientation ℝ ℝ³ (Fin 3)) {R R' V W : ∀ x, E x}
  (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
  (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0)
  (hF : finrank ℝ F = 3)

section Cylinder

variable [R1Space X] [ParacompactSpace X] {H : ∀ x, I → E x}

/-- A family of sections without zeros has, as a section over the cylinder `X × I`, the `Spinᶜ`
structure pulled back from any of its members. -/
private theorem nonempty_vectorFieldSpinCStructure_cylinder_equiv
    (hH : Continuous fun q : X × I ↦
      (⟨q, H q.1 q.2⟩ : TotalSpace F ((ContinuousMap.fst : C(X × I, X)) *ᵖ E)))
    (hH₀ : ∀ q : X × I, H q.1 q.2 ≠ 0) (t₀ : I) (h : ∀ x, H x t₀ = V x) :
    Nonempty ((vectorFieldSpinCStructure (s.pullback ContinuousMap.fst) o hH hH₀ hF).Equiv
      ((vectorFieldSpinCStructure s o hV hV₀ hF).pullback ContinuousMap.fst)) := by
  -- The constant family with value `V`, as a section over the cylinder.
  have hV' : Continuous fun q : X × I ↦
      (⟨q, V q.1⟩ : TotalSpace F ((ContinuousMap.fst : C(X × I, X)) *ᵖ E)) :=
    Pullback.continuous_section_comp hV continuous_fst
  let j : C(X, X × I) := (ContinuousMap.id X).prodMk (.const X t₀)
  have hj : Continuous fun x ↦
      (⟨x, H x t₀⟩ : TotalSpace F (j *ᵖ ((ContinuousMap.fst : C(X × I, X)) *ᵖ E))) :=
    Pullback.continuous_section_comp hH j.continuous
  obtain ⟨φ⟩ := nonempty_vectorFieldSpinCStructure_pullback_equiv (s.pullback ContinuousMap.fst) o
    hF j hH hH₀ hj (fun x ↦ hH₀ (x, t₀)) fun _ ↦ rfl
  obtain ⟨φ'⟩ := nonempty_vectorFieldSpinCStructure_pullback_equiv (s.pullback ContinuousMap.fst) o
    hF j hV' (fun q ↦ hV₀ q.1) hj (fun x ↦ hH₀ (x, t₀)) h
  obtain ⟨ψ⟩ := nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF ContinuousMap.fst hV hV₀
    hV' (fun q ↦ hV₀ q.1) fun _ ↦ rfl
  obtain ⟨χ⟩ := SpinCStructure.nonempty_equiv_of_nonempty_pullback_slice_equiv t₀ ⟨φ.symm.trans φ'⟩
  exact ⟨χ.trans ψ⟩

/-- **Homotopic vector fields have equivalent `Spinᶜ` structures.** Let `V` and `W` be continuous
nowhere vanishing sections of an oriented rank-three bundle over a paracompact R₁ space, homotopic
through sections without zeros. Then the `Spinᶜ` structures of `V` and `W` are equivalent. -/
theorem nonempty_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn
    (h : NonvanishingHomotopicOn F univ V W) :
    Nonempty ((vectorFieldSpinCStructure s o hV hV₀ hF).Equiv
      (vectorFieldSpinCStructure s o hW hW₀ hF)) := by
  obtain ⟨H, hH, hne, h₀, h₁⟩ := nonvanishingHomotopicOn_iff.1 h
  rw [univ_prod_univ, continuousOn_univ] at hH
  have hH' : Continuous fun q : X × I ↦
      (⟨q, H q.1 q.2⟩ : TotalSpace F ((ContinuousMap.fst : C(X × I, X)) *ᵖ E)) :=
    Pullback.continuous_iff.2 ⟨continuous_id, hH⟩
  have hne' (q : X × I) : H q.1 q.2 ≠ 0 := hne q.1 (mem_univ _) q.2
  obtain ⟨φ⟩ := nonempty_vectorFieldSpinCStructure_cylinder_equiv s o hV hV₀ hF hH' hne' 0
    fun x ↦ h₀ x (mem_univ x)
  obtain ⟨ψ⟩ := nonempty_vectorFieldSpinCStructure_cylinder_equiv s o hW hW₀ hF hH' hne' 1
    fun x ↦ h₁ x (mem_univ x)
  exact ⟨(φ.symm.trans ψ).ofPullbackFst 0⟩

/-- **Homotopic oriented plane fields have equivalent `Spinᶜ` structures.** Let `R` and `R'` be
continuous unit sections of an oriented rank-three bundle over a paracompact R₁ space, homotopic
through sections without zeros; this is a homotopy of the oriented plane fields `R^⊥` and `R'^⊥`.
Then the `Spinᶜ` structures of these plane fields are equivalent. -/
theorem nonempty_planeFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn
    (hR : Continuous fun x ↦ (⟨x, R x⟩ : TotalSpace F E)) (hR₁ : ∀ x, ‖R x‖ = 1)
    (hR' : Continuous fun x ↦ (⟨x, R' x⟩ : TotalSpace F E)) (hR'₁ : ∀ x, ‖R' x‖ = 1)
    (h : NonvanishingHomotopicOn F univ R R') :
    Nonempty ((planeFieldSpinCStructure s o hR hR₁ hF).Equiv
      (planeFieldSpinCStructure s o hR' hR'₁ hF)) := by
  rw [← vectorFieldSpinCStructure_eq_planeFieldSpinCStructure s o hR hR₁ hF
      fun x ↦ h.ne_zero_left (mem_univ x),
    ← vectorFieldSpinCStructure_eq_planeFieldSpinCStructure s o hR' hR'₁ hF
      fun x ↦ h.ne_zero_right (mem_univ x)]
  exact nonempty_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn s o _ _ _ _ hF h

end Cylinder

/-- **Vector fields homotopic over a subset have equivalent `Spinᶜ` structures over it.** Let `V`
and `W` be continuous nowhere vanishing sections of an oriented rank-three bundle over `X`,
homotopic through sections without zeros over `A ⊆ X`, and let `f : Y → X` be a continuous map
from a paracompact R₁ space with values in `A`, for instance the inclusion of a paracompact R₁
subspace `A`. Then the pullbacks along `f` of the `Spinᶜ` structures of `V` and `W` are
equivalent. -/
theorem nonempty_pullback_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn
    {Y : Type*} [TopologicalSpace Y] [R1Space Y] [ParacompactSpace Y] (f : C(Y, X)) {A : Set X}
    (hf : ∀ y, f y ∈ A) (h : NonvanishingHomotopicOn F A V W) :
    Nonempty (((vectorFieldSpinCStructure s o hV hV₀ hF).pullback f).Equiv
      ((vectorFieldSpinCStructure s o hW hW₀ hF).pullback f)) := by
  have hV' : Continuous fun y : Y ↦ (⟨y, V (f y)⟩ : TotalSpace F ((f : Y → X) *ᵖ E)) :=
    Pullback.continuous_section_comp hV f.continuous
  have hW' : Continuous fun y : Y ↦ (⟨y, W (f y)⟩ : TotalSpace F ((f : Y → X) *ᵖ E)) :=
    Pullback.continuous_section_comp hW f.continuous
  have h' := h.pullback f.continuous
  rw [show f ⁻¹' A = univ from eq_univ_of_forall hf] at h'
  obtain ⟨φ⟩ := nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF f hV hV₀ hV'
    (fun y ↦ hV₀ (f y)) fun _ ↦ rfl
  obtain ⟨ψ⟩ := nonempty_vectorFieldSpinCStructure_pullback_equiv s o hF f hW hW₀ hW'
    (fun y ↦ hW₀ (f y)) fun _ ↦ rfl
  obtain ⟨χ⟩ := nonempty_vectorFieldSpinCStructure_equiv_of_nonvanishingHomotopicOn (s.pullback f) o
    hV' (fun y ↦ hV₀ (f y)) hW' (fun y ↦ hW₀ (f y)) hF h'
  exact ⟨φ.symm.trans (χ.trans ψ)⟩

end OrthonormalFrameBundle

end TauCeti
