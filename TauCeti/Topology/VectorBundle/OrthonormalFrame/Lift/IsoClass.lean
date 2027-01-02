/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Orientation

/-!
# Isomorphism classes of lifts of the orthonormal frame bundle

Two lifts of the orthonormal frame bundle of a real vector bundle `E → X` along
`ρ : G →* GL(ℝⁿ)`, such as two Spin or two `Spinᶜ` structures, are identified when there is an
equivalence between them that respects the frames (`TauCeti.OrthonormalFrameLift.Equiv`). This file
defines the type of isomorphism classes, on which the cohomology of `X` acts by twisting, and the
orientation of the fibres of `E` induced by a class.

## Main definitions

* `TauCeti.OrthonormalFrameLift.IsoClass`: the isomorphism classes of lifts.
* `TauCeti.OrthonormalFrameLift.IsoClass.lift`: a function of lifts which is invariant under
  isomorphism, as a function of classes.
* `TauCeti.OrthonormalFrameLift.IsoClass.fiberOrientation`: the orientation of the fibres induced by
  a class, when the structure group acts by transformations of positive determinant.
* `TauCeti.OrthonormalFrameLift.IsoClass.pullback`: the pullback of a class along a continuous map.
* `TauCeti.OrthonormalFrameLift.IsoClass.map`: the transport of a class along fibrewise isometries.

## Main results

* `TauCeti.OrthonormalFrameLift.IsoClass.mk_eq_mk_iff`: two lifts have the same class exactly when
  they are isomorphic.
* `TauCeti.OrthonormalFrameLift.IsoClass.fiberOrientation_pullback`,
  `TauCeti.OrthonormalFrameLift.IsoClass.fiberOrientation_map`: the orientations induced by the
  pullback and by the transport of a class.
* `TauCeti.OrthonormalFrameLift.IsoClass.map_refl`, `TauCeti.OrthonormalFrameLift.IsoClass.map_map`:
  transport of classes is functorial in the fibrewise isometries.
-/

public section

noncomputable section

open Bundle

universe w

namespace TauCeti.OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}

variable (F E n G ρ) in
/-- Lifts of the orthonormal frame bundle are identified when there is an isomorphism between them
which respects the frames. -/
def isoSetoid : Setoid (OrthonormalFrameLift F E n G ρ) where
  r s t := Nonempty (s.Equiv t)
  iseqv := ⟨fun s ↦ ⟨.refl s⟩, fun ⟨φ⟩ ↦ ⟨φ.symm⟩, fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩⟩

variable (F E n G ρ) in
/-- The **isomorphism classes of lifts** along `ρ` of the orthonormal frame bundle of `E`. -/
def IsoClass := Quotient (isoSetoid F E n G ρ)

namespace IsoClass

/-- The isomorphism class of a lift. -/
def mk (s : OrthonormalFrameLift F E n G ρ) : IsoClass F E n G ρ := Quotient.mk _ s

/-- Every class is the class of a lift. -/
theorem mk_surjective :
    Function.Surjective (mk : OrthonormalFrameLift F E n G ρ → IsoClass F E n G ρ) :=
  Quotient.mk_surjective

/-- A property of classes holds for every class if it holds for the class of every lift. -/
@[elab_as_elim]
protected theorem ind {motive : IsoClass F E n G ρ → Prop} (mk : ∀ s, motive (mk s))
    (c : IsoClass F E n G ρ) : motive c :=
  Quotient.ind mk c

/-- Lifts have the same class exactly when they are isomorphic. -/
@[simp]
theorem mk_eq_mk_iff {s t : OrthonormalFrameLift F E n G ρ} :
    mk s = mk t ↔ Nonempty (s.Equiv t) :=
  Quotient.eq

/-- The function on classes given by a function of lifts that takes the same value on isomorphic
lifts. -/
protected def lift {α : Sort*} (f : OrthonormalFrameLift F E n G ρ → α)
    (hf : ∀ s t, Nonempty (s.Equiv t) → f s = f t) (c : IsoClass F E n G ρ) : α :=
  Quotient.lift f hf c

/-- The function on classes given by `f` takes the value `f s` on the class of `s`. -/
@[simp]
theorem lift_mk {α : Sort*} (f : OrthonormalFrameLift F E n G ρ → α)
    (hf : ∀ s t, Nonempty (s.Equiv t) → f s = f t) (s : OrthonormalFrameLift F E n G ρ) :
    IsoClass.lift f hf (mk s) = f s :=
  (rfl)

/-- The orientation of the fibres of `E` induced by a class of lifts and an orientation of `ℝⁿ`,
when the structure group acts by transformations of positive determinant. -/
def fiberOrientation (c : IsoClass F E n G ρ) (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    Orientation ℝ (E x) (Fin n) :=
  c.lift (fun s ↦ s.fiberOrientation o x)
    fun _ _ h ↦ h.elim fun φ ↦ (φ.fiberOrientation_eq hρ o x).symm

/-- The orientation induced by the class of `s` is the one induced by `s`. -/
@[simp]
theorem fiberOrientation_mk (s : OrthonormalFrameLift F E n G ρ)
    (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) :
    (mk s).fiberOrientation hρ o = s.fiberOrientation o :=
  funext fun _ ↦ lift_mk _ _ s

/-- Reversing the model orientation reverses the orientation induced by a class. -/
@[simp]
theorem fiberOrientation_neg (c : IsoClass F E n G ρ)
    (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    c.fiberOrientation hρ (-o) x = -c.fiberOrientation hρ o x := by
  obtain ⟨s, rfl⟩ := mk_surjective c
  simp

section Pullback

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

/-- The **pullback of a class of lifts** along a continuous map `f : Y → X`, the class of the
pullbacks of its members (`TauCeti.OrthonormalFrameLift.pullback`). -/
def pullback (c : IsoClass F E n G ρ) (f : K) : IsoClass F ((f : Y → X) *ᵖ E) n G ρ :=
  c.lift (fun s ↦ mk (s.pullback f)) fun _ _ ⟨φ⟩ ↦ mk_eq_mk_iff.2 ⟨φ.pullback f⟩

/-- The pullback of the class of `s` is the class of the pullback of `s`. -/
@[simp]
theorem pullback_mk (s : OrthonormalFrameLift F E n G ρ) (f : K) :
    (mk s).pullback f = mk (s.pullback f) :=
  lift_mk _ _ s

/-- The orientation induced by the pullback of a class along `f` is, over `y`, the one induced by
the class over `f y`. -/
@[simp]
theorem fiberOrientation_pullback (c : IsoClass F E n G ρ)
    (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ)) (f : K)
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (y : Y) :
    (c.pullback f).fiberOrientation hρ o y = c.fiberOrientation hρ o (f y) := by
  obtain ⟨s, rfl⟩ := mk_surjective c
  rw [pullback_mk, fiberOrientation_mk, fiberOrientation_mk]
  exact s.fiberOrientation_pullback hρ f o y

end Pullback

section Map

variable {E₁ E₂ : X → Type w} [TopologicalSpace (TotalSpace F E₁)]
  [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
  {F' : Type*} [TopologicalSpace (TotalSpace F' E₂)]
  [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  {F'' : Type*} {E₃ : X → Type w} [TopologicalSpace (TotalSpace F'' E₃)]
  [∀ x, NormedAddCommGroup (E₃ x)] [∀ x, InnerProductSpace ℝ (E₃ x)]

/-- The **transport of a class of lifts** along fibrewise isometries `Φ x : E₁ x ≃ₗᵢ[ℝ] E₂ x`
forming a continuous map of total spaces, the class of the transports of its members
(`TauCeti.OrthonormalFrameLift.map`). -/
def map (c : IsoClass F E₁ n G ρ) (Φ : ∀ x, E₁ x ≃ₗᵢ[ℝ] E₂ x)
    (hΦ : Continuous fun v : TotalSpace F E₁ ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E₂)) :
    IsoClass F' E₂ n G ρ :=
  c.lift (fun s ↦ mk (s.map Φ hΦ)) fun _ _ ⟨φ⟩ ↦ mk_eq_mk_iff.2 ⟨φ.map Φ hΦ⟩

/-- The transport of the class of `s` is the class of the transport of `s`. -/
@[simp]
theorem map_mk (s : OrthonormalFrameLift F E₁ n G ρ) (Φ : ∀ x, E₁ x ≃ₗᵢ[ℝ] E₂ x)
    (hΦ : Continuous fun v : TotalSpace F E₁ ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E₂)) :
    (mk s).map Φ hΦ = mk (s.map Φ hΦ) :=
  lift_mk _ _ s

/-- Transport of classes along the identity isometries is the identity. -/
@[simp]
theorem map_refl (c : IsoClass F E₁ n G ρ) :
    c.map (fun x ↦ LinearIsometryEquiv.refl ℝ (E₁ x)) continuous_id = c := by
  obtain ⟨s, rfl⟩ := mk_surjective c
  exact (map_mk s _ _).trans (congrArg mk s.map_refl)

/-- Successive transports of a class compose as the families of isometries do. -/
@[simp]
theorem map_map (c : IsoClass F E₁ n G ρ) {Φ : ∀ x, E₁ x ≃ₗᵢ[ℝ] E₂ x}
    (hΦ : Continuous fun v : TotalSpace F E₁ ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E₂))
    {Ψ : ∀ x, E₂ x ≃ₗᵢ[ℝ] E₃ x}
    (hΨ : Continuous fun v : TotalSpace F' E₂ ↦ (⟨v.proj, Ψ v.proj v.snd⟩ : TotalSpace F'' E₃)) :
    (c.map Φ hΦ).map Ψ hΨ = c.map (fun x ↦ (Φ x).trans (Ψ x)) (hΨ.comp hΦ) := by
  obtain ⟨s, rfl⟩ := mk_surjective c
  rw [map_mk, map_mk, OrthonormalFrameLift.map_map]
  exact (map_mk s _ _).symm

/-- The orientation induced by the transport of a class along fibrewise isometries `Φ` is the
transport along `Φ` of the orientation induced by the class. -/
@[simp]
theorem fiberOrientation_map (c : IsoClass F E₁ n G ρ)
    (hρ : ∀ g, 0 < (LinearEquiv.det (ρ g) : ℝ)) {Φ : ∀ x, E₁ x ≃ₗᵢ[ℝ] E₂ x}
    (hΦ : Continuous fun v : TotalSpace F E₁ ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E₂))
    (o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n)) (x : X) :
    (c.map Φ hΦ).fiberOrientation hρ o x =
      Orientation.map (Fin n) (Φ x).toLinearEquiv (c.fiberOrientation hρ o x) := by
  obtain ⟨s, rfl⟩ := mk_surjective c
  rw [map_mk, fiberOrientation_mk, fiberOrientation_mk]
  exact s.fiberOrientation_map hρ hΦ o x

end Map

end IsoClass

end TauCeti.OrthonormalFrameLift
