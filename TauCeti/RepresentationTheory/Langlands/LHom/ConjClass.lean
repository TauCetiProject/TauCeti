/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
public import TauCeti.RepresentationTheory.Langlands.LHom.BaseChange

/-!
# L-homomorphisms and conjugacy classes

Let `(f, a)` be an L-homomorphism from `G₁(E) ⋊ W` to `G₂(E) ⋊ W`. Its point homomorphism
`(g, w) ↦ (f(g) a(w), w)` maps `G₁(E)` to `G₂(E)`, so it induces a map from the `G₁(E)`-conjugacy
classes of the source to the `G₂(E)`-conjugacy classes of the target. The map preserves the
component in `W`, and equivalent L-homomorphisms induce the same map. An admissible L-homomorphism
maps semisimple classes to semisimple classes, and this characterizes admissible L-homomorphisms.

This is the map that appears in Langlands' principle of functoriality. For dual groups, the
parameters of the spherical components of an automorphic representation are semisimple classes in
local L-groups, and functoriality predicts a second automorphic representation whose parameters are
almost everywhere the images of these classes.

## Main definitions

* `TauCeti.Langlands.LHom.mapConjClass`: the map on conjugacy classes induced by an L-homomorphism.

## Main results

* `TauCeti.Langlands.LHom.mapConjClass_id` and `TauCeti.Langlands.LHom.mapConjClass_comp`:
  functoriality.
* `TauCeti.Langlands.LHom.mapConjClass_smul`: equivalent L-homomorphisms induce the same map.
* `TauCeti.Langlands.LHom.map_mapConjClass_comap` and
  `TauCeti.Langlands.LHom.mapConjClass_baseChange`: compatibility with pull-back along `W' → W` and
  with base change.
* `TauCeti.Langlands.LHom.IsAdmissible.isSemisimple_mapConjClass`: admissible L-homomorphisms
  preserve semisimple classes.
* `TauCeti.Langlands.LHom.isAdmissible_iff_forall_isSemisimple_mapConjClass`: this property
  characterizes them.

## References

* A. Borel, *Automorphic L-functions*, §15.1.
* J. Arthur, *The principle of functoriality*, §4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

section CommRing

variable {E : Type u} [CommRing E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B C : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C}

/-- **The map on conjugacy classes** induced by an L-homomorphism `(f, a)`. The class of `(g, w)`
goes to the class of `(f(g) a(w), w)`. -/
def mapConjClass (φ : LHom σ τ) : LGroup.ConjClass σ E → LGroup.ConjClass τ E :=
  InlConjClasses.map (φ.pointHom : LGroup σ E →* LGroup τ E) fun _ ↦ by simp

@[simp]
theorem mapConjClass_mk (φ : LHom σ τ) (x : LGroup σ E) :
    φ.mapConjClass (.mk x) = .mk (φ.pointHom x) :=
  InlConjClasses.map_mk ..

/-- The map on conjugacy classes lies over `W`. For example, it maps classes over a Frobenius
element to classes over the same element. -/
@[simp]
theorem right_mapConjClass (φ : LHom σ τ) (c : LGroup.ConjClass σ E) :
    (φ.mapConjClass c).right = c.right :=
  InlConjClasses.right_map _ (g := .id W) (fun x ↦ φ.pointHom_right x) c

/-- The identity induces the identity on conjugacy classes. -/
@[simp]
theorem mapConjClass_id : (LHom.id σ).mapConjClass = id :=
  funext fun c ↦ by induction c using InlConjClasses.ind with | h x => simp

/-- **The map on conjugacy classes of a composite** is the composite of the maps on conjugacy
classes. -/
@[simp]
theorem mapConjClass_comp (ψ : LHom τ υ) (φ : LHom σ τ) :
    (ψ.comp φ).mapConjClass = ψ.mapConjClass ∘ φ.mapConjClass :=
  funext fun c ↦ by induction c using InlConjClasses.ind with | h x => simp

/-- **Equivalent L-homomorphisms induce the same map on conjugacy classes.** -/
@[simp]
theorem mapConjClass_smul [SeparatelyContinuousMul (LGroup τ E)] (g : WithConv (B →ₐ[E] E))
    (φ : LHom σ τ) : (g • φ).mapConjClass = φ.mapConjClass :=
  InlConjClasses.map_eq_map_of_forall_conj _ _ (φ.pointHom_smul_apply g)

/-- An equivariant homomorphism of affine groups induces the same map on conjugacy classes as an
L-homomorphism and as a homomorphism of affine groups. -/
@[simp]
theorem mapConjClass_ofEquivariant (f : B ⟶ A)
    (hf : ∀ w, (τ w).asIso.hom ≫ f = f ≫ (σ w).asIso.hom) :
    (ofEquivariant f hf).mapConjClass =
      InlConjClasses.map (LGroup.map f (.id W) hf E) (fun _ ↦ by simp) :=
  funext fun c ↦ by
    induction c using InlConjClasses.ind with
    | h x => rw [mapConjClass_mk, InlConjClasses.map_mk, pointHom_ofEquivariant_apply]

/-- The L-homomorphism `(1, a)` of a crossed cocycle `a` maps every class over `w` to the class of
`(a(w), w)`. -/
@[simp]
theorem mapConjClass_ofCocycle (a : CrossedCocycle (pointsAction τ E)) (ha : Continuous a)
    (c : LGroup.ConjClass σ E) :
    (ofCocycle σ a ha).mapConjClass c = .mk ⟨a c.right, c.right⟩ := by
  induction c using InlConjClasses.ind with
  | h x => rw [mapConjClass_mk, pointHom_ofCocycle_apply, InlConjClasses.right_mk]

/-- **Compatibility with pull-back.** The map on conjugacy classes of the pull-back of `φ` along
`ι : W' → W` is compatible with that of `φ`. For a local Weil map this compares the local L-groups
with the global ones. -/
@[simp]
theorem map_mapConjClass_comap {W' : Type*} [Group W'] [TopologicalSpace W'] (φ : LHom σ τ)
    (ι : W' →ₜ* W) (c : LGroup.ConjClass (σ.comp (ι : W' →* W)) E) :
    InlConjClasses.map (LGroup.map (σ' := τ) (𝟙 B) (ι : W' →* W) (fun _ ↦ by simp) E)
        (fun _ ↦ by simp) ((φ.comap ι).mapConjClass c) =
      φ.mapConjClass (InlConjClasses.map
        (LGroup.map (σ' := σ) (𝟙 A) (ι : W' →* W) (fun _ ↦ by simp) E) (fun _ ↦ by simp) c) := by
  induction c using InlConjClasses.ind with
  | h x =>
    rw [mapConjClass_mk, InlConjClasses.map_mk, InlConjClasses.map_mk, mapConjClass_mk,
      map_pointHom_comap_apply]

/-- **Compatibility with base change.** The map on conjugacy classes of the base change of `φ`
extends that of `φ`. -/
@[simp]
theorem mapConjClass_baseChange (E' : Type u) [CommRing E'] [TopologicalSpace E'] [Algebra E E']
    [ContinuousSMul E E'] [IsTopologicalSemiring E'] (φ : LHom σ τ) (c : LGroup.ConjClass σ E) :
    (φ.baseChange E').mapConjClass
        (InlConjClasses.map (LGroup.baseChange σ E')
          (fun _ ↦ by rw [LGroup.baseChange_right, right_inl]) c) =
      InlConjClasses.map (LGroup.baseChange τ E')
        (fun _ ↦ by rw [LGroup.baseChange_right, right_inl]) (φ.mapConjClass c) := by
  induction c using InlConjClasses.ind with
  | h x =>
    rw [mapConjClass_mk, InlConjClasses.map_mk, InlConjClasses.map_mk, mapConjClass_mk,
      pointHom_baseChange_apply]

end CommRing

section Field

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : W →* Aut B} [Finite σ.range] [Finite τ.range]

/-- An L-homomorphism over a perfect field maps a semisimple class over `w` to a semisimple class if
its value at `w` is semisimple. -/
theorem isSemisimple_mapConjClass [PerfectField E] (φ : LHom σ τ) {c : LGroup.ConjClass σ E}
    (hφ : LGroup.IsSemisimple (φ.pointHom (inr c.right))) (hc : c.IsSemisimple) :
    (φ.mapConjClass c).IsSemisimple := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.right_mk] at hφ
  rw [mapConjClass_mk, LGroup.ConjClass.isSemisimple_mk]
  exact φ.isSemisimple_pointHom hφ (LGroup.ConjClass.isSemisimple_mk.mp hc)

variable [CharZero E]

/-- **Admissible L-homomorphisms map semisimple conjugacy classes to semisimple conjugacy
classes.** -/
theorem IsAdmissible.isSemisimple_mapConjClass {φ : LHom σ τ} (hφ : φ.IsAdmissible)
    {c : LGroup.ConjClass σ E} (hc : c.IsSemisimple) : (φ.mapConjClass c).IsSemisimple :=
  φ.isSemisimple_mapConjClass (hφ.isSemisimple_pointHom_inr c.right) hc

/-- An L-homomorphism is admissible exactly when it maps semisimple conjugacy classes to semisimple
conjugacy classes. -/
theorem isAdmissible_iff_forall_isSemisimple_mapConjClass {φ : LHom σ τ} :
    φ.IsAdmissible ↔
      ∀ c : LGroup.ConjClass σ E, c.IsSemisimple → (φ.mapConjClass c).IsSemisimple :=
  isAdmissible_iff_forall_isSemisimple.trans <| by
    simp [InlConjClasses.mk_surjective.forall]

end Field

end TauCeti.Langlands.LHom
