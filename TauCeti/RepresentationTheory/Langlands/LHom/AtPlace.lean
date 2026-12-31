/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.ConjClass
public import TauCeti.RepresentationTheory.Langlands.LHom.Descend

/-!
# The restriction of an L-homomorphism to an unramified place

Let `W` act on two affine groups `G₁` and `G₂` over a topological ring `E`, for example the Weil
group of a number field on the dual groups of two reductive groups. Let `ι : W' → W` be a continuous
homomorphism and `I` a normal subgroup of `W'`, for example the local Weil map at a finite place `v`
and the inertia group at `v`. If `I` acts trivially on `G₁` and `G₂`, then `W' ⧸ I` acts on them.

An L-homomorphism `φ = (f, a)` over `W` with `a(ι(w)) = 1` for all `w ∈ I` is *unramified at `v`*.
It induces an L-homomorphism over `W' ⧸ I` and hence a map from the `G₁(E)`-conjugacy classes of
`G₁(E) ⋊ (W' ⧸ I)` to the `G₂(E)`-conjugacy classes of `G₂(E) ⋊ (W' ⧸ I)`, which lies over
`W' ⧸ I`. In particular it maps classes over Frobenius to classes over Frobenius. In the principle
of functoriality this map carries the spherical parameter at `v` of an automorphic representation
to the parameter at `v` of its lift.

The map depends only on the equivalence class of `φ`. If `ι` is replaced by its conjugate by
`u ∈ W`, then the action of `u` identifies the classes for the two maps, and this identification is
compatible with the maps induced by `φ`.

## Main definitions

* `TauCeti.Langlands.LGroup.unramifiedAction`: the action of `W' ⧸ I`.
* `TauCeti.Langlands.LGroup.unramifiedConjClass`: the classes over `W' ⧸ I` for two conjugate
  homomorphisms `W' → W` correspond.
* `TauCeti.Langlands.LGroup.unramifiedComapClass`: the classes over `W' ⧸ I` for the pull-back of an
  action along a homomorphism `W → Q`.
* `TauCeti.Langlands.LHom.atPlace`: the L-homomorphism over `W' ⧸ I` induced by `φ`.

## Main results

* `TauCeti.Langlands.LHom.atPlace_id`, `TauCeti.Langlands.LHom.atPlace_comp`,
  `TauCeti.Langlands.LHom.mapConjClass_atPlace_smul`: identities, composites and conjugates.
* `TauCeti.Langlands.LHom.mapConjClass_atPlace_unramifiedConjClass`: independence of `ι` in its
  conjugacy class.
* `TauCeti.Langlands.LHom.map_mapConjClass_atPlace`: if `ι` is trivial on `I`, then the map on
  classes over `W' ⧸ I` is compatible with the map on classes over `W`. If `W` is the Galois group
  of a finite extension that is unramified at `v`, this computes the restriction to `v` of an
  L-homomorphism of Galois forms.
* `TauCeti.Langlands.LHom.IsAdmissible.atPlace`: the restriction of an admissible L-homomorphism is
  admissible, so it preserves semisimple classes.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§8 and 15.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands

universe u

namespace LGroup

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {W W' : Type*} [Group W]
  [Group W'] (σ : W →* Aut H) (ι ι' : W' →* W) (I : Subgroup W') [I.Normal]

/-- **The action at an unramified place.** If the normal subgroup `I` of `W'` acts trivially on `G`
through `ι : W' → W`, this is the action of `W' ⧸ I` on `G`. -/
def unramifiedAction (h : I ≤ (σ.comp ι).ker) : W' ⧸ I →* Aut H :=
  QuotientGroup.lift I (σ.comp ι) h

@[simp]
theorem unramifiedAction_mk (h : I ≤ (σ.comp ι).ker) (w : W') :
    unramifiedAction σ ι I h w = σ (ι w) :=
  QuotientGroup.lift_mk ..

/-- The action at a place that the trivial action of `W` induces is trivial. -/
@[simp]
theorem unramifiedAction_one (h : I ≤ ((1 : W →* Aut H).comp ι).ker) :
    unramifiedAction 1 ι I h = 1 :=
  QuotientGroup.monoidHom_ext _ <| MonoidHom.ext fun w ↦ by simp

@[simp]
theorem pointsAction_unramifiedAction_mk (h : I ≤ (σ.comp ι).ker) (K : Type*) [CommRing K]
    [Algebra k K] (w : W') :
    pointsAction (unramifiedAction σ ι I h) K w = pointsAction σ K (ι w) :=
  pointsAction_congr (unramifiedAction_mk σ ι I h w) K

instance [Finite σ.range] (h : I ≤ (σ.comp ι).ker) : Finite (unramifiedAction σ ι I h).range :=
  Finite.Set.subset (σ.range : Set (Aut H)) <| by
    rintro _ ⟨q, rfl⟩
    induction q using QuotientGroup.induction_on with | H w => simp

variable {σ ι ι' I} {u : W}

omit [I.Normal] in
/-- Conjugate homomorphisms `W' → W` have the same normal subgroups that act trivially. -/
theorem le_ker_comp_of_conj (hι : ∀ w, ι' w = u * ι w * u⁻¹) (h : I ≤ (σ.comp ι).ker) :
    I ≤ (σ.comp ι').ker := fun w hw ↦ by
  have hw' : σ (ι w) = 1 := h hw
  simp [MonoidHom.mem_ker, hι, hw']

variable (hι : ∀ w, ι' w = u * ι w * u⁻¹) (h : I ≤ (σ.comp ι).ker) (h' : I ≤ (σ.comp ι').ker)
  (K : Type*) [CommRing K] [Algebra k K]

/-- **Change of the homomorphism in its conjugacy class.** If `ι'` is the conjugate of `ι` by `u`,
then the class of `(g, q)` for `ι` corresponds to the class of `(u(g), q)` for `ι'`. For local Weil
maps this transports the identification of the local dual group with the global one. -/
def unramifiedConjClass :
    ConjClass (unramifiedAction σ ι I h) K ≃ ConjClass (unramifiedAction σ ι' I h') K :=
  ConjClass.congr (σ u).asIso (.refl _) (fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w =>
    rw [MulEquiv.refl_apply, unramifiedAction_mk, unramifiedAction_mk, hι]
    simp) K

@[simp]
theorem unramifiedConjClass_mk (x : LGroup (unramifiedAction σ ι I h) K) :
    unramifiedConjClass hι h h' K (.mk x) = .mk ⟨pointsAction σ K u x.left, x.right⟩ := by
  rw [unramifiedConjClass, ConjClass.congr_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp [pointsAction_apply]) (by simp))

/-- The identification of classes for conjugate homomorphisms lies over `W' ⧸ I`. -/
@[simp]
theorem right_unramifiedConjClass (c : ConjClass (unramifiedAction σ ι I h) K) :
    (unramifiedConjClass hι h h' K c).right = c.right := by
  simp [unramifiedConjClass]

section Comap

variable {Q : Type*} [Group Q] {σ : Q →* Aut H} {κ : W →* Q} {ι' : W' →* Q}
  (hι : ∀ w, ι' w = κ (ι w)) (h : I ≤ (σ.comp ι').ker) (h' : I ≤ ((σ.comp κ).comp ι).ker)

/-- **Local classes and pull-back.** The classes at a place for the pull-back of an action of `Q`
along `κ : W → Q` and for `ι : W' → W` are the classes for the action of `Q` and `ι' = κ ∘ ι`. -/
def unramifiedComapClass :
    ConjClass (unramifiedAction σ ι' I h) K ≃
      ConjClass (unramifiedAction (σ.comp κ) ι I h') K :=
  ConjClass.congr (.refl H) (.refl _) (fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w => simp [hι]) K

@[simp]
theorem unramifiedComapClass_mk (x : LGroup (unramifiedAction σ ι' I h) K) :
    unramifiedComapClass K hι h h' (.mk x) = .mk ⟨x.left, x.right⟩ := by
  rw [unramifiedComapClass, ConjClass.congr_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

/-- The identification of classes for a pull-back lies over `W' ⧸ I`. -/
@[simp]
theorem right_unramifiedComapClass (c : ConjClass (unramifiedAction σ ι' I h) K) :
    (unramifiedComapClass K hι h h' c).right = c.right := by
  simp [unramifiedComapClass]

end Comap

end LGroup

namespace LHom

section CommRing

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B C : _root_.CommHopfAlgCat.{u} E}
  {W W' : Type*} [Group W] [TopologicalSpace W] [Group W'] [TopologicalSpace W']
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C} {ι ι' : W' →ₜ* W} {I : Subgroup W'} [I.Normal]
  (hσ : I ≤ (σ.comp (ι : W' →* W)).ker) (hτ : I ≤ (τ.comp (ι : W' →* W)).ker)
  (hυ : I ≤ (υ.comp (ι : W' →* W)).ker)

open LGroup (unramifiedAction unramifiedConjClass unramifiedComapClass)

/-- **The restriction of an L-homomorphism to an unramified place.** Let the normal subgroup `I` of
`W'` act trivially on the source and the target through `ι : W' → W`, and let the pull-back of `φ`
along `ι` have a cocycle that is trivial on `I`. This is the L-homomorphism over `W' ⧸ I` that `φ`
induces. -/
def atPlace (φ : LHom σ τ) (h : I ≤ (φ.comap ι).cocycle.ker) :
    LHom (unramifiedAction σ (ι : W' →* W) I hσ) (unramifiedAction τ (ι : W' →* W) I hτ) :=
  (φ.comap ι).descend (fun w ↦ by simp) (fun w ↦ by simp) h

variable (φ : LHom σ τ) (h : I ≤ (φ.comap ι).cocycle.ker)

@[simp]
theorem atPlace_hom : (φ.atPlace hσ hτ h).hom = φ.hom := by
  rw [atPlace, descend_hom, comap_hom]

@[simp]
theorem atPlace_cocycle_mk (w : W') : (φ.atPlace hσ hτ h).cocycle w = φ.cocycle (ι w) := by
  rw [atPlace, descend_cocycle_mk, comap_cocycle_apply]

omit [I.Normal] in
/-- The identity is unramified at every place. -/
theorem le_ker_cocycle_comap_id : I ≤ ((LHom.id σ).comap ι).cocycle.ker := by
  simp

/-- The restriction of the identity is the identity. -/
@[simp]
theorem atPlace_id (h : I ≤ ((LHom.id σ).comap ι).cocycle.ker) :
    (LHom.id σ).atPlace hσ hσ h = LHom.id (unramifiedAction σ (ι : W' →* W) I hσ) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w => simp

section Semiring

variable [IsTopologicalSemiring E]

omit [I.Normal] in
/-- A composite of L-homomorphisms that are unramified at a place is unramified there. -/
theorem le_ker_cocycle_comap_comp {ψ : LHom τ υ} {φ : LHom σ τ}
    (hψ : I ≤ (ψ.comap ι).cocycle.ker) (hφ : I ≤ (φ.comap ι).cocycle.ker) :
    I ≤ ((ψ.comp φ).comap ι).cocycle.ker := by
  rw [comp_comap]
  exact le_ker_cocycle_comp hψ hφ

/-- **The restriction of a composite** is the composite of the restrictions. -/
theorem atPlace_comp (ψ : LHom τ υ) (hψ : I ≤ (ψ.comap ι).cocycle.ker) :
    (ψ.comp φ).atPlace hσ hυ (le_ker_cocycle_comap_comp hψ h) =
      (ψ.atPlace hτ hυ hψ).comp (φ.atPlace hσ hτ h) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w => simp

/-- **The value of the restriction** at `(g, w I)` is given by the value of `φ` at `(g, ι(w))`. -/
theorem pointHom_atPlace_mk (g : WithConv (A →ₐ[E] E)) (w : W') :
    (φ.atPlace hσ hτ h).pointHom ⟨g, w⟩ = ⟨(φ.pointHom ⟨g, ι w⟩).left, w⟩ := by
  rw [pointHom_apply, atPlace_hom, atPlace_cocycle_mk, pointHom_left]

omit [I.Normal] in
/-- If `I` acts trivially on the target, then a conjugate of `φ` is unramified at the place exactly
when `φ` is. -/
theorem le_ker_cocycle_comap_smul_iff [SeparatelyContinuousMul (LGroup τ E)]
    (hτ : I ≤ (τ.comp (ι : W' →* W)).ker) (g : WithConv (B →ₐ[E] E)) :
    I ≤ ((g • φ).comap ι).cocycle.ker ↔ I ≤ (φ.comap ι).cocycle.ker := by
  refine forall₂_congr fun w hw ↦ ?_
  have hw' : pointsAction τ E (ι w) = 1 := ker_le_ker_pointsAction τ E (hτ hw)
  simp [CrossedCocycle.mem_ker, hw']

omit [I.Normal] [IsTopologicalSemiring E] in
/-- If `I` acts trivially on the target and `φ` is unramified at the place for `ι`, then it is
unramified for the conjugates of `ι`. -/
theorem le_ker_cocycle_comap_of_conj (hτ : I ≤ (τ.comp (ι : W' →* W)).ker) {u : W}
    (hι : ∀ w, ι' w = u * ι w * u⁻¹) (h : I ≤ (φ.comap ι).cocycle.ker) :
    I ≤ (φ.comap ι').cocycle.ker := fun w hw ↦ by
  have ha : φ.cocycle (ι w) = 1 := by simpa using CrossedCocycle.mem_ker.1 (h hw)
  have hw' : pointsAction τ E (ι w) = 1 := ker_le_ker_pointsAction τ E (hτ hw)
  simp [CrossedCocycle.mem_ker, hι, CrossedCocycle.apply_mul, CrossedCocycle.apply_inv, ha, hw']

/-- **The map on classes at a place depends only on the equivalence class** of the L-homomorphism.
-/
theorem mapConjClass_atPlace_smul [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) (hg : I ≤ ((g • φ).comap ι).cocycle.ker) :
    ((g • φ).atPlace hσ hτ hg).mapConjClass = (φ.atPlace hσ hτ h).mapConjClass := by
  funext c
  induction c using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  induction q using QuotientGroup.induction_on with | H w =>
  rw [mapConjClass_mk, mapConjClass_mk, InlConjClasses.mk_eq_mk_iff]
  refine ⟨g, ?_⟩
  rw [pointHom_atPlace_mk, pointHom_atPlace_mk, pointHom_smul_apply]
  exact SemidirectProduct.ext (by simp) (by simp)

/-- **The map on classes at a place does not depend on the choice of `ι` in its conjugacy class.**
-/
theorem mapConjClass_atPlace_unramifiedConjClass {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹)
    (hσ' : I ≤ (σ.comp (ι' : W' →* W)).ker) (hτ' : I ≤ (τ.comp (ι' : W' →* W)).ker)
    (h' : I ≤ (φ.comap ι').cocycle.ker)
    (c : LGroup.ConjClass (unramifiedAction σ (ι : W' →* W) I hσ) E) :
    (φ.atPlace hσ' hτ' h').mapConjClass
        (unramifiedConjClass (ι := (ι : W' →* W)) hι hσ hσ' E c) =
      unramifiedConjClass (ι := (ι : W' →* W)) hι hτ hτ' E
        ((φ.atPlace hσ hτ h).mapConjClass c) := by
  induction c using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  induction q using QuotientGroup.induction_on with | H w =>
  rw [LGroup.unramifiedConjClass_mk, mapConjClass_mk, mapConjClass_mk,
    LGroup.unramifiedConjClass_mk, InlConjClasses.mk_eq_mk_iff]
  refine ⟨φ.cocycle u, ?_⟩
  -- Over `W`, the element `(u(a), ι'(w))` is the conjugate of `(a, ι(w))` by `u`.
  have hx : (⟨pointsAction σ E u a, ι' w⟩ : LGroup σ E) = inr u * ⟨a, ι w⟩ * (inr u)⁻¹ :=
    SemidirectProduct.ext (by simp) (by simp [hι])
  rw [pointHom_atPlace_mk, pointHom_atPlace_mk, hx, map_mul, map_mul, map_inv, pointHom_inr]
  exact SemidirectProduct.ext (by simp [hι]) (by simp)

/-- **The map on classes at a place and pull-back.** Let `φ` be an L-homomorphism over `Q`. The
restriction to a place of its pull-back along `κ : W → Q` induces the same map on classes as the
restriction of `φ` for the homomorphism `ι' = κ ∘ ι`. For the homomorphism `κ` from the Weil group
to the Galois group this compares the Weil form with the Galois form. -/
theorem mapConjClass_atPlace_comap {Q : Type*} [Group Q] [TopologicalSpace Q] {σ : Q →* Aut A}
    {τ : Q →* Aut B} (φ : LHom σ τ) {κ : W →ₜ* Q} {ι' : W' →ₜ* Q} (hι : ∀ w, ι' w = κ (ι w))
    (hσ : I ≤ (σ.comp (ι' : W' →* Q)).ker) (hτ : I ≤ (τ.comp (ι' : W' →* Q)).ker)
    (hσ' : I ≤ ((σ.comp (κ : W →* Q)).comp (ι : W' →* W)).ker)
    (hτ' : I ≤ ((τ.comp (κ : W →* Q)).comp (ι : W' →* W)).ker)
    (h : I ≤ (φ.comap ι').cocycle.ker) (h' : I ≤ ((φ.comap κ).comap ι).cocycle.ker)
    (c : LGroup.ConjClass (unramifiedAction σ (ι' : W' →* Q) I hσ) E) :
    ((φ.comap κ).atPlace hσ' hτ' h').mapConjClass
        (unramifiedComapClass (κ := (κ : W →* Q)) E hι hσ hσ' c) =
      unramifiedComapClass (κ := (κ : W →* Q)) E hι hτ hτ'
        ((φ.atPlace hσ hτ h).mapConjClass c) := by
  induction c using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  induction q using QuotientGroup.induction_on with | H w =>
  rw [LGroup.unramifiedComapClass_mk, mapConjClass_mk, mapConjClass_mk,
    LGroup.unramifiedComapClass_mk, pointHom_atPlace_mk, pointHom_atPlace_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp [hι]) (by simp))

omit [I.Normal] [IsTopologicalSemiring E] in
/-- If `ι` is trivial on `I`, then every L-homomorphism is unramified at the place. For the Galois
group `W` of a finite extension this holds at the places that are unramified in the extension. -/
theorem le_ker_cocycle_comap_of_le_ker (hI : I ≤ (ι : W' →* W).ker) :
    I ≤ (φ.comap ι).cocycle.ker := fun w hw ↦ by
  have hw' : ι w = 1 := hI hw
  rw [CrossedCocycle.mem_ker, comap_cocycle_apply, hw', CrossedCocycle.apply_one]

/-- **The restriction to a place at finite level.** If `ι` is trivial on `I`, then it induces a
homomorphism `W' ⧸ I → W`, and the map on classes over `W' ⧸ I` is compatible with the map on
classes over `W`. For the Galois group `W` of a finite extension that is unramified at a place, this
computes the map on classes over Frobenius from the finite form of the L-homomorphism. -/
theorem map_mapConjClass_atPlace (hI : I ≤ (ι : W' →* W).ker)
    (c : LGroup.ConjClass (unramifiedAction σ (ι : W' →* W) I hσ) E) :
    InlConjClasses.map (LGroup.map (σ' := τ) (𝟙 B) (QuotientGroup.lift I (ι : W' →* W) hI)
        (fun q ↦ by induction q using QuotientGroup.induction_on with | H w => simp) E)
        (fun _ ↦ by simp) ((φ.atPlace hσ hτ h).mapConjClass c) =
      φ.mapConjClass (InlConjClasses.map
        (LGroup.map (σ' := σ) (𝟙 A) (QuotientGroup.lift I (ι : W' →* W) hI)
          (fun q ↦ by induction q using QuotientGroup.induction_on with | H w => simp) E)
        (fun _ ↦ by simp) c) := by
  induction c using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  induction q using QuotientGroup.induction_on with | H w =>
  rw [mapConjClass_mk, InlConjClasses.map_mk, InlConjClasses.map_mk, mapConjClass_mk,
    pointHom_atPlace_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp) (by simp))

end Semiring

end CommRing

section Field

variable {E : Type u} [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalSemiring E]
  {A B : _root_.CommHopfAlgCat.{u} E} {W W' : Type*} [Group W] [TopologicalSpace W] [Group W']
  [TopologicalSpace W'] {σ : W →* Aut A} {τ : W →* Aut B} [Finite τ.range] {ι : W' →ₜ* W}
  {I : Subgroup W'} [I.Normal] (hσ : I ≤ (σ.comp (ι : W' →* W)).ker)
  (hτ : I ≤ (τ.comp (ι : W' →* W)).ker) {φ : LHom σ τ}

/-- **The restriction of an admissible L-homomorphism is admissible.** So it maps semisimple classes
to semisimple classes (`TauCeti.Langlands.LHom.IsAdmissible.isSemisimple_mapConjClass`). -/
theorem IsAdmissible.atPlace (hφ : φ.IsAdmissible) (h : I ≤ (φ.comap ι).cocycle.ker) :
    (φ.atPlace hσ hτ h).IsAdmissible := by
  rw [LHom.atPlace, isAdmissible_descend_iff]
  exact hφ.comap

end Field

end LHom

end TauCeti.Langlands
