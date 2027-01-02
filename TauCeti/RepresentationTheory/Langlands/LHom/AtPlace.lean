/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.AtPlace
public import TauCeti.RepresentationTheory.Langlands.LHom.Congr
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
compatible with the maps induced by `φ`. If `G₁` and `G₂` are replaced by isomorphic groups with the
corresponding actions of `W`, then the identification of the classes is also compatible with these
maps.

## Main definitions

* `TauCeti.Langlands.LHom.atPlace`: the L-homomorphism over `W' ⧸ I` induced by `φ`.

## Main results

* `TauCeti.Langlands.LHom.atPlace_id`, `TauCeti.Langlands.LHom.atPlace_comp`,
  `TauCeti.Langlands.LHom.atPlace_smul`: identities, composites and conjugates.
* `TauCeti.Langlands.LHom.mapConjClass_atPlace_smul`: the map on classes over `W' ⧸ I` depends only
  on the equivalence class of the L-homomorphism.
* `TauCeti.Langlands.LHom.mapConjClass_atPlace_unramifiedConjEquiv`: independence of `ι` in its
  conjugacy class.
* `TauCeti.Langlands.LHom.atPlace_congr`, `TauCeti.Langlands.LHom.mapConjClass_atPlace_congr`: the
  restriction of the transport of an L-homomorphism along equivariant isomorphisms, and its map on
  classes.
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

namespace LHom

section CommRing

variable {E : Type u} [CommRing E] [TopologicalSpace E] {A B C : _root_.CommHopfAlgCat.{u} E}
  {W W' : Type*} [Group W] [TopologicalSpace W] [Group W'] [TopologicalSpace W']
  {σ : W →* Aut A} {τ : W →* Aut B} {υ : W →* Aut C} {ι ι' : W' →ₜ* W} {I : Subgroup W'} [I.Normal]
  (hσ : I ≤ (σ.comp (ι : W' →* W)).ker) (hτ : I ≤ (τ.comp (ι : W' →* W)).ker)
  (hυ : I ≤ (υ.comp (ι : W' →* W)).ker)

open LGroup (unramifiedAction unramifiedAction_comp_iso)
open LGroup.ConjClass (unramifiedConjEquiv unramifiedComapEquiv unramifiedCongr)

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
theorem le_ker_comap_cocycle_id : I ≤ ((LHom.id σ).comap ι).cocycle.ker := by
  simp

/-- The restriction of the identity is the identity. -/
@[simp]
theorem atPlace_id (h : I ≤ ((LHom.id σ).comap ι).cocycle.ker) :
    (LHom.id σ).atPlace hσ hσ h = LHom.id (unramifiedAction σ (ι : W' →* W) I hσ) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w => simp

section Congr

variable {A' B' : _root_.CommHopfAlgCat.{u} E} {σ' : W →* Aut A'} {τ' : W →* Aut B'} (e : A ≅ A')
  (he : ∀ w, (σ w).asIso.hom ≫ e.hom = e.hom ≫ (σ' w).asIso.hom) (d : B ≅ B')
  (hd : ∀ w, (τ w).asIso.hom ≫ d.hom = d.hom ≫ (τ' w).asIso.hom)

omit [I.Normal] in
/-- The transport of `φ` along equivariant isomorphisms is unramified at the place exactly when `φ`
is. -/
theorem le_ker_comap_cocycle_congr_iff :
    I ≤ ((congr e he d hd φ).comap ι).cocycle.ker ↔ I ≤ (φ.comap ι).cocycle.ker := by
  rw [comap_congr, ker_congr_cocycle]

variable (hσ' : I ≤ (σ'.comp (ι : W' →* W)).ker) (hτ' : I ≤ (τ'.comp (ι : W' →* W)).ker)
  (h' : I ≤ ((congr e he d hd φ).comap ι).cocycle.ker)

/-- **The restriction of the transport** of an L-homomorphism along equivariant isomorphisms is the
transport of the restriction. -/
theorem atPlace_congr :
    (congr e he d hd φ).atPlace hσ' hτ' h' =
      congr e (unramifiedAction_comp_iso e (fun w ↦ he (ι w)) hσ hσ') d
        (unramifiedAction_comp_iso d (fun w ↦ hd (ι w)) hτ hτ') (φ.atPlace hσ hτ h) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H w => rw [atPlace_cocycle_mk, congr_cocycle_apply, congr_cocycle_apply, atPlace_cocycle_mk]

/-- **The map on classes at a place and transport.** The map induced by the transport of `φ` along
equivariant isomorphisms corresponds to the map induced by `φ` under the identifications of classes.
-/
theorem mapConjClass_atPlace_congr [IsTopologicalSemiring E]
    (c : LGroup.ConjClass (unramifiedAction σ (ι : W' →* W) I hσ) E) :
    ((congr e he d hd φ).atPlace hσ' hτ' h').mapConjClass
        (unramifiedCongr e (fun w ↦ he (ι w)) hσ hσ' E c) =
      unramifiedCongr d (fun w ↦ hd (ι w)) hτ hτ' E ((φ.atPlace hσ hτ h).mapConjClass c) := by
  induction c using InlConjClasses.ind with | h x =>
  have key := pointHom_congr_apply e (unramifiedAction_comp_iso e (fun w ↦ he (ι w)) hσ hσ') d
    (unramifiedAction_comp_iso d (fun w ↦ hd (ι w)) hτ hτ') (φ.atPlace hσ hτ h) x
  rw [atPlace_congr hσ hτ φ h e he d hd, LGroup.ConjClass.unramifiedCongr_mk, mapConjClass_mk,
    mapConjClass_mk, LGroup.ConjClass.unramifiedCongr_mk]
  exact congrArg _ ((congrArg _ (SemidirectProduct.ext (by simp) (by simp))).trans
    (key.trans (SemidirectProduct.ext (by simp) (by simp))))

end Congr

section Semiring

variable [IsTopologicalSemiring E]

omit [I.Normal] in
/-- A composite of L-homomorphisms that are unramified at a place is unramified there. -/
theorem le_ker_comap_cocycle_comp {ψ : LHom τ υ} {φ : LHom σ τ}
    (hψ : I ≤ (ψ.comap ι).cocycle.ker) (hφ : I ≤ (φ.comap ι).cocycle.ker) :
    I ≤ ((ψ.comp φ).comap ι).cocycle.ker := by
  rw [comp_comap]
  exact le_ker_comp_cocycle hψ hφ

/-- **The restriction of a composite** is the composite of the restrictions. -/
theorem atPlace_comp (ψ : LHom τ υ) (hψ : I ≤ (ψ.comap ι).cocycle.ker) :
    (ψ.comp φ).atPlace hσ hυ (le_ker_comap_cocycle_comp hψ h) =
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
theorem le_ker_comap_cocycle_smul_iff [SeparatelyContinuousMul (LGroup τ E)]
    (hτ : I ≤ (τ.comp (ι : W' →* W)).ker) (g : WithConv (B →ₐ[E] E)) :
    I ≤ ((g • φ).comap ι).cocycle.ker ↔ I ≤ (φ.comap ι).cocycle.ker := by
  rw [← MonoidHom.comap_ker, ← Subgroup.map_le_iff_le_comap] at hτ
  simp only [ker_comap_cocycle, ← Subgroup.map_le_iff_le_comap, φ.le_ker_smul_cocycle_iff hτ]

/-- **The restriction of a conjugate** is the conjugate of the restriction. -/
@[simp]
theorem atPlace_smul [SeparatelyContinuousMul (LGroup τ E)]
    [SeparatelyContinuousMul (LGroup (unramifiedAction τ (ι : W' →* W) I hτ) E)]
    (g : WithConv (B →ₐ[E] E)) (hg : I ≤ ((g • φ).comap ι).cocycle.ker) :
    (g • φ).atPlace hσ hτ hg =
      g • φ.atPlace hσ hτ ((φ.le_ker_comap_cocycle_smul_iff hτ g).1 hg) :=
  LHom.ext (by simp) <| CrossedCocycle.ext fun q ↦ by
    induction q using QuotientGroup.induction_on with | H w => simp

omit [I.Normal] [IsTopologicalSemiring E] in
/-- If `I` acts trivially on the target, then `φ` is unramified at the place for a conjugate of `ι`
exactly when it is for `ι`. -/
theorem le_ker_comap_cocycle_iff_of_conj (hτ : I ≤ (τ.comp (ι : W' →* W)).ker) {u : W}
    (hι : ∀ w, ι' w = u * ι w * u⁻¹) :
    I ≤ (φ.comap ι').cocycle.ker ↔ I ≤ (φ.comap ι).cocycle.ker := by
  refine forall₂_congr fun w hw ↦ ?_
  have hw' : pointsAction τ E (ι w) = 1 := ker_le_ker_pointsAction τ E (hτ hw)
  simp [CrossedCocycle.mem_ker, hι, CrossedCocycle.apply_mul, CrossedCocycle.apply_inv, hw']

/-- **The map on classes at a place depends only on the equivalence class** of the L-homomorphism.
Multiplication on the L-group over `W' ⧸ I` need not be separately continuous here, as it must for
`TauCeti.Langlands.LHom.atPlace_smul`. -/
@[simp]
theorem mapConjClass_atPlace_smul [SeparatelyContinuousMul (LGroup τ E)]
    (g : WithConv (B →ₐ[E] E)) (hg : I ≤ ((g • φ).comap ι).cocycle.ker) :
    ((g • φ).atPlace hσ hτ hg).mapConjClass =
      (φ.atPlace hσ hτ ((φ.le_ker_comap_cocycle_smul_iff hτ g).1 hg)).mapConjClass := by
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
theorem mapConjClass_atPlace_unramifiedConjEquiv {u : W} (hι : ∀ w, ι' w = u * ι w * u⁻¹)
    (hσ' : I ≤ (σ.comp (ι' : W' →* W)).ker) (hτ' : I ≤ (τ.comp (ι' : W' →* W)).ker)
    (h' : I ≤ (φ.comap ι').cocycle.ker)
    (c : LGroup.ConjClass (unramifiedAction σ (ι : W' →* W) I hσ) E) :
    (φ.atPlace hσ' hτ' h').mapConjClass
        (unramifiedConjEquiv (ι := (ι : W' →* W)) hι hσ hσ' E c) =
      unramifiedConjEquiv (ι := (ι : W' →* W)) hι hτ hτ' E
        ((φ.atPlace hσ hτ h).mapConjClass c) := by
  induction c using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  induction q using QuotientGroup.induction_on with | H w =>
  rw [LGroup.ConjClass.unramifiedConjEquiv_mk, mapConjClass_mk, mapConjClass_mk,
    LGroup.ConjClass.unramifiedConjEquiv_mk, InlConjClasses.mk_eq_mk_iff]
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
        (unramifiedComapEquiv (κ := (κ : W →* Q)) E hι hσ hσ' c) =
      unramifiedComapEquiv (κ := (κ : W →* Q)) E hι hτ hτ'
        ((φ.atPlace hσ hτ h).mapConjClass c) := by
  induction c using InlConjClasses.ind with | h x =>
  obtain ⟨a, q⟩ := x
  induction q using QuotientGroup.induction_on with | H w =>
  rw [LGroup.ConjClass.unramifiedComapEquiv_mk, mapConjClass_mk, mapConjClass_mk,
    LGroup.ConjClass.unramifiedComapEquiv_mk, pointHom_atPlace_mk, pointHom_atPlace_mk]
  exact congrArg _ (SemidirectProduct.ext (by simp [hι]) (by simp))

omit [I.Normal] [IsTopologicalSemiring E] in
/-- If `ι` is trivial on `I`, then every L-homomorphism is unramified at the place. For the Galois
group `W` of a finite extension this holds at the places that are unramified in the extension. -/
theorem le_ker_comap_cocycle_of_le_ker (hI : I ≤ (ι : W' →* W).ker) :
    I ≤ (φ.comap ι).cocycle.ker := by
  rw [ker_comap_cocycle]
  exact hI.trans (Subgroup.ker_le_comap _ _)

/-- **The restriction to a place at finite level.** If `ι` is trivial on `I`, then it induces a
homomorphism `W' ⧸ I → W`, and the map on classes over `W' ⧸ I` is compatible with the map on
classes over `W`. For the Galois group `W` of a finite extension that is unramified at a place, this
computes the map on classes over Frobenius from the finite form of the L-homomorphism. -/
@[simp]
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
