/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Topology.ContinuousMap.CodRestrict
public import TauCeti.Topology.Homeomorph.Extend
import TauCeti.Topology.OpenPartialHomeomorph.Basic

/-!
# Deformation retractions

Two successive strong deformation retractions compose: first deform onto the intermediate
space, then run its deformation after the first retraction. The resulting homotopy fixes
the image of the final inclusion throughout. Inclusions are expressed as continuous maps,
so the result also applies to subspaces represented by different but homeomorphic types; for
subsets of one space, `ContinuousMap.HomotopicRel.exists_inter_deformation_trans` states it with
set inclusions.
A strong deformation retraction also determines every retraction onto the same subspace up to
homotopy relative to that subspace (`ContinuousMap.HomotopicRel.of_leftInverse`).
Strong deformation retractions of subsets also transport along homeomorphisms
(`Homeomorph.exists_deformation_of_image_eq`).

A homotopy from the identity, relative to `K`, that maps a set `S` into itself at all times
restricts to a homotopy from the identity of `S` relative to the points of `S` in `K`
(`ContinuousMap.HomotopyRel.restrictInvariant`), ending at the restricted end map
(`ContinuousMap.HomotopyRel.restrictInvariantEnd`). In particular, a contraction of the points
satisfying a predicate `P` onto a point `x₀`, relative to `{x₀}`, restricts to a contraction of the
points satisfying any stronger predicate `Q` that it preserves
(`ContinuousMap.HomotopyRel.restrictSubtype`).

A homotopy from the identity that fixes a subset `S` at all times and ends in `S` gives a strong
deformation retraction onto `S` (`TauCeti.exists_strong_deformation_retraction_of_homotopy`).

Strong deformation retractions of model spaces glue along open partial homeomorphisms with
disjoint sources. If `φ i : M → Y i` have pairwise disjoint sources and `G i` deforms `Y i` onto
`Q i`, reading `G i` in the chart `φ i` and extending by the identity gives a deformation of a set
`X ⊆ M`, provided the points of `X` that the model deformations move stay in `X` and in compact
subsets of the chart targets. It retracts `X` onto the points of `X` whose image in every chart
containing them lies in `Q i` (`TauCeti.exists_inter_deformation_of_charts`). This is how Milnor's
handle retraction in a quadratic model is carried to a manifold, both in Morse charts and in
tubular neighbourhoods of Morse–Bott critical submanifolds.

A deformation retraction — a map `i : Y → Z` with a continuous left inverse `r : Z → Y` such that
`i ∘ r` is homotopic to the identity — exhibits `i` as a homotopy equivalence `Y ≃ₕ Z`
(`ContinuousMap.HomotopyEquiv.ofDeformationRetraction`). More generally, a deformation retraction in
the weak sense of `B` onto `A ⊆ B` is a deformation of `B` within itself, starting at the identity,
ending inside `A`, and keeping `A` inside `A` at all times; the inclusion of `A` is then a homotopy
equivalence (`ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction`). Unlike a strong
deformation retraction, the deformation need not fix `A`, which allows straight-line deformations
that slide points of `A` within `A`.
Consequently `A` is simply connected if and only if `B` is
(`ContinuousMap.HomotopyEquiv.isSimplyConnected_iff_of_weakDeformationRetraction`).

Deformations of an open piece extend by the identity. Let `j : Y → X` be an open embedding. A
continuous family of self-maps of `Y` which fixes the points of `j ⁻¹' V`, for an open
neighbourhood `V` of the complement of the range of `j`, extends by the identity to a continuous
family of self-maps of `X` (`Topology.IsOpenEmbedding.exists_continuousMap_extend_id`). Hence a
strong deformation retraction of `j ⁻¹' S` onto `j ⁻¹' T` extends to one of `S` onto `T`,
provided the points of `S` outside the range of `j` have an open neighbourhood `V` with
`S ∩ V ⊆ T` (`Topology.IsOpenEmbedding.exists_deformation_of_preimage`). This is how deformations
of the smooth part `X \ A` of a space, built for instance from the flow of a function `F` that is
small near the closed set `A`, are turned into deformations of `X` fixing `A`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Chapter 0, Exercise 4
  (deformation retractions in the weak sense).
-/

public section

open Set Function

namespace ContinuousMap.HomotopicRel

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Compose the relative homotopies of two strong deformation retractions. The first
retraction must be a left inverse of its inclusion; no separation or closedness is needed. -/
theorem comp_retractions {i : C(Y, X)} {j : C(Z, Y)} {r : C(X, Y)} {s : C(Y, Z)}
    (hX : (ContinuousMap.id X).HomotopicRel (i.comp r) (range i))
    (hY : (ContinuousMap.id Y).HomotopicRel (j.comp s) (range j))
    (hr : LeftInverse r i) :
    (ContinuousMap.id X).HomotopicRel ((i.comp j).comp (s.comp r)) (range (i.comp j)) := by
  obtain ⟨H⟩ := hX
  obtain ⟨G⟩ := hY
  let H' : (ContinuousMap.id X).HomotopyRel (i.comp r) (range (i.comp j)) :=
    { H with prop' := fun t x hx => H.eq_fst t (by
        obtain ⟨z, rfl⟩ := hx
        exact mem_range_self (j z)) }
  let G' : (i.comp r).HomotopyRel ((i.comp j).comp (s.comp r))
      (range (i.comp j)) :=
    { toFun := fun p => i (G (p.1, r p.2))
      continuous_toFun := i.continuous.comp
        (G.continuous.comp (continuous_fst.prodMk (r.continuous.comp continuous_snd)))
      map_zero_left := fun x => by simp
      map_one_left := fun x => by simp
      prop' := by
        rintro t x ⟨z, rfl⟩
        simpa only [ContinuousMap.coe_mk, ContinuousMap.comp_apply, hr (j z),
          ContinuousMap.id_apply] using congrArg i (G.eq_fst t (mem_range_self z)) }
  exact ⟨H'.trans G'⟩

/-- **Retractions onto a strong deformation retract are unique up to relative homotopy.** If the
composite of `r'` with `i` is homotopic to the identity relative to `S`, then every left inverse
`r` of `i` is homotopic to `r'` relative to `S`. No condition relating `S` to the range of `i` is
needed. -/
theorem of_leftInverse {i : C(Y, X)} {r r' : C(X, Y)} {S : Set X}
    (h : (i.comp r').HomotopicRel (ContinuousMap.id X) S) (hr : LeftInverse r i) :
    r'.HomotopicRel r S := by
  -- Apply `r` to the homotopy from `i ∘ r'` to the identity; `r ∘ i ∘ r' = r'`.
  have hri : r.comp i = ContinuousMap.id Y := ContinuousMap.ext hr
  simpa only [← ContinuousMap.comp_assoc, hri, ContinuousMap.id_comp, ContinuousMap.comp_id] using
    h.comp_continuousMap r

variable {A B S : Set X} in
/-- **Strong deformation retractions of subspaces compose.** Let `B ⊆ A` be subspaces, and let
`S` be a set with `A ∩ S ⊆ B`. If `B` is a strong deformation retract of `A`, and `B ∩ S` is
one of `B`, then `A ∩ S` is a strong deformation retract of `A`. -/
theorem exists_inter_deformation_trans (hBA : B ⊆ A) (hSB : A ∩ S ⊆ B)
    (h₁ : ∃ r : C(A, B), (∀ b, r (ContinuousMap.inclusion hBA b) = b) ∧
      Nonempty (((ContinuousMap.inclusion hBA).comp r).HomotopyRel (.id A) {x | (x : X) ∈ B}))
    (h₂ : ∃ r : C(B, ↥(B ∩ S)), (∀ b, r (ContinuousMap.inclusion inter_subset_left b) = b) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel (.id B)
        {x | (x : X) ∈ S})) :
    ∃ r : C(A, ↥(A ∩ S)), (∀ a, r (ContinuousMap.inclusion inter_subset_left a) = a) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel (.id A)
        {x | (x : X) ∈ S}) := by
  obtain ⟨r₁, hr₁, ⟨H₁⟩⟩ := h₁
  obtain ⟨r₂, -, ⟨H₂⟩⟩ := h₂
  have e₁ : range (ContinuousMap.inclusion hBA) = {x : A | (x : X) ∈ B} := range_inclusion hBA
  have e₂ : range (ContinuousMap.inclusion (inter_subset_left : B ∩ S ⊆ B)) =
      {x : B | (x : X) ∈ S} :=
    Set.ext fun x ↦ ⟨by rintro ⟨y, rfl⟩; exact y.property.2, fun hx ↦ ⟨⟨x, x.property, hx⟩, rfl⟩⟩
  obtain ⟨H⟩ := comp_retractions (e₁ ▸ ⟨H₁.symm⟩) (by rw [e₂]; exact ⟨H₂.symm⟩) hr₁
  have e : range ((ContinuousMap.inclusion hBA).comp
      (ContinuousMap.inclusion (inter_subset_left : B ∩ S ⊆ B))) = {x : A | (x : X) ∈ S} :=
    Set.ext fun x ↦
        ⟨by rintro ⟨y, rfl⟩; exact y.property.2, fun hx ↦ ⟨⟨x, hSB ⟨x.property, hx⟩, hx⟩, rfl⟩⟩
  rw [e] at H
  -- The retraction fixes `A ∩ S`, since the homotopy does.
  exact ⟨(ContinuousMap.inclusion (inter_subset_inter_left S hBA)).comp (r₂.comp r₁),
    fun a ↦ Subtype.ext congr(Subtype.val $(H.symm.fst_eq_snd (x := ⟨a,
        a.property.1⟩) a.property.2)),
    ⟨H.symm⟩⟩

end ContinuousMap.HomotopicRel

namespace ContinuousMap.HomotopyRel

variable {X : Type*} [TopologicalSpace X] {g : C(X, X)} {K S : Set X}

/-- The end map of a homotopy from the identity that maps a set `S` into itself at all times, as a
self-map of `S`. -/
def restrictInvariantEnd (H : (ContinuousMap.id X).HomotopyRel g K)
    (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S) : C(S, S) :=
  (g.restrict S).codRestrict S fun x ↦ H.apply_one x ▸ hS 1 x x.property

@[simp]
theorem coe_restrictInvariantEnd_apply (H : (ContinuousMap.id X).HomotopyRel g K)
    (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S) (x : S) : (H.restrictInvariantEnd hS x : X) = g x :=
  coe_codRestrict_apply _ _ _ x

/-- **The restriction of a deformation to an invariant set.** A homotopy from the identity to `g`,
relative to `K`, that maps a set `S` into itself at all times restricts to a homotopy from the
identity of `S` to `g` read on `S`, relative to the points of `S` in `K`. If `g` takes its values in
`K`, then `S ∩ K` is a strong deformation retract of `S`. -/
def restrictInvariant (H : (ContinuousMap.id X).HomotopyRel g K)
    (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S) :
    (ContinuousMap.id S).HomotopyRel (H.restrictInvariantEnd hS) {x | (x : X) ∈ K} where
  toContinuousMap := (H.toContinuousMap.comp
    ((ContinuousMap.id _).prodMap (ContinuousMap.subtypeVal S))).codRestrict S
    fun p ↦ hS p.1 p.2 p.2.property
  map_zero_left x := Subtype.ext <| (coe_codRestrict_apply _ _ _ _).trans (H.apply_zero x)
  map_one_left x := Subtype.ext <| (coe_codRestrict_apply _ _ _ _).trans
    ((H.apply_one x).trans (coe_restrictInvariantEnd_apply H hS x).symm)
  prop' t _ hx := Subtype.ext <| (coe_codRestrict_apply _ _ _ _).trans (H.eq_fst t hx)

@[simp]
theorem coe_restrictInvariant_apply (H : (ContinuousMap.id X).HomotopyRel g K)
    (hS : ∀ t, ∀ x ∈ S, H (t, x) ∈ S) (p : unitInterval × S) :
    (H.restrictInvariant hS p : X) = H (p.1, p.2) :=
  coe_codRestrict_apply _ _ _ p

variable {P Q : X → Prop}

/-- **The restriction of a contraction to a stronger predicate.** A contraction of the points
satisfying `P` onto `x₀`, relative to `{x₀}`, which keeps the points satisfying a stronger
predicate `Q` in `Q` at all times, restricts to a contraction of the points satisfying `Q` onto
`x₀`, relative to `{x₀}`. -/
def restrictSubtype (hQP : ∀ x, Q x → P x) {x₀ : {x // P x}} (hx₀ : Q x₀)
    (H : (ContinuousMap.id {x // P x}).HomotopyRel (.const _ x₀) {x₀})
    (hH : ∀ t x (hx : Q x), Q (H (t, ⟨x, hQP x hx⟩))) :
    (ContinuousMap.id {x // Q x}).HomotopyRel (.const _ ⟨x₀, hx₀⟩) {⟨x₀, hx₀⟩} where
  toFun p := ⟨H (p.1, ⟨p.2, hQP _ p.2.property⟩), hH p.1 p.2 p.2.property⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtypeVal.comp
    (H.continuous.comp (continuous_fst.prodMk
      ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)))) _
  map_zero_left x := Subtype.ext congr(Subtype.val $(H.apply_zero ⟨x, hQP _ x.property⟩))
  map_one_left x := Subtype.ext congr(Subtype.val $(H.apply_one ⟨x, hQP _ x.property⟩))
  prop' t x hx := by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subtype.ext congr(Subtype.val $(H.eq_fst t rfl))

/-- The restricted contraction `restrictSubtype` is the original contraction on the points
satisfying the stronger predicate. -/
@[simp]
theorem coe_restrictSubtype_apply (hQP : ∀ x, Q x → P x) {x₀ : {x // P x}} (hx₀ : Q x₀)
    (H : (ContinuousMap.id {x // P x}).HomotopyRel (.const _ x₀) {x₀})
    (hH : ∀ t x (hx : Q x), Q (H (t, ⟨x, hQP x hx⟩))) (p : unitInterval × {x // Q x}) :
    (H.restrictSubtype hQP hx₀ hH p : X) = H (p.1, ⟨p.2, hQP _ p.2.property⟩) :=
  (rfl)

end ContinuousMap.HomotopyRel

namespace Homeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Strong deformation retractions transport along homeomorphisms.** If `B` is a strong
deformation retract of `A ⊇ B` and a homeomorphism `e` carries `A` onto `A'` and `B` onto `B'`,
then `B'` is a strong deformation retract of `A'`. The images are given as equations, so that
`A'` and `B'` may be described independently of `e`. -/
theorem exists_deformation_of_image_eq (e : X ≃ₜ Y) {A B : Set X} {A' B' : Set Y}
    (hBA : B ⊆ A) (hBA' : B' ⊆ A') (hA : e '' A = A') (hB : e '' B = B')
    (h : ∃ r : C(A, B), (∀ b, r (ContinuousMap.inclusion hBA b) = b) ∧
      Nonempty (((ContinuousMap.inclusion hBA).comp r).HomotopyRel (.id A) {x | (x : X) ∈ B})) :
    ∃ r : C(A', B'), (∀ b, r (ContinuousMap.inclusion hBA' b) = b) ∧
      Nonempty (((ContinuousMap.inclusion hBA').comp r).HomotopyRel (.id A')
        {y | (y : Y) ∈ B'}) := by
  subst hA hB
  obtain ⟨r, hr, ⟨H⟩⟩ := h
  -- Conjugate the retraction and the homotopy by the restrictions of `e`.
  have hsymm (b : e '' B) : (e.image A).symm (ContinuousMap.inclusion hBA' b) =
      ContinuousMap.inclusion hBA ((e.image B).symm b) :=
    (e.image A).symm_apply_eq.2 (Subtype.ext (by simp))
  refine ⟨(e.image B).toContinuousMap.comp (r.comp (e.image A).symm.toContinuousMap),
    fun b => by simp [hsymm, hr], ⟨?_⟩⟩
  exact
    { toFun := fun p => e.image A (H (p.1, (e.image A).symm p.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun a => Subtype.ext (by simp)
      map_one_left := fun a => by simp
      prop' := fun t a ha => by
        obtain ⟨b, rfl⟩ : ∃ b : e '' B, ContinuousMap.inclusion hBA' b = a := ⟨⟨a, ha⟩, rfl⟩
        have hb := H.eq_snd t (x := ContinuousMap.inclusion hBA ((e.image B).symm b))
          ((e.image B).symm b).property
        simp only [ContinuousMap.id_apply] at hb
        exact Subtype.ext (by simp [hsymm, hb, hr]) }

end Homeomorph

namespace ContinuousMap.HomotopyEquiv

open scoped unitInterval

/-- **A deformation retraction gives a homotopy equivalence.** If `r : C(Z, Y)` is a left inverse
of `i : C(Y, Z)` and `i ∘ r` is homotopic to the identity of `Z`, then `i` is a homotopy
equivalence `Y ≃ₕ Z` with homotopy inverse `r`. For `A ⊆ B`, taking for `i` the inclusion
`ContinuousMap.inclusion` shows that the inclusion of a strong deformation retract is a homotopy
equivalence. -/
def ofDeformationRetraction {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) : Y ≃ₕ Z where
  toFun := i
  invFun := r
  left_inv :=
    have h : r.comp i = ContinuousMap.id Y := ContinuousMap.ext hri
    h ▸ ContinuousMap.Homotopic.refl _
  right_inv := hir

/-- The forward continuous map of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` is `i`. -/
@[simp]
theorem ofDeformationRetraction_toFun {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) :
    (ofDeformationRetraction i r hri hir).toFun = i :=
  (rfl)

/-- The inverse continuous map of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` is `r`. -/
@[simp]
theorem ofDeformationRetraction_invFun {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) :
    (ofDeformationRetraction i r hri hir).invFun = r :=
  (rfl)

/-- `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` acts on points as `i`. -/
theorem ofDeformationRetraction_apply {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) (y : Y) :
    ofDeformationRetraction i r hri hir y = i y :=
  (rfl)

/-- The homotopy inverse of `ContinuousMap.HomotopyEquiv.ofDeformationRetraction` acts on points
as `r`. -/
@[simp]
theorem ofDeformationRetraction_symm_apply {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (i : C(Y, Z)) (r : C(Z, Y)) (hri : LeftInverse r i)
    (hir : (i.comp r).Homotopic (ContinuousMap.id Z)) (z : Z) :
    (ofDeformationRetraction i r hri hir).symm z = r z :=
  (rfl)

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

/-- **The inclusion of a weak deformation retract is a homotopy equivalence.** Let `A ⊆ B`, and
let `H : I × B → X` be a deformation of `B` within `B` which starts at the identity, ends inside
`A`, and keeps `A` inside `A` at all times. Then the inclusion `A → B` is a homotopy equivalence,
whose homotopy inverse is the end map of `H`. -/
def ofWeakDeformationRetraction (hAB : A ⊆ B) (H : I × B → X) (hH : Continuous H)
    (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) ∈ A)
    (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A) : A ≃ₕ B where
  toFun := ContinuousMap.inclusion hAB
  invFun := ⟨fun x ↦ ⟨H (1, x), h₁ x⟩, by fun_prop⟩
  left_inv := ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ ⟨H (p.1, ContinuousMap.inclusion hAB p.2), hHA p.1 _ p.2.property⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun a ↦ Subtype.ext (h₀ _)
      map_one_left := fun _ ↦ rfl }⟩
  right_inv := ⟨ContinuousMap.Homotopy.symm
    { toFun := fun p ↦ ⟨H p, hHB p⟩
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ Subtype.ext (h₀ x)
      map_one_left := fun _ ↦ rfl }⟩

/-- The homotopy equivalence `ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction` is the
inclusion. -/
@[simp]
theorem coe_ofWeakDeformationRetraction_apply (hAB : A ⊆ B) (H : I × B → X) (hH : Continuous H)
    (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) ∈ A)
    (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A) (a : A) :
    (ofWeakDeformationRetraction hAB H hH hHB h₀ h₁ hHA a : X) = a :=
  (rfl)

/-- The homotopy inverse of `ContinuousMap.HomotopyEquiv.ofWeakDeformationRetraction` is the end
map of the deformation. -/
@[simp]
theorem coe_ofWeakDeformationRetraction_symm_apply (hAB : A ⊆ B) (H : I × B → X)
    (hH : Continuous H) (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x) (h₁ : ∀ x, H (1, x) ∈ A)
    (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A) (x : B) :
    ((ofWeakDeformationRetraction hAB H hH hHB h₀ h₁ hHA).symm x : X) = H (1, x) :=
  (rfl)

/-- **Simple connectivity is invariant under a weak deformation retraction.** Let `A ⊆ B`, and
let `H : I × B → X` be a deformation of `B` within `B` which starts at the identity, ends inside
`A`, and keeps `A` inside `A` at all times. Then `A` is simply connected if and only if `B` is. -/
theorem isSimplyConnected_iff_of_weakDeformationRetraction (hAB : A ⊆ B) {H : I × B → X}
    (hH : Continuous H) (hHB : ∀ p, H p ∈ B) (h₀ : ∀ x, H (0, x) = x)
    (h₁ : ∀ x, H (1, x) ∈ A) (hHA : ∀ t (x : B), (x : X) ∈ A → H (t, x) ∈ A) :
    IsSimplyConnected A ↔ IsSimplyConnected B :=
  (ofWeakDeformationRetraction hAB H hH hHB h₀ h₁ hHA).simplyConnectedSpace_iff

end ContinuousMap.HomotopyEquiv

namespace Topology.IsOpenEmbedding

open unitInterval

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {j : Y → X}

/-- **A strong deformation retraction extends by the identity off an open embedding.** Let
`j : Y → X` be an open embedding and `T ⊆ S` subsets of `X`, with preimages `t ⊆ s` in `Y`.
Suppose the points of `S` outside the range of `j` have an open neighbourhood `V` with
`S ∩ V ⊆ T`. If `H` is a strong deformation retraction of `s` onto `t`, then `T` is a strong
deformation retract of `S`: the deformation is `H` transported along `j` and extended by the
identity, which it already is on `j ⁻¹' V`. -/
theorem exists_deformation_of_preimage (hj : IsOpenEmbedding j) {S T V : Set X} {s t : Set Y}
    (hTS : T ⊆ S) (hts : t ⊆ s) (hs : j ⁻¹' S = s) (ht : j ⁻¹' T = t) (hV : IsOpen V)
    (hSV : S \ range j ⊆ V) (hVT : S ∩ V ⊆ T) (r : C(s, t))
    (H : ((ContinuousMap.inclusion hts).comp r).HomotopyRel (.id s) {y | (y : Y) ∈ t}) :
    ∃ r : C(S, T), (∀ x, r (ContinuousMap.inclusion hTS x) = x) ∧
      Nonempty (((ContinuousMap.inclusion hTS).comp r).HomotopyRel (.id S) {x | (x : X) ∈ T}) := by
  subst hs ht
  -- Restricted to `j ⁻¹' S`, `j` is an open embedding into `S`, along which `H` extends.
  let k : j ⁻¹' S → S := S.restrictPreimage j
  have hkS {x : S} (hx : x ∉ range k) : (x : X) ∈ V :=
    hSV ⟨x.property, fun ⟨y, hy⟩ ↦ hx ⟨⟨y, by simp [hy, x.property]⟩, Subtype.ext hy⟩⟩
  obtain ⟨G, hGk, hG⟩ := (S.restrictPreimage_isOpenEmbedding hj).exists_continuousMap_extend_id
    (hV.preimage continuous_subtypeVal) (fun _ ↦ hkS) H.toContinuousMap
    fun t y hy ↦ H.eq_snd t (hVT ⟨y.property, hy⟩)
  -- The extended deformation fixes every point of `T` and starts inside `T`.
  have hGT (t : I) (x : S) (hx : (x : X) ∈ T) : G (t, x) = x := by
    by_cases hxk : x ∈ range k
    · obtain ⟨y, rfl⟩ := hxk
      exact (hGk t y).trans (congrArg k (H.eq_snd t hx))
    · exact hG t x (hkS hxk)
  have hG₀ (x : S) : (G (0, x) : X) ∈ T := by
    by_cases hxk : x ∈ range k
    · obtain ⟨y, rfl⟩ := hxk
      rw [hGk, ContinuousMap.HomotopyWith.coe_toContinuousMap, H.apply_zero]
      exact (r y).property
    · rw [hG 0 x (hkS hxk)]
      exact hVT ⟨x.property, hkS hxk⟩
  refine ⟨⟨fun x ↦ ⟨G (0, x), hG₀ x⟩, by fun_prop⟩,
    fun x ↦ Subtype.ext congr(Subtype.val $(hGT 0 (ContinuousMap.inclusion hTS x) x.property)), ⟨
      { toFun := G
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun x ↦ ?_
        prop' := fun t x hx ↦ (hGT t x hx).trans (hGT 0 x hx).symm }⟩⟩
  by_cases hxk : x ∈ range k
  · obtain ⟨y, rfl⟩ := hxk
    exact (hGk 1 y).trans (congrArg k (H.apply_one y))
  · exact hG 1 x (hkS hxk)

end Topology.IsOpenEmbedding

namespace TauCeti

/-- A homotopy from the identity that fixes a subset `S` at all times and ends in `S` gives a
strong deformation retraction onto `S`: the retraction is the corestriction of the time-one
map. -/
theorem exists_strong_deformation_retraction_of_homotopy {X : Type*} [TopologicalSpace X]
    {S : Set X} {F : unitInterval × X → X} (hFc : Continuous F) (hzero : ∀ x, F (0, x) = x)
    (hone : ∀ x, F (1, x) ∈ S) (hfix : ∀ t, ∀ x ∈ S, F (t, x) = x) :
    ∃ r : C(X, S), (∀ x : S, r x = x) ∧ Nonempty
      ((ContinuousMap.id X).HomotopyRel ((ContinuousMap.subtypeVal S).comp r) S) := by
  let r : C(X, S) := ⟨fun x => ⟨F (1, x), hone x⟩,
    (hFc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨r, fun x => Subtype.ext (hfix 1 x.val x.property), ⟨?_⟩⟩
  exact
    { toFun := F
      continuous_toFun := hFc
      map_zero_left := hzero
      map_one_left := fun _ => rfl
      prop' := hfix }

section ChartGluing

open unitInterval

variable {M ι : Type*} [TopologicalSpace M] {Y : ι → Type*} [∀ i, TopologicalSpace (Y i)]
  {φ : ∀ i, OpenPartialHomeomorph M (Y i)} {r : ∀ i, C(Y i, Y i)} {Q : ∀ i, Set (Y i)}
  {G : ∀ i, (r i).HomotopyRel (ContinuousMap.id (Y i)) (Q i)} {t : I} {x : M} {i : ι}

/-- The deformations `G i` read in the charts `φ i`, and extended by the identity outside their
sources. -/
private noncomputable def chartDeformation (φ : ∀ i, OpenPartialHomeomorph M (Y i))
    (G : ∀ i, (r i).HomotopyRel (ContinuousMap.id (Y i)) (Q i)) (t : I) (x : M) : M := by
  classical
  exact if h : ∃ i, x ∈ (φ i).source then (φ h.choose).symm (G h.choose (t, φ h.choose x)) else x

private theorem chartDeformation_of_mem (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source))
    (hx : x ∈ (φ i).source) : chartDeformation φ G t x = (φ i).symm (G i (t, φ i x)) := by
  have h : ∃ j, x ∈ (φ j).source := ⟨i, hx⟩
  have hi : h.choose = i := hφ.eq (not_disjoint_iff.2 ⟨x, h.choose_spec, hx⟩)
  rw [chartDeformation, dite_eq_left h]
  generalize h.choose = j at hi ⊢
  subst hi
  rfl

private theorem chartDeformation_of_forall_notMem (hx : ∀ i, x ∉ (φ i).source) :
    chartDeformation φ G t x = x := by
  rw [chartDeformation, dite_eq_right (not_exists.2 hx)]

section Hypotheses

variable {C : ∀ i, Set (Y i)} {X : Set M}
  (hφ : Pairwise (Disjoint on fun i ↦ (φ i).source)) (hCφ : ∀ i, C i ⊆ (φ i).target)
  (hX : ∀ i, ∀ x ∈ X ∩ (φ i).source, φ i x ∉ Q i →
    ∀ t, G i (t, φ i x) ∈ C i ∧ (φ i).symm (G i (t, φ i x)) ∈ X)
include hX

include hCφ in
/-- In a chart, the model deformation of a point of `X` stays in the chart target, and returns to
`X`. -/
private theorem deformation_mem_target_and_mem (hxX : x ∈ X) (hx : x ∈ (φ i).source) (t : I) :
    G i (t, φ i x) ∈ (φ i).target ∧ (φ i).symm (G i (t, φ i x)) ∈ X := by
  by_cases hQ : φ i x ∈ Q i
  · rw [(G i).eq_snd t hQ, ContinuousMap.id_apply, (φ i).left_inv hx]
    exact ⟨(φ i).map_source hx, hxX⟩
  · obtain ⟨hC, hmem⟩ := hX i x ⟨hxX, hx⟩ hQ t
    exact ⟨hCφ i hC, hmem⟩

include hφ hCφ in
private theorem chartDeformation_mem (hx : x ∈ X) (t : I) : chartDeformation φ G t x ∈ X := by
  by_cases h : ∃ i, x ∈ (φ i).source
  · obtain ⟨i, hi⟩ := h
    rw [chartDeformation_of_mem hφ hi]
    exact (deformation_mem_target_and_mem hCφ hX hx hi t).2
  · rwa [chartDeformation_of_forall_notMem (not_exists.1 h)]

include hφ in
/-- A point of `X` in a chart whose image lies outside `C i` is not moved. -/
private theorem chartDeformation_eq_self_of_notMem (hxX : x ∈ X) (hx : x ∈ (φ i).source)
    (hxC : φ i x ∉ C i) (t : I) : chartDeformation φ G t x = x := by
  have hQ : φ i x ∈ Q i := by
    by_contra hQ
    exact hxC (by simpa using (hX i x ⟨hxX, hx⟩ hQ 1).1)
  rw [chartDeformation_of_mem hφ hx, (G i).eq_snd t hQ, ContinuousMap.id_apply, (φ i).left_inv hx]

include hφ hCφ in
/-- The glued deformation is continuous on `X`: near a point of a chart source it is the model
deformation read in that chart, and away from the compact sets `(φ i).symm '' C i` it is the
identity. -/
private theorem continuous_chartDeformation [T2Space M] [Finite ι] (hC : ∀ i, IsCompact (C i)) :
    Continuous fun p : I × X ↦ chartDeformation φ G p.1 p.2 := by
  have hval : Continuous fun q : I × X ↦ (q.2 : M) := continuous_subtypeVal.comp continuous_snd
  set K := ⋃ i, (φ i).symm '' C i
  have hK : IsClosed K := isClosed_iUnion_of_finite fun i ↦
    (φ i).isClosed_image_symm_of_isCompact (hC i) (hCφ i)
  refine continuous_iff_continuousAt.2 fun p ↦ ?_
  by_cases h : ∃ i, (p.2 : M) ∈ (φ i).source
  · obtain ⟨i, hi⟩ := h
    have hU : IsOpen {q : I × X | (q.2 : M) ∈ (φ i).source} := (φ i).open_source.preimage hval
    have hcU : ContinuousOn (fun q : I × X ↦ (φ i).symm (G i (q.1, φ i q.2)))
        {q : I × X | (q.2 : M) ∈ (φ i).source} :=
      (φ i).continuousOn_symm.comp ((G i).continuous.comp_continuousOn
        (continuousOn_fst.prodMk ((φ i).continuousOn.comp hval.continuousOn fun _ hq ↦ hq)))
        fun q hq ↦ (deformation_mem_target_and_mem hCφ hX q.2.property hq q.1).1
    exact (hcU.continuousAt (hU.mem_nhds hi)).congr
      (Filter.eventually_of_mem (hU.mem_nhds hi) fun q hq ↦ (chartDeformation_of_mem hφ hq).symm)
  · have hpK : (p.2 : M) ∉ K := by
      simp only [K, mem_iUnion, not_exists]
      rintro i ⟨z, hz, hzp⟩
      exact not_exists.1 h i (hzp ▸ (φ i).map_target (hCφ i hz))
    refine hval.continuousAt.congr (Filter.eventually_of_mem
      ((hK.isOpen_compl.preimage hval).mem_nhds hpK) fun q hq ↦ ?_)
    by_cases hq' : ∃ i, (q.2 : M) ∈ (φ i).source
    · obtain ⟨i, hi⟩ := hq'
      refine (chartDeformation_eq_self_of_notMem hφ hX q.2.property hi
        (fun hqC ↦ hq (mem_iUnion.2 ⟨i, φ i q.2, hqC, ?_⟩)) q.1).symm
      exact (φ i).left_inv hi
    · exact (chartDeformation_of_forall_notMem (not_exists.1 hq')).symm

include hφ hCφ in
/-- **Strong deformation retractions glue along charts with disjoint sources.** Let `φ i` be open
partial homeomorphisms of `M` with pairwise disjoint sources, and let `G i` be a homotopy from a
retraction `r i` of `Y i` onto `Q i` to the identity which fixes `Q i`. Let `X ⊆ M` be a set
whose points `x` in a chart with `φ i x ∉ Q i` are moved by `G i` only within a compact set
`C i` inside the chart target, and back into `X`. Then `X ∩ S` is a strong deformation retract of
`X`, where `S` consists, among the points of `X`, of those whose image in every chart containing
them lies in `Q i`: the deformation is `G i` read in the chart `φ i`, and the identity outside the
chart sources. -/
theorem exists_inter_deformation_of_charts [T2Space M] [Finite ι] (hC : ∀ i, IsCompact (C i))
    (hr : ∀ i y, r i y ∈ Q i) {S : Set M}
    (hS : ∀ x ∈ X, x ∈ S ↔ ∀ i, x ∈ (φ i).source → φ i x ∈ Q i) :
    ∃ r : C(X, ↥(X ∩ S)),
      (∀ x, r (ContinuousMap.inclusion inter_subset_left x) = x) ∧
      Nonempty (((ContinuousMap.inclusion inter_subset_left).comp r).HomotopyRel
        (ContinuousMap.id X) {x | (x : M) ∈ S}) := by
  -- Points of `S` are not moved, at any time.
  have hfixS {x : M} (hxX : x ∈ X) (hxS : x ∈ S) (t : I) : chartDeformation φ G t x = x := by
    by_cases h : ∃ i, x ∈ (φ i).source
    · obtain ⟨i, hi⟩ := h
      rw [chartDeformation_of_mem hφ hi, (G i).eq_snd t ((hS x hxX).1 hxS i hi),
        ContinuousMap.id_apply, (φ i).left_inv hi]
    · exact chartDeformation_of_forall_notMem (not_exists.1 h)
  -- At time `1` the deformation is the identity.
  have hG1 (x : M) : chartDeformation φ G 1 x = x := by
    by_cases h : ∃ i, x ∈ (φ i).source
    · obtain ⟨i, hi⟩ := h
      rw [chartDeformation_of_mem hφ hi, (G i).apply_one, ContinuousMap.id_apply,
        (φ i).left_inv hi]
    · exact chartDeformation_of_forall_notMem (not_exists.1 h)
  -- At time `0` it lands in `S`, since the model retractions land in the model sets.
  have hG0S {x : M} (hxX : x ∈ X) : chartDeformation φ G 0 x ∈ S := by
    refine (hS _ (chartDeformation_mem hφ hCφ hX hxX 0)).2 fun j hj ↦ ?_
    by_cases h : ∃ i, x ∈ (φ i).source
    · obtain ⟨i, hi⟩ := h
      have hmem := (deformation_mem_target_and_mem hCφ hX hxX hi 0).1
      rw [chartDeformation_of_mem hφ hi] at hj ⊢
      obtain rfl : j = i := hφ.eq (not_disjoint_iff.2 ⟨_, hj, (φ i).map_target hmem⟩)
      rw [(φ j).right_inv hmem, (G j).apply_zero]
      exact hr j _
    · rw [chartDeformation_of_forall_notMem (not_exists.1 h)] at hj
      exact absurd hj (not_exists.1 h j)
  have hcont := continuous_chartDeformation hφ hCφ hX hC
  refine ⟨⟨fun x ↦ ⟨chartDeformation φ G 0 x, chartDeformation_mem hφ hCφ hX x.property 0,
      hG0S x.property⟩,
      (hcont.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩,
    fun x ↦ Subtype.ext (hfixS x.property.1 x.property.2 0), ⟨?_⟩⟩
  exact
    { toFun p := ⟨chartDeformation φ G p.1 p.2, chartDeformation_mem hφ hCφ hX p.2.property p.1⟩
      continuous_toFun := hcont.subtype_mk _
      map_zero_left x := rfl
      map_one_left x := Subtype.ext (hG1 x)
      prop' t x hx := Subtype.ext ((hfixS x.property hx t).trans (hfixS x.property hx 0).symm) }

end Hypotheses

end ChartGluing

end TauCeti
