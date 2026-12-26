/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Quotient.Hom
public import TauCeti.Topology.Algebra.Group.CompactOpenSubgroup

/-!
# The category of coset spaces by compact open subgroups

Let `G` be a topological group, in practice locally profinite. The compact open subgroups `K` of
`G` index the levels of a tower of spaces `X_K`, and a tower usually has more structure than the
transition maps `X_K → X_L` for `K ≤ L`: an element `g` of `G` gives an isomorphism from level
`g L g⁻¹` to level `L`, and the elements of `L` act trivially at level `L`. All of this is encoded
by one category: its objects are the compact open subgroups `K`, thought of as the coset spaces
`G ⧸ K`, and its morphisms are the `G`-equivariant maps `G ⧸ K → G ⧸ L`. Such a map has the form
`x K ↦ x g L` for an element `g` with `g⁻¹ K g ≤ L`, and `g` is unique up to right multiplication
by `L`. A tower with an action of `G` is a functor out of this category, and its cohomology is a
functor out of the opposite category.

The compact open subgroups ordered by inclusion (`TauCeti.CompactOpenSubgroup G` as a preorder
category) map to this category by sending `K ≤ L` to the projection `G ⧸ K → G ⧸ L`.

## Main definitions

* `TauCeti.CosetSpaceCat G`: the category of the coset spaces `G ⧸ K`, for `K` compact open.
* `TauCeti.CosetSpaceCat.homMk g h`: the morphism `x K ↦ x g L`, for `g⁻¹ K g ≤ L`.
* `TauCeti.CosetSpaceCat.rep f`: an element `g` with `f = homMk g _`.
* `TauCeti.CosetSpaceCat.projection G`: the functor `K ↦ G ⧸ K` on the inclusion order.

## Main results

* `TauCeti.CosetSpaceCat.homMk_eq_homMk_iff`: `g` and `g'` give the same morphism to `G ⧸ L` exactly
  when `g⁻¹ g' ∈ L`.
* `TauCeti.CosetSpaceCat.homMk_comp_homMk`: composition is multiplication in `G`.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, §IX.3,
  pp. 324–326, for towers indexed by the compact open subgroups.
-/

public section

open CategoryTheory

namespace TauCeti

/-- The category of the coset spaces `G ⧸ K`, for `K` a compact open subgroup of `G`, and
`G`-equivariant maps between them. An object is the compact open subgroup `K`. -/
structure CosetSpaceCat (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The compact open subgroup `K` of the coset space `G ⧸ K`. -/
  level : CompactOpenSubgroup G

namespace CosetSpaceCat

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A morphism of coset spaces: a `G`-equivariant map `G ⧸ K → G ⧸ L`. -/
@[ext]
structure Hom (K L : CosetSpaceCat G) where
  /-- The underlying equivariant map. -/
  toMulActionHom : G ⧸ K.level.toSubgroup →[G] G ⧸ L.level.toSubgroup

instance : Category (CosetSpaceCat G) where
  Hom := Hom
  id _ := ⟨.id G⟩
  comp f g := ⟨g.toMulActionHom.comp f.toMulActionHom⟩

@[simp]
theorem id_toMulActionHom (K : CosetSpaceCat G) :
    Hom.toMulActionHom (𝟙 K) = .id G :=
  (rfl)

@[simp]
theorem comp_toMulActionHom {K L M : CosetSpaceCat G} (f : K ⟶ L) (g : L ⟶ M) :
    (f ≫ g).toMulActionHom = g.toMulActionHom.comp f.toMulActionHom :=
  (rfl)

/-- Two morphisms of coset spaces agree if they agree at the base point. -/
theorem hom_ext {K L : CosetSpaceCat G} {f f' : K ⟶ L}
    (h : f.toMulActionHom (QuotientGroup.mk 1) = f'.toMulActionHom (QuotientGroup.mk 1)) :
    f = f' :=
  Hom.ext (Subgroup.quotientHom_ext h)

variable {K L M : CosetSpaceCat G}

/-- The equivariant map `G ⧸ K → G ⧸ L`, `x K ↦ x g L`, for `g` with `g⁻¹ K g ≤ L`. -/
def homMk (g : G) (h : ∀ k ∈ K.level, g⁻¹ * k * g ∈ L.level) : K ⟶ L where
  toMulActionHom := K.level.toSubgroup.quotientLift _
    ((L.level.toSubgroup.mk_mem_fixedPoints_quotient_iff K.level.toSubgroup g).2 h)

@[simp]
theorem homMk_toMulActionHom_mk (g : G) (h : ∀ k ∈ K.level, g⁻¹ * k * g ∈ L.level) (x : G) :
    (homMk g h).toMulActionHom (QuotientGroup.mk x) = QuotientGroup.mk (x * g) := by
  simp [homMk]

/-- An element `g` of `G` such that the morphism `f` is `x K ↦ x g L`. -/
noncomputable def rep (f : K ⟶ L) : G :=
  (f.toMulActionHom (QuotientGroup.mk 1)).out

@[simp]
theorem mk_rep (f : K ⟶ L) :
    (QuotientGroup.mk (rep f) : G ⧸ L.level.toSubgroup) =
      f.toMulActionHom (QuotientGroup.mk 1) :=
  QuotientGroup.out_eq' _

/-- The element `rep f` conjugates `K` into `L`. -/
theorem rep_conj_mem (f : K ⟶ L) : ∀ k ∈ K.level, (rep f)⁻¹ * k * rep f ∈ L.level := by
  intro k hk
  have h : (QuotientGroup.mk (k * rep f) : G ⧸ L.level.toSubgroup) = QuotientGroup.mk (rep f) := by
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, mk_rep, ← map_smul]
    congr 1
    exact QuotientGroup.eq.2 (by simpa using hk)
  simpa [mul_assoc] using QuotientGroup.eq.1 h.symm

/-- Every morphism is given by an element of `G`. -/
@[simp]
theorem homMk_rep (f : K ⟶ L) : homMk (rep f) (rep_conj_mem f) = f :=
  hom_ext <| by simp

/-- Two elements of `G` give the same morphism to `G ⧸ L` exactly when they have the same left
coset of `L`. -/
theorem homMk_eq_homMk_iff {g g' : G} {h : ∀ k ∈ K.level, g⁻¹ * k * g ∈ L.level}
    {h' : ∀ k ∈ K.level, g'⁻¹ * k * g' ∈ L.level} :
    homMk g h = homMk g' h' ↔ g⁻¹ * g' ∈ L.level := by
  rw [← L.level.mem_toSubgroup, ← QuotientGroup.eq]
  refine ⟨fun H ↦ ?_, fun H ↦ hom_ext <| by simpa using H⟩
  simpa using congr(($H).toMulActionHom (QuotientGroup.mk 1))

/-- The identity is given by every element of `K`. -/
theorem homMk_eq_id {k : G} (hk : k ∈ K.level) (h : ∀ x ∈ K.level, k⁻¹ * x * k ∈ K.level) :
    homMk k h = 𝟙 K :=
  have hk' : (QuotientGroup.mk k : G ⧸ K.level.toSubgroup) = QuotientGroup.mk 1 :=
    QuotientGroup.eq.2 (by simpa using hk)
  hom_ext <| by simpa using hk'

/-- Composition of morphisms is multiplication in `G`. -/
@[reassoc (attr := simp)]
theorem homMk_comp_homMk {g g' : G} (h : ∀ k ∈ K.level, g⁻¹ * k * g ∈ L.level)
    (h' : ∀ k ∈ L.level, g'⁻¹ * k * g' ∈ M.level) :
    homMk g h ≫ homMk g' h' =
      homMk (g * g') fun k hk ↦ by simpa [mul_assoc] using h' _ (h k hk) :=
  hom_ext <| by simp

/-- The representative of the morphism given by `g` lies in `g L`. -/
theorem mk_rep_homMk {g : G} (h : ∀ k ∈ K.level, g⁻¹ * k * g ∈ L.level) :
    (QuotientGroup.mk (rep (homMk g h)) : G ⧸ L.level.toSubgroup) = QuotientGroup.mk g := by
  simp

/-- The representative of the identity of `K` lies in `K`. -/
theorem mk_rep_id (K : CosetSpaceCat G) :
    (QuotientGroup.mk (rep (𝟙 K)) : G ⧸ K.level.toSubgroup) = QuotientGroup.mk 1 := by
  simp

/-- The representative of a composite is the product of the representatives, up to the subgroup of
the target. -/
theorem mk_rep_comp (f : K ⟶ L) (f' : L ⟶ M) :
    (QuotientGroup.mk (rep (f ≫ f')) : G ⧸ M.level.toSubgroup) =
      QuotientGroup.mk (rep f * rep f') := by
  conv_lhs => rw [← homMk_rep f, ← homMk_rep f', homMk_comp_homMk]
  exact mk_rep_homMk _

variable (G) in
/-- The functor from the compact open subgroups, ordered by inclusion, to the coset spaces. It
sends `K ≤ L` to the projection `G ⧸ K → G ⧸ L`. -/
@[expose, simps]
def projection : CompactOpenSubgroup G ⥤ CosetSpaceCat G where
  obj K := ⟨K⟩
  map f := homMk 1 fun k hk ↦ by simpa using leOfHom f hk
  map_id K := homMk_eq_id (one_mem K) _
  map_comp f g := by simp

end CosetSpaceCat

end TauCeti
