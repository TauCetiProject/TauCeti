/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Embedding
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Monomial.Basic

/-!
# Removing zero vertices and arrows from a quiver presentation

A vertex or arrow survives when its generator lies outside the ideal of relations.
An arrow can vanish even when both endpoints survive, so `SurvivingQuiver.inclusion`
is a `QuiverEmbedding` whose image need not be full.

The induced map `SurvivingQuiver.push` is injective and preserves path coefficients.
Over a nontrivial commutative ring, deleting a vertex leaves its idempotent outside the
image and changes the unit. For a two-sided ideal, every path with nonzero class lifts
to the surviving quiver. Hence the composite `SurvivingQuiver.presentation` with the
quotient map is surjective and preserves the unit.
Its kernel gives the new relations, and `SurvivingQuiver.quotientEquiv` identifies the
two presented algebras.

Use `SurvivingQuiver.presentation_ofArrow` to compute the image of a surviving arrow and
`SurvivingQuiver.quotientEquiv_symm_mk_ofArrow` to pull its class back to the smaller quiver.
-/

public section

namespace TauCeti.PathAlgebra

universe u v w

variable {k : Type w} {Q : Type u} [Quiver.{v} Q] [Finite Q]

section
variable [Semiring k]

/-- The subquiver consisting of the vertices and arrows outside the ideal of relations. -/
@[expose] def SurvivingQuiver (I : Ideal (pathAlgebra k Q)) :=
  {i : Q // vertexIdempotent k i ∉ I}

namespace SurvivingQuiver

variable (I : Ideal (pathAlgebra k Q))

instance : Finite (SurvivingQuiver I) := by
  unfold SurvivingQuiver
  infer_instance

instance : Quiver.{v} (SurvivingQuiver I) where
  Hom i j := {a : Subtype.val i ⟶ Subtype.val j // (ofArrow a : pathAlgebra k Q) ∉ I}

/-- Forget the survival proofs on the vertices and arrows. -/
@[expose] def inclusion : QuiverEmbedding (SurvivingQuiver I) Q where
  obj i := Subtype.val i
  map a := Subtype.val a
  obj_injective := Subtype.val_injective
  map_injective {_ _} := Subtype.val_injective

@[simp]
theorem inclusion_obj (i : SurvivingQuiver I) : (inclusion I).obj i = Subtype.val i := by rfl

@[simp]
theorem inclusion_map {i j : SurvivingQuiver I} (a : i ⟶ j) :
    (inclusion I).map a = Subtype.val a := by rfl

/-- The included vertex survives modulo the relations. -/
theorem vertexIdempotent_notMem (i : SurvivingQuiver I) :
    vertexIdempotent k ((inclusion I).obj i) ∉ I := by
  rw [inclusion_obj]
  exact i.property

/-- The included arrow survives modulo the relations. -/
theorem ofArrow_notMem {i j : SurvivingQuiver I} (a : i ⟶ j) :
    ofArrow ((inclusion I).map a) ∉ I := by
  rw [inclusion_map]
  exact a.property

private theorem inclusion_mapTotalPath_injective :
    Function.Injective (inclusion I).toPrefunctor.mapTotalPath :=
  (inclusion I).toPrefunctor.mapTotalPath_injective (inclusion I).obj_injective
    (inclusion I).star_injective

variable [I.IsTwoSided]

/-- Every path outside the ideal lifts to the surviving quiver. -/
theorem exists_mapTotalPath_eq_of_ofPath_notMem {p : Quiver.TotalPath Q} (hp : ofPath p ∉ I) :
    ∃ q, (inclusion I).toPrefunctor.mapTotalPath q = p := by
  obtain ⟨i, j, p⟩ := p
  induction p with
  | nil =>
    rw [← vertexIdempotent_eq_ofPath] at hp
    refine ⟨⟨⟨i, hp⟩, ⟨i, hp⟩, .nil⟩, ?_⟩
    -- `erw` reduces the included endpoints to i in the dependent type of the trivial path.
    erw [Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_nil, inclusion_obj]
  | @cons j l p a ih =>
    rw [← ofArrow_mul_ofPath] at hp
    have ha : (ofArrow a : pathAlgebra k Q) ∉ I := fun h => hp (I.mul_mem_right _ h)
    have hl : vertexIdempotent k l ∉ I := fun h =>
      ha (by simpa only [vertexIdempotent_mul_ofArrow_self] using I.mul_mem_right (ofArrow a) h)
    obtain ⟨⟨s, t, q⟩, he⟩ := ih (fun h => hp (I.mul_mem_left _ h))
    rw [Prefunctor.mapTotalPath_mk] at he
    obtain ⟨s, hs⟩ := s
    obtain ⟨t, ht⟩ := t
    -- Expose both indices so that elimination also transports the last arrow.
    change (⟨s, t, (inclusion I).toPrefunctor.mapPath q⟩ : Quiver.TotalPath Q) = _ at he
    cases he
    refine ⟨⟨⟨i, hs⟩, ⟨l, hl⟩, q.cons ⟨a, ha⟩⟩, ?_⟩
    -- The mapped arrow has endpoints indexed by inclusion.obj. Both the rewrite and
    -- the final equality reduce those endpoints to the underlying vertices i and l.
    erw [Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_cons, inclusion_map]
    rfl

end SurvivingQuiver

end

namespace SurvivingQuiver

section
variable [CommSemiring k] (I : Ideal (pathAlgebra k Q))

/-- The multiplicative inclusion on path bases. -/
noncomputable def push : pathAlgebra k (SurvivingQuiver I) →ₙₐ[k] pathAlgebra k Q :=
  mapNonUnitalAlgHom k (inclusion I).toPrefunctor (inclusion I).obj_injective

@[simp]
theorem push_ofPath (p : Quiver.TotalPath (SurvivingQuiver I)) :
    push I (ofPath p) = ofPath ((inclusion I).toPrefunctor.mapTotalPath p) := by
  rw [push, mapNonUnitalAlgHom_ofPath]

@[simp]
theorem push_vertexIdempotent (i : SurvivingQuiver I) :
    push I (vertexIdempotent k i) = vertexIdempotent k (Subtype.val i) := by
  rw [push, mapNonUnitalAlgHom_vertexIdempotent, inclusion_obj]

theorem push_ofArrow {i j : SurvivingQuiver I} (a : i ⟶ j) :
    push I (ofArrow a) = ofArrow ((inclusion I).map a) := by
  rw [push, mapNonUnitalAlgHom_ofArrow]

/-- Distinct linear combinations of surviving paths have distinct images. -/
theorem push_injective : Function.Injective (push I) := by
  rw [push]
  exact mapNonUnitalAlgHom_injective k _ _ (inclusion_mapTotalPath_injective I)

/-- The coefficient of an included path is unchanged. -/
@[simp]
theorem repr_push (x : pathAlgebra k (SurvivingQuiver I))
    (p : Quiver.TotalPath (SurvivingQuiver I)) :
    (pathAlgebraBasis k Q).repr (push I x) ((inclusion I).toPrefunctor.mapTotalPath p) =
      (pathAlgebraBasis k (SurvivingQuiver I)).repr x p := by
  rw [push, repr_mapNonUnitalAlgHom k _ _ (inclusion_mapTotalPath_injective I)]

end

variable [CommRing k] (I : Ideal (pathAlgebra k Q)) [I.IsTwoSided]

private theorem mk_comp_push_apply (x : pathAlgebra k (SurvivingQuiver I)) :
    ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (push I).toLinearMap) x =
      Ideal.Quotient.mk I (push I x) := by
  rw [LinearMap.comp_apply, AlgHom.coe_toLinearMap, NonUnitalAlgHom.coe_toLinearMap,
    Ideal.Quotient.mkₐ_eq_mk]

private theorem mk_comp_push_surjective :
    Function.Surjective (fun x => Ideal.Quotient.mk I (push I x)) := by
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  dsimp only
  induction x using PathAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [map_zero]⟩
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, map_add, hu, hv, map_add]⟩
  | single p c =>
    rw [single_eq_smul_ofPath]
    by_cases h : (ofPath p : pathAlgebra k Q) ∈ I
    · exact ⟨0, by rw [map_zero, map_zero, Ideal.Quotient.eq_zero_iff_mem.mpr
        (Submodule.smul_of_tower_mem I c h)]⟩
    obtain ⟨q, hq⟩ := exists_mapTotalPath_eq_of_ofPath_notMem I h
    exact ⟨c • ofPath q, by rw [map_smul, push_ofPath, hq]⟩

/-- The algebra homomorphism from the surviving path algebra to the original
quotient sending each path to the class of its inclusion. -/
noncomputable def presentation :
    pathAlgebra k (SurvivingQuiver I) →ₐ[k] pathAlgebra k Q ⧸ I :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ k I).toLinearMap.comp (push I).toLinearMap) (by
    obtain ⟨x, hx⟩ := mk_comp_push_surjective I 1
    dsimp only at hx
    -- A surjective multiplicative map preserves one, even if the inclusion does not.
    rw [mk_comp_push_apply]
    calc
      _ = Ideal.Quotient.mk I (push I 1) * Ideal.Quotient.mk I (push I x) := by
        rw [hx, mul_one]
      _ = 1 := by rw [← map_mul, ← map_mul, one_mul, hx]) (by
    intro x y
    -- Expand the linear composite to use multiplicativity of the quotient map.
    simp only [mk_comp_push_apply, map_mul])

/-- The underlying map is the inclusion followed by the quotient map. -/
@[simp]
theorem presentation_apply (x : pathAlgebra k (SurvivingQuiver I)) :
    presentation I x = Ideal.Quotient.mk I (push I x) := by
  rw [← AlgHom.coe_toLinearMap, presentation, AlgHom.toLinearMap_ofLinearMap, mk_comp_push_apply]

/-- Every quotient class has a representative supported on the smaller quiver. -/
theorem presentation_surjective : Function.Surjective (presentation I) := by
  intro z
  obtain ⟨x, hx⟩ := mk_comp_push_surjective I z
  exact ⟨x, (presentation_apply I x).trans hx⟩

theorem presentation_ofPath (p : Quiver.TotalPath (SurvivingQuiver I)) :
    presentation I (ofPath p) =
      Ideal.Quotient.mk I (ofPath ((inclusion I).toPrefunctor.mapTotalPath p)) := by
  rw [presentation_apply, push_ofPath]

theorem presentation_ofArrow {i j : SurvivingQuiver I} (a : i ⟶ j) :
    presentation I (ofArrow a) = Ideal.Quotient.mk I (ofArrow ((inclusion I).map a)) := by
  rw [presentation_apply, push_ofArrow]

/-- Relations on the surviving quiver, pulled back from the original presentation. -/
noncomputable def ideal : Ideal (pathAlgebra k (SurvivingQuiver I)) :=
  RingHom.ker (presentation I).toRingHom

instance : (ideal I).IsTwoSided := by
  unfold ideal
  infer_instance

/-- The surviving relations are the kernel of the presentation. -/
theorem ker_presentation : RingHom.ker (presentation I).toRingHom = ideal I := by rfl

/-- Relations can be tested after inclusion in the original path algebra. -/
@[simp]
theorem mem_ideal {x : pathAlgebra k (SurvivingQuiver I)} :
    x ∈ ideal I ↔ push I x ∈ I := by
  rw [← ker_presentation, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, presentation_apply, Ideal.Quotient.eq_zero_iff_mem]

theorem ofPath_mem_ideal {p : Quiver.TotalPath (SurvivingQuiver I)} :
    ofPath p ∈ ideal I ↔ ofPath ((inclusion I).toPrefunctor.mapTotalPath p) ∈ I := by
  rw [mem_ideal, push_ofPath]

/-- Removing zero generators leaves the presented algebra unchanged. -/
noncomputable def quotientEquiv :
    (pathAlgebra k (SurvivingQuiver I) ⧸ ideal I) ≃ₐ[k] pathAlgebra k Q ⧸ I :=
  Ideal.quotientKerAlgEquivOfSurjective (f := presentation I) (presentation_surjective I)

@[simp]
theorem quotientEquiv_mk (x : pathAlgebra k (SurvivingQuiver I)) :
    quotientEquiv I (Ideal.Quotient.mk (ideal I) x) = Ideal.Quotient.mk I (push I x) := by
  rw [← presentation_apply]
  exact Ideal.quotientKerAlgEquivOfSurjective_mk (f := presentation I) _ x

@[simp]
theorem quotientEquiv_symm_mk_push (x : pathAlgebra k (SurvivingQuiver I)) :
    (quotientEquiv I).symm (Ideal.Quotient.mk I (push I x)) = Ideal.Quotient.mk (ideal I) x := by
  rw [AlgEquiv.symm_apply_eq, quotientEquiv_mk]

@[simp]
theorem quotientEquiv_symm_mk_ofPath (p : Quiver.TotalPath (SurvivingQuiver I)) :
    (quotientEquiv I).symm
        (Ideal.Quotient.mk I (ofPath ((inclusion I).toPrefunctor.mapTotalPath p))) =
      Ideal.Quotient.mk (ideal I) (ofPath p) := by
  rw [← push_ofPath I p, quotientEquiv_symm_mk_push]

theorem quotientEquiv_symm_mk_ofArrow {i j : SurvivingQuiver I} (a : i ⟶ j) :
    (quotientEquiv I).symm (Ideal.Quotient.mk I (ofArrow ((inclusion I).map a))) =
      Ideal.Quotient.mk (ideal I) (ofArrow a) := by
  rw [← push_ofArrow I a, quotientEquiv_symm_mk_push]

@[simp]
theorem quotientEquiv_symm_mk_vertexIdempotent (i : SurvivingQuiver I) :
    (quotientEquiv I).symm (Ideal.Quotient.mk I (vertexIdempotent k (Subtype.val i))) =
      Ideal.Quotient.mk (ideal I) (vertexIdempotent k i) := by
  rw [← push_vertexIdempotent I i, quotientEquiv_symm_mk_push]

variable {I}

/-- Pulling the relations back along the inclusion preserves monomiality. -/
theorem isMonomialIdeal_ideal (h : IsMonomialIdeal I) : IsMonomialIdeal (ideal I) := by
  apply isMonomialIdeal_def.mpr
  intro x hx p hp
  rw [ofPath_mem_ideal]
  exact h.mem_iff.mp ((mem_ideal I).mp hx) _ (by rwa [repr_push])

/-- The two-arrow relations are exactly the original ones on surviving arrows. -/
theorem ofArrow_mul_ofArrow_mem_ideal {i j l : SurvivingQuiver I} (a : i ⟶ j) (b : j ⟶ l) :
    ofArrow b * ofArrow a ∈ ideal I ↔
      ofArrow ((inclusion I).map b) * ofArrow ((inclusion I).map a) ∈ I := by
  rw [mem_ideal, map_mul, push_ofArrow, push_ofArrow]

/-- No vertex or arrow in the smaller quiver is a relation. -/
theorem two_le_length_of_mem {p : Quiver.TotalPath (SurvivingQuiver I)}
    (hp : ofPath p ∈ ideal I) : 2 ≤ p.2.2.length := by
  rw [ofPath_mem_ideal] at hp
  obtain ⟨i, j, p⟩ := p
  rw [Prefunctor.mapTotalPath_mk] at hp
  cases p with
  | nil =>
    exact False.elim (vertexIdempotent_notMem I i (by
      rw [vertexIdempotent_eq_ofPath, ← Prefunctor.mapPath_nil]
      exact hp))
  | cons p a =>
    cases p with
    | nil =>
      exact False.elim (ofArrow_notMem I a (by
        rw [ofArrow_eq_ofPath, ← Prefunctor.mapPath_toPath]
        exact hp))
    | cons => simp [_root_.Quiver.Path.length_cons]

end SurvivingQuiver

end TauCeti.PathAlgebra
