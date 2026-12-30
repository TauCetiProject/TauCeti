/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import TauCeti.RingTheory.Polynomial.Cyclotomic.DescentIndex
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Intersection

/-!
# Right Kan extension from the cyclotomic descent index

Consider the intersections of the closed sets cut out by the cyclotomic polynomials of
orders dividing a fixed level. The singletons and maximal prime chains suffice to recover
a diagram on these intersections whenever empty intersections give terminal objects and
inclusions preserving the radical induce isomorphisms.

`TauCeti.CyclotomicIndex.isEmpty_or_exists_isInitial` describes the indexing category at
each family. For a family of at least two orders there are two possibilities.

* No vertex contains it. Then the cyclotomic polynomials generate the unit ideal.
* A unique vertex contains it. Passing to this vertex preserves the radical of the ideal,
  even if the family skips some intermediate orders of the prime chain.

`TauCeti.CyclotomicIndex.isPointwiseRightKanExtension` applies this calculation to diagrams
in any ordinary category. In particular, Mathlib's `Functor.limitIsoOfIsRightKanExtension`
then compares the two limits when they exist. This is the indexing calculation for finite
cyclotomic descent. It does not construct an enhanced category of complete modules.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, §2.1, proof of
  Corollary 2.4, p. 15, for the reduction to singletons and prime chains.
-/

public section

open CategoryTheory CategoryTheory.Limits Polynomial

namespace TauCeti.CyclotomicIndex

variable {m : ℕ} {R : Type*} [CommRing R]

/-- An intersection indexed by a nonempty family of divisors outside every vertex is empty
over any coefficient ring. -/
theorem span_image_cyclotomic_eq_top_of_not_subset_vertex {S : Finset ℕ}
    (hne : S.Nonempty) (hdiv : S ⊆ m.divisors) (h : ¬∃ T ∈ vertices m, S ⊆ T) :
    Ideal.span ((fun n ↦ cyclotomic n R) '' (S : Set ℕ)) = ⊤ := by
  exact span_image_cyclotomic_eq_top fun _ _ hp hs ↦
    h (exists_vertex_of_subset_range_mul_pow hne hdiv hp hs)

/-- Adding the remaining orders of the vertex containing two or more orders does not
change the radical of their cyclotomic ideal. -/
theorem radical_span_image_cyclotomic_eq_of_subset_vertex {S T : Finset ℕ}
    (hS : S.Nontrivial) (hT : T ∈ vertices m) (h : S ⊆ T) :
    (Ideal.span ((fun n ↦ cyclotomic n R) '' (S : Set ℕ))).radical =
      (Ideal.span ((fun n ↦ cyclotomic n R) '' (T : Set ℕ))).radical := by
  obtain ⟨p, hp, d, -, -, rfl⟩ := exists_primeChain_of_subset_vertex hS hT h
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hchain : (primeChain m d p : Set ℕ) ⊆ Set.range fun i ↦ d * p ^ i := by
    intro x hx
    obtain ⟨i, -, hi⟩ := mem_primeChain.1 hx
    exact ⟨i, hi⟩
  have hsub := Finset.coe_subset.2 h
  exact (radical_span_image_cyclotomic hp' (hsub.trans hchain) hS.coe).trans
    (radical_span_image_cyclotomic hp' hchain (hS.coe.mono hsub)).symm

/-- Inclusion of the vertices into the poset of nonempty families of divisors. -/
def vertexInclusion (m : ℕ) :
    ↥(vertices m) ⥤ {S : Finset ℕ // S.Nonempty ∧ S ⊆ m.divisors} where
  obj T := ⟨T.val, nonempty_of_mem_vertices T.property, subset_divisors_of_mem_vertices T.property⟩
  map f := homOfLE (leOfHom f : _ ≤ _)

/-- The inclusion keeps the underlying family of divisors. -/
@[simp]
theorem vertexInclusion_obj_val (T : ↥(vertices m)) :
    ((vertexInclusion m).obj T).val = T.val :=
  (rfl)

instance : (vertexInclusion m).Full where
  map_surjective f := ⟨homOfLE (leOfHom f), Subsingleton.elim _ _⟩

instance : (vertexInclusion m).Faithful where
  map_injective _ := Subsingleton.elim _ _

/-- Whenever a nonempty family lies in a vertex, the least such vertex exists and cuts out
the same closed set over every coefficient ring. -/
theorem exists_isLeast_vertex_of_subset {S : Finset ℕ} (hne : S.Nonempty)
    (h : ∃ T ∈ vertices m, S ⊆ T) :
    ∃ T : ↥(vertices m), IsLeast {U : ↥(vertices m) | S ⊆ U.val} T ∧
      (Ideal.span ((fun n ↦ cyclotomic n R) '' (S : Set ℕ))).radical =
      (Ideal.span ((fun n ↦ cyclotomic n R) '' (T.val : Set ℕ))).radical := by
  obtain ⟨T, ht, hst⟩ := h
  obtain ⟨x, hx⟩ := hne
  rcases Finset.eq_singleton_or_nontrivial hx with hs | hs
  · have hx' := subset_divisors_of_mem_vertices ht (hst hx)
    subst S
    exact ⟨⟨{x}, singleton_mem_vertices hx'⟩, ⟨Finset.Subset.refl _, fun _ hu ↦ hu⟩, rfl⟩
  exact ⟨⟨T, ht⟩, ⟨hst, fun U hu ↦ (eq_of_nontrivial_subset hs ht U.property hst hu).le⟩,
    radical_span_image_cyclotomic_eq_of_subset_vertex hs ht hst⟩

/-- The indexing category for the right Kan extension at a family of divisors is either
empty, in which case the corresponding ideal is the unit ideal, or has an initial arrow
preserving the radical. This description is independent of the target of the diagram. -/
theorem isEmpty_or_exists_isInitial (S : {S : Finset ℕ // S.Nonempty ∧ S ⊆ m.divisors}) :
    (IsEmpty (StructuredArrow S (vertexInclusion m)) ∧
      Ideal.span ((fun n ↦ cyclotomic n R) '' (S.val : Set ℕ)) = ⊤) ∨
    ∃ a : StructuredArrow S (vertexInclusion m), Nonempty (IsInitial a) ∧
      (Ideal.span ((fun n ↦ cyclotomic n R) '' (S.val : Set ℕ))).radical =
      (Ideal.span ((fun n ↦ cyclotomic n R) '' (a.right.val : Set ℕ))).radical := by
  by_cases h : ∃ T ∈ vertices m, S.val ⊆ T
  · let least := exists_isLeast_vertex_of_subset (R := R) S.property.1 h
    let T := least.choose
    have hst : S ≤ (vertexInclusion m).obj T := least.choose_spec.1.1
    let a : StructuredArrow S (vertexInclusion m) := StructuredArrow.mk (homOfLE hst)
    have ha : IsInitial a := IsInitial.ofUniqueHom
      (fun b ↦ StructuredArrow.homMk (homOfLE (least.choose_spec.1.2 (leOfHom b.hom)))
        (Subsingleton.elim _ _))
      (fun _ _ ↦ StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _))
    exact .inr ⟨a, ⟨ha⟩, least.choose_spec.2⟩
  · exact .inl ⟨⟨fun a ↦ h ⟨a.right.val, a.right.property, leOfHom a.hom⟩⟩,
      span_image_cyclotomic_eq_top_of_not_subset_vertex S.property.1 S.property.2 h⟩

variable {C : Type*} [Category* C]
  (F : {S : Finset ℕ // S.Nonempty ∧ S ⊆ m.divisors} ⥤ C)

/-- A diagram sending unit ideals to terminal objects and radical-preserving inclusions to
isomorphisms is the pointwise right Kan extension of its restriction to the vertices. -/
noncomputable def isPointwiseRightKanExtension
    (htop : ∀ S, Ideal.span ((fun n ↦ cyclotomic n R) '' (S.val : Set ℕ)) = ⊤ →
      IsTerminal (F.obj S))
    (hrad : ∀ {S T} (f : S ⟶ T),
      (Ideal.span ((fun n ↦ cyclotomic n R) '' (S.val : Set ℕ))).radical =
      (Ideal.span ((fun n ↦ cyclotomic n R) '' (T.val : Set ℕ))).radical → IsIso (F.map f)) :
    (Functor.RightExtension.mk F (𝟙 (vertexInclusion m ⋙ F))).IsPointwiseRightKanExtension := by
  intro S
  let E := Functor.RightExtension.mk F (𝟙 (vertexInclusion m ⋙ F))
  refine Classical.choice ?_
  rcases isEmpty_or_exists_isInitial (R := R) S with ⟨hempty, hunit⟩ | ⟨a, ⟨ha⟩, heq⟩
  · exact ⟨(isLimitEquivIsTerminalOfIsEmpty C (E.coneAt S)).symm (htop S hunit)⟩
  · have hi := hrad a.hom (by rw [vertexInclusion_obj_val]; exact heq)
    exact ⟨(limitOfDiagramInitial ha _).ofPointIso (t := E.coneAt S) (i := by
      -- The universal lift is the leg at the initial arrow, with identity counit.
      change IsIso (F.map a.hom ≫ 𝟙 _)
      rwa [Category.comp_id])⟩

end TauCeti.CyclotomicIndex
