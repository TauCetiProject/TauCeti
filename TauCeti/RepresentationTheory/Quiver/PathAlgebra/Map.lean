/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Quiver.Embedding
public import TauCeti.Combinatorics.Quiver.Prefunctor
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading

/-!
# Path algebras are functorial in the quiver

A prefunctor `φ : Q ⥤q R` pushes a path of `Q` to a path of `R`, hence a basis element of `kQ` to a
basis element of `kR`. Vertex injectivity gives a non-unital algebra homomorphism.
For a bijection on finite vertex sets this extends to an algebra homomorphism
`TauCeti.PathAlgebra.mapAlgHom`. An isomorphism of quivers induces an algebra isomorphism.

A uniform condition sufficient for this construction is that `φ` be bijective on vertices. The
unit of `kQ` is the sum of *all* the vertex idempotents, so surjectivity ensures that their images
sum to the unit of `kR`. Injectivity ensures that two paths which do not meet still do not meet
after mapping, so their product remains zero. Thus `mapAlgHom` assumes vertex bijectivity, which
the intended source of prefunctors — an isomorphism of the underlying graph or quiver — supplies.
There is no condition on arrows. Over a nontrivial coefficient semiring, identifying two parallel
arrows gives an algebra homomorphism with a nontrivial fibre.

## Main definitions

* `Prefunctor.mapTotalPath`: the indexed path obtained by pushing an indexed path along a
  prefunctor.
* `TauCeti.PathAlgebra.mapNonUnitalAlgHom` pushes paths along a vertex injection.
* `TauCeti.PathAlgebra.mapAlgHom`: the algebra homomorphism `kQ →ₐ[k] kR` induced by a prefunctor
  bijective on vertices.
* `TauCeti.PathAlgebra.mapAlgEquiv`: the algebra isomorphism induced by a pair of mutually inverse
  prefunctors.

## Main results

* `TauCeti.PathAlgebra.repr_mapNonUnitalAlgHom` gives the coefficient at an image path
  when the map on paths is injective.
* `TauCeti.PathAlgebra.mapAlgHom_ofPath`, `TauCeti.PathAlgebra.mapAlgHom_vertexIdempotent` and
  `TauCeti.PathAlgebra.mapAlgHom_ofArrow`: the homomorphism on paths, vertex idempotents and
  arrows.
* `TauCeti.PathAlgebra.mapAlgHom_id` and `TauCeti.PathAlgebra.mapAlgHom_comp`: **functoriality**.
* `TauCeti.PathAlgebra.mapAlgHom_mem_gradeBy`: a map is graded for the pulled-back arrow weight.
* `TauCeti.PathAlgebra.mapAlgEquiv_id`, `TauCeti.PathAlgebra.mapAlgEquiv_comp` and
  `TauCeti.PathAlgebra.mapAlgEquiv_symm`: the same laws for the induced isomorphism, together
  with the congruence lemma `TauCeti.PathAlgebra.mapAlgEquiv_congr`.

## References

This is functoriality under quiver isomorphism at the level of the ambient path algebra; the
relation quotients are carried along it in
`TauCeti/RepresentationTheory/Quiver/Zigzag/Isomorphism.lean`.
-/

public section

namespace TauCeti

universe u u' u'' v v' v'' w

end TauCeti

namespace Prefunctor

variable {Q : Type u} {R : Type u'} {S : Type u''} [Quiver.{v} Q] [Quiver.{v'} R] [Quiver.{v''} S]

/-- The indexed path of `R` obtained by pushing an indexed path of `Q` along a prefunctor. This is
the map on the path bases which `TauCeti.PathAlgebra.mapAlgHom` extends. -/
def mapTotalPath (φ : Q ⥤q R) (x : TauCeti.Quiver.TotalPath Q) :
    TauCeti.Quiver.TotalPath R :=
  ⟨φ.obj x.1, φ.obj x.2.1, φ.mapPath x.2.2⟩

/-- Pushing an indexed path along a prefunctor pushes its two endpoints and its path. -/
@[simp]
theorem mapTotalPath_mk (φ : Q ⥤q R) {a b : Q} (p : Quiver.Path a b) :
    φ.mapTotalPath ⟨a, b, p⟩ = ⟨φ.obj a, φ.obj b, φ.mapPath p⟩ := (rfl)

/-- The source of a pushed indexed path is the image of the source. -/
@[simp]
theorem mapTotalPath_fst (φ : Q ⥤q R) (x : TauCeti.Quiver.TotalPath Q) :
    (φ.mapTotalPath x).1 = φ.obj x.1 := (rfl)

/-- The target of a pushed indexed path is the image of the target. -/
@[simp]
theorem mapTotalPath_snd_fst (φ : Q ⥤q R) (x : TauCeti.Quiver.TotalPath Q) :
    (φ.mapTotalPath x).2.1 = φ.obj x.2.1 := (rfl)

/-- Pushing an indexed path along a prefunctor preserves its length. -/
@[simp]
theorem length_mapTotalPath (φ : Q ⥤q R) (x : TauCeti.Quiver.TotalPath Q) :
    (φ.mapTotalPath x).2.2.length = x.2.2.length :=
  φ.length_mapPath x.2.2

/-- Injectivity on vertices and on each outgoing star gives injectivity on indexed paths. -/
theorem mapTotalPath_injective (φ : Q ⥤q R) (hv : Function.Injective φ.obj)
    (hs : ∀ i, Function.Injective (φ.star i)) : Function.Injective φ.mapTotalPath := by
  have h : φ.mapTotalPath = Sigma.map φ.obj φ.pathStar := by rfl
  rw [h]
  exact hv.sigma_map (φ.pathStar_injective hs)

/-- The identity prefunctor leaves an indexed path unchanged. -/
@[simp]
theorem mapTotalPath_id (x : TauCeti.Quiver.TotalPath Q) :
    (Prefunctor.id Q).mapTotalPath x = x := by
  obtain ⟨a, b, p⟩ := x
  rw [mapTotalPath_mk, Prefunctor.mapPath_id]
  rfl

/-- Pushing along a composite of prefunctors is pushing along each in turn. The name follows
`Prefunctor.mapPath_comp_apply`, `Prefunctor.mapPath_comp` being reserved for concatenation. -/
@[simp]
theorem mapTotalPath_comp_apply (φ : Q ⥤q R) (ψ : R ⥤q S) (x : TauCeti.Quiver.TotalPath Q) :
    (φ.comp ψ).mapTotalPath x = ψ.mapTotalPath (φ.mapTotalPath x) := by
  obtain ⟨a, b, p⟩ := x
  rw [mapTotalPath_mk, mapTotalPath_mk, mapTotalPath_mk, Prefunctor.mapPath_comp_apply]
  rfl

end Prefunctor

namespace TauCeti

/-- A quiver embedding is injective on paths with their endpoints. -/
theorem QuiverEmbedding.mapTotalPath_injective {Q : Type u} {R : Type u'}
    [Quiver.{v} Q] [Quiver.{v'} R] (φ : QuiverEmbedding Q R) :
    Function.Injective φ.toPrefunctor.mapTotalPath :=
  φ.toPrefunctor.mapTotalPath_injective φ.obj_injective φ.star_injective

namespace PathAlgebra

section Map

open Prefunctor

variable {Q : Type u} {R : Type u'} {S : Type u''} [Quiver.{v} Q] [Quiver.{v'} R] [Quiver.{v''} S]

variable (k : Type w) [CommSemiring k]

/-- Pushing paths along a prefunctor turns concatenation into concatenation. -/
private theorem ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_comp (φ : Q ⥤q R)
    {a b c : Q} (p : Quiver.Path a b)
    (q : Quiver.Path c a) :
    (ofPath (mapTotalPath φ ⟨a, b, p⟩) : pathAlgebra k R) * ofPath (mapTotalPath φ ⟨c, a, q⟩) =
      ofPath (mapTotalPath φ ⟨c, b, q.comp p⟩) := by
  rw [mapTotalPath_mk, mapTotalPath_mk, ofPath_mul_ofPath_of_comp, mapTotalPath_mk,
    Prefunctor.mapPath_comp]

/-- A prefunctor injective on vertices preserves noncomposability. -/
private theorem ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_not_composable (φ : Q ⥤q R)
    (hφ : Function.Injective φ.obj)
    {x y : Quiver.TotalPath Q} (h : y.2.1 ≠ x.1) :
    (ofPath (mapTotalPath φ x) : pathAlgebra k R) * ofPath (mapTotalPath φ y) = 0 :=
  ofPath_mul_ofPath_of_not_composable fun hc ↦ h (hφ (by
    simpa only [Prefunctor.mapTotalPath_snd_fst, Prefunctor.mapTotalPath_fst] using hc))

/-- A prefunctor injective on vertices induces a multiplicative linear path map.
The image may omit vertices, so the map need not preserve the unit. -/
noncomputable def mapNonUnitalAlgHom (φ : Q ⥤q R) (hφ : Function.Injective φ.obj) :
    pathAlgebra k Q →ₙₐ[k] pathAlgebra k R :=
  liftNonUnitalAlgHom k (fun x ↦ ofPath (mapTotalPath φ x))
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_comp k φ)
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_not_composable k φ hφ)

/-- The induced non-unital map sends each path to its image. -/
@[simp]
theorem mapNonUnitalAlgHom_ofPath (φ : Q ⥤q R) (hφ : Function.Injective φ.obj)
    (p : Quiver.TotalPath Q) :
    mapNonUnitalAlgHom k φ hφ (ofPath p) = ofPath (φ.mapTotalPath p) :=
  liftNonUnitalAlgHom_ofPath k _
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_comp k φ)
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_not_composable k φ hφ) p

/-- Pushing a single path preserves its coefficient. -/
@[simp]
theorem mapNonUnitalAlgHom_single (φ : Q ⥤q R) (hφ : Function.Injective φ.obj)
    (x : Quiver.TotalPath Q) (c : k) :
    mapNonUnitalAlgHom k φ hφ (single x c) = single (mapTotalPath φ x) c := by
  rw [single_eq_smul_ofPath, map_smul, mapNonUnitalAlgHom_ofPath, single_eq_smul_ofPath]

/-- A vertex idempotent maps to the idempotent of its image. -/
@[simp]
theorem mapNonUnitalAlgHom_vertexIdempotent (φ : Q ⥤q R) (hφ : Function.Injective φ.obj)
    (v : Q) :
    mapNonUnitalAlgHom k φ hφ (vertexIdempotent k v) = vertexIdempotent k (φ.obj v) := by
  rw [vertexIdempotent_eq_ofPath, mapNonUnitalAlgHom_ofPath, mapTotalPath_mk,
    Prefunctor.mapPath_nil, vertexIdempotent_eq_ofPath]

/-- An arrow maps to its image under the prefunctor. -/
theorem mapNonUnitalAlgHom_ofArrow (φ : Q ⥤q R) (hφ : Function.Injective φ.obj)
    {a b : Q} (e : a ⟶ b) :
    mapNonUnitalAlgHom k φ hφ (ofArrow e) = ofArrow (φ.map e) := by
  rw [ofArrow_eq_ofPath, mapNonUnitalAlgHom_ofPath, mapTotalPath_mk, Prefunctor.mapPath_toPath,
    ofArrow_eq_ofPath]

/-- An injective map of total paths preserves each coefficient at its image. -/
theorem repr_mapNonUnitalAlgHom (φ : Q ⥤q R) (hφ : Function.Injective φ.obj)
    (hp : Function.Injective φ.mapTotalPath) (x : pathAlgebra k Q) (p : Quiver.TotalPath Q) :
    (pathAlgebraBasis k R).repr (mapNonUnitalAlgHom k φ hφ x) (φ.mapTotalPath p) =
      (pathAlgebraBasis k Q).repr x p := by
  classical
  induction x using PathAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  | single q c =>
    simp only [mapNonUnitalAlgHom_single,
      pathAlgebraBasis_repr_single, Finsupp.single_apply, hp.eq_iff]

/-- The induced homomorphism is injective when distinct paths have distinct images. -/
theorem mapNonUnitalAlgHom_injective (φ : Q ⥤q R) (hφ : Function.Injective φ.obj)
    (hp : Function.Injective φ.mapTotalPath) :
    Function.Injective (mapNonUnitalAlgHom k φ hφ) := by
  intro x y h
  apply (pathAlgebraBasis k Q).repr.injective
  apply Finsupp.ext
  intro p
  rw [← repr_mapNonUnitalAlgHom k φ hφ hp x p, h, repr_mapNonUnitalAlgHom k φ hφ hp]

/-- Equal prefunctors induce equal non-unital homomorphisms. -/
theorem mapNonUnitalAlgHom_congr {φ φ' : Q ⥤q R} (h : φ = φ') (hφ : Function.Injective φ.obj)
    (hφ' : Function.Injective φ'.obj) :
    mapNonUnitalAlgHom k φ hφ = mapNonUnitalAlgHom k φ' hφ' := by
  subst h
  rfl

-- Expose the object projections of identity and composition to use function injectivity.
/-- The identity prefunctor induces the identity on the path algebra. -/
@[simp]
theorem mapNonUnitalAlgHom_id :
    mapNonUnitalAlgHom k (Prefunctor.id Q) (by
      change Function.Injective (id : Q → Q)
      exact Function.injective_id) =
      NonUnitalAlgHom.id k (pathAlgebra k Q) :=
  nonUnitalAlgHom_ext k fun x ↦ by
    rw [mapNonUnitalAlgHom_ofPath, mapTotalPath_id, NonUnitalAlgHom.coe_id, id_eq]

/-- Pushing along a composite is the composite of the two non-unital maps. -/
theorem mapNonUnitalAlgHom_comp (φ : Q ⥤q R) (ψ : R ⥤q S) (hφ : Function.Injective φ.obj)
    (hψ : Function.Injective ψ.obj) :
    mapNonUnitalAlgHom k (φ.comp ψ) (by
      change Function.Injective (ψ.obj ∘ φ.obj)
      exact hψ.comp hφ) =
      (mapNonUnitalAlgHom k ψ hψ).comp (mapNonUnitalAlgHom k φ hφ) :=
  nonUnitalAlgHom_ext k fun x ↦ by
    simp only [NonUnitalAlgHom.comp_apply, mapNonUnitalAlgHom_ofPath, mapTotalPath_comp_apply]

variable [Finite Q] [Finite R] [Finite S]

/-- The images of the trivial paths under a prefunctor bijective on vertices enumerate the vertex
idempotents of the target without repetition, so their sum is its unit. This is the `hone`
hypothesis of
`TauCeti.PathAlgebra.liftAlgHom` for `TauCeti.PathAlgebra.mapAlgHom`. -/
private theorem mapAlgHom_hone (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj) :
    letI := Fintype.ofFinite Q
    ∑ v : Q, (ofPath (mapTotalPath φ ⟨v, v, Quiver.Path.nil⟩) : pathAlgebra k R) = 1 := by
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite R
  rw [one_def]
  refine Fintype.sum_bijective _ hφ _ _ fun v ↦ ?_
  rw [mapTotalPath_mk, Prefunctor.mapPath_nil, vertexIdempotent_eq_single, ofPath_eq_single]

/-- **The algebra homomorphism of path algebras induced by a prefunctor** bijective on vertices: it
sends the basis element of a path to the basis element of the image path. -/
noncomputable def mapAlgHom (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj) :
    pathAlgebra k Q →ₐ[k] pathAlgebra k R :=
  liftAlgHom k (fun x ↦ ofPath (mapTotalPath φ x))
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_comp k φ)
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_not_composable k φ hφ.1) (mapAlgHom_hone k φ hφ)

/-- Forgetting preservation of the unit gives the map for the underlying vertex injection. -/
@[simp]
theorem coe_mapAlgHom (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj) :
    (mapAlgHom k φ hφ : pathAlgebra k Q →ₙₐ[k] pathAlgebra k R) =
      mapNonUnitalAlgHom k φ hφ.1 := by
  rw [mapAlgHom, coe_liftAlgHom, mapNonUnitalAlgHom]

/-- The induced homomorphism sends the basis element of an indexed path to the basis element of the
pushed-forward path. -/
@[simp]
theorem mapAlgHom_ofPath (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj)
    (x : Quiver.TotalPath Q) :
    mapAlgHom k φ hφ (ofPath x) = ofPath (mapTotalPath φ x) :=
  liftAlgHom_ofPath k _
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_comp k φ)
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_not_composable k φ hφ.1)
    (mapAlgHom_hone k φ hφ) x

/-- The induced homomorphism sends a scalar multiple of a basis path to the same scalar multiple of
the pushed-forward basis path. -/
@[simp]
theorem mapAlgHom_single (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj)
    (x : Quiver.TotalPath Q) (c : k) :
    mapAlgHom k φ hφ (single x c) = single (mapTotalPath φ x) c :=
  (liftAlgHom_single k _
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_comp k φ)
    (ofPath_mapTotalPath_mul_ofPath_mapTotalPath_of_not_composable k φ hφ.1)
    (mapAlgHom_hone k φ hφ) x c).trans (by
      rw [ofPath_eq_single, smul_single, mul_one])

/-- The induced homomorphism sends the idempotent of a vertex to the idempotent of the image
vertex. -/
@[simp]
theorem mapAlgHom_vertexIdempotent (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj) (v : Q) :
    mapAlgHom k φ hφ (vertexIdempotent k v) = vertexIdempotent k (φ.obj v) := by
  rw [vertexIdempotent_eq_single, ← ofPath_eq_single, mapAlgHom_ofPath, mapTotalPath_mk,
    Prefunctor.mapPath_nil, ofPath_eq_single, ← vertexIdempotent_eq_single]

/-- Pushing an arrow along `mapAlgHom` carries it to the image arrow. Deliberately not a `simp`
lemma, `TauCeti.PathAlgebra.ofArrow_eq_ofPath` already rewriting its left-hand side. -/
theorem mapAlgHom_ofArrow (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj) {a b : Q} (e : a ⟶ b) :
    mapAlgHom k φ hφ (ofArrow e) = ofArrow (φ.map e) := by
  rw [ofArrow_eq_ofPath, mapAlgHom_ofPath, mapTotalPath_mk, Prefunctor.mapPath_toPath,
    ofArrow_eq_ofPath]

variable {M : Type*} [AddCommMonoid M]

/-- **A prefunctor-induced algebra map is graded for the pulled-back arrow weight.** If an element
is homogeneous for the weight obtained by pulling `wt` back along `φ`, then its image is
homogeneous of the same weight. -/
theorem mapAlgHom_mem_gradeBy (φ : Q ⥤q R) (hφ : Function.Bijective φ.obj)
    (wt : ∀ {a b : R}, (a ⟶ b) → M) {m : M} {x : pathAlgebra k Q}
    (hx : x ∈ gradeBy k (fun e => wt (φ.map e)) m) :
    mapAlgHom k φ hφ x ∈ gradeBy k wt m := by
  rw [gradeBy_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨⟨x, hx⟩, rfl⟩ := hu
      rw [mapAlgHom_ofPath]
      exact ofPath_mem_gradeBy_of_addWeight ((φ.addWeight_mapPath wt x.2.2).trans hx)
  | zero => simp
  | add u v _ _ ihu ihv => rw [map_add]; exact add_mem ihu ihv
  | smul c u _ ih => rw [map_smul]; exact Submodule.smul_mem _ c ih

/-- Equal prefunctors induce equal homomorphisms; the bijectivity hypotheses are propositions, so
they need not be compared. -/
theorem mapAlgHom_congr {φ φ' : Q ⥤q R} (h : φ = φ') (hφ : Function.Bijective φ.obj)
    (hφ' : Function.Bijective φ'.obj) : mapAlgHom k φ hφ = mapAlgHom k φ' hφ' := by
  subst h; rfl

-- The generated object projections of `Prefunctor.id` and `Prefunctor.comp` do not unfold at
-- implicit transparency, so the `change`s below expose the functions handled by the generic API.

/-- **The identity prefunctor induces the identity**. -/
@[simp]
theorem mapAlgHom_id :
    mapAlgHom k (Prefunctor.id Q) (by
      change Function.Bijective (id : Q → Q)
      exact Function.bijective_id) =
      AlgHom.id k (pathAlgebra k Q) :=
  algHom_ext k fun x ↦ by rw [mapAlgHom_ofPath, mapTotalPath_id, AlgHom.id_apply]

/-- **Composition of prefunctors induces composition**. The bijectivity of the composite is that
of the two factors. -/
theorem mapAlgHom_comp (φ : Q ⥤q R) (ψ : R ⥤q S) (hφ : Function.Bijective φ.obj)
    (hψ : Function.Bijective ψ.obj) :
    mapAlgHom k (φ.comp ψ) (by
      change Function.Bijective (ψ.obj ∘ φ.obj)
      exact hψ.comp hφ) =
      (mapAlgHom k ψ hψ).comp (mapAlgHom k φ hφ) :=
  algHom_ext k fun x ↦ by
    rw [mapAlgHom_ofPath, AlgHom.comp_apply, mapAlgHom_ofPath, mapAlgHom_ofPath,
      mapTotalPath_comp_apply]

/-- The composite of the two homomorphisms induced by mutually inverse prefunctors is the
identity. This is the pair of coherence hypotheses of `AlgEquiv.ofAlgHom` for
`TauCeti.PathAlgebra.mapAlgEquiv`. -/
private theorem mapAlgHom_comp_eq_id (φ : Q ⥤q R) (ψ : R ⥤q Q) (hφ : Function.Bijective φ.obj)
    (hψ : Function.Bijective ψ.obj) (hφψ : φ.comp ψ = Prefunctor.id Q) :
    (mapAlgHom k ψ hψ).comp (mapAlgHom k φ hφ) = AlgHom.id k (pathAlgebra k Q) :=
  (mapAlgHom_comp k φ ψ hφ hψ).symm.trans
    ((mapAlgHom_congr k hφψ
      (by
        change Function.Bijective (ψ.obj ∘ φ.obj)
        exact hψ.comp hφ)
      (by
        change Function.Bijective (id : Q → Q)
        exact Function.bijective_id)).trans
      (mapAlgHom_id k))

/-- **The algebra isomorphism of path algebras induced by an isomorphism of quivers**, presented as
a pair of mutually inverse prefunctors. -/
noncomputable def mapAlgEquiv (φ : Q ⥤q R) (ψ : R ⥤q Q) (hφψ : φ.comp ψ = Prefunctor.id Q)
    (hψφ : ψ.comp φ = Prefunctor.id R) : pathAlgebra k Q ≃ₐ[k] pathAlgebra k R :=
  AlgEquiv.ofAlgHom (mapAlgHom k φ (φ.obj_bijective_of_comp_eq_id ψ hφψ hψφ))
    (mapAlgHom k ψ (ψ.obj_bijective_of_comp_eq_id φ hψφ hφψ))
    (mapAlgHom_comp_eq_id k ψ φ _ _ hψφ) (mapAlgHom_comp_eq_id k φ ψ _ _ hφψ)

/-- The induced isomorphism acts as the homomorphism induced by the forward prefunctor. -/
@[simp]
theorem mapAlgEquiv_apply (φ : Q ⥤q R) (ψ : R ⥤q Q) (hφψ : φ.comp ψ = Prefunctor.id Q)
    (hψφ : ψ.comp φ = Prefunctor.id R) (x : pathAlgebra k Q) :
    mapAlgEquiv k φ ψ hφψ hψφ x = mapAlgHom k φ (φ.obj_bijective_of_comp_eq_id ψ hφψ hψφ) x := by
  rw [mapAlgEquiv, AlgEquiv.ofAlgHom_apply]

/-- The inverse of the induced isomorphism acts as the homomorphism induced by the inverse
prefunctor. Deliberately not a `simp` lemma: `TauCeti.PathAlgebra.mapAlgEquiv_symm` followed by
`TauCeti.PathAlgebra.mapAlgEquiv_apply` already rewrites its left-hand side, and `simpNF` rejects
the pair. -/
theorem mapAlgEquiv_symm_apply (φ : Q ⥤q R) (ψ : R ⥤q Q) (hφψ : φ.comp ψ = Prefunctor.id Q)
    (hψφ : ψ.comp φ = Prefunctor.id R) (y : pathAlgebra k R) :
    (mapAlgEquiv k φ ψ hφψ hψφ).symm y =
      mapAlgHom k ψ (ψ.obj_bijective_of_comp_eq_id φ hψφ hφψ) y := by
  rw [mapAlgEquiv, AlgEquiv.ofAlgHom_symm, AlgEquiv.ofAlgHom_apply]

/-- Equal pairs of prefunctors induce equal isomorphisms; the coherence hypotheses are
propositions, so they need not be compared. -/
theorem mapAlgEquiv_congr {φ φ' : Q ⥤q R} {ψ ψ' : R ⥤q Q} (hφ : φ = φ') (hψ : ψ = ψ')
    (hφψ : φ.comp ψ = Prefunctor.id Q) (hψφ : ψ.comp φ = Prefunctor.id R)
    (hφψ' : φ'.comp ψ' = Prefunctor.id Q) (hψφ' : ψ'.comp φ' = Prefunctor.id R) :
    mapAlgEquiv k φ ψ hφψ hψφ = mapAlgEquiv k φ' ψ' hφψ' hψφ' := by
  subst hφ; subst hψ; rfl

/-- **The identity prefunctor induces the identity isomorphism**. -/
@[simp]
theorem mapAlgEquiv_id :
    mapAlgEquiv k (Prefunctor.id Q) (Prefunctor.id Q) (Prefunctor.comp_id (Prefunctor.id Q))
      (Prefunctor.comp_id (Prefunctor.id Q)) = AlgEquiv.refl :=
  algEquiv_ext k fun x ↦ by
    rw [mapAlgEquiv_apply, mapAlgHom_ofPath, mapTotalPath_id]
    rfl

/-- **The inverse isomorphism is the one induced by the reversed pair**. -/
@[simp]
theorem mapAlgEquiv_symm (φ : Q ⥤q R) (ψ : R ⥤q Q) (hφψ : φ.comp ψ = Prefunctor.id Q)
    (hψφ : ψ.comp φ = Prefunctor.id R) :
    (mapAlgEquiv k φ ψ hφψ hψφ).symm = mapAlgEquiv k ψ φ hψφ hφψ :=
  AlgEquiv.ext fun y ↦ by rw [mapAlgEquiv_symm_apply, mapAlgEquiv_apply]

/-- **Composition of prefunctors induces composition of the isomorphisms**. The two inverse laws
of the composite pair are those of the two factor pairs, by
`Prefunctor.comp_comp_comp_eq_id`. -/
theorem mapAlgEquiv_comp (φ : Q ⥤q R) (ψ : R ⥤q Q) (φ' : R ⥤q S) (ψ' : S ⥤q R)
    (hφψ : φ.comp ψ = Prefunctor.id Q) (hψφ : ψ.comp φ = Prefunctor.id R)
    (hφψ' : φ'.comp ψ' = Prefunctor.id R) (hψφ' : ψ'.comp φ' = Prefunctor.id S) :
    mapAlgEquiv k (φ.comp φ') (ψ'.comp ψ) (φ.comp_comp_comp_eq_id ψ φ' ψ' hφψ hφψ')
        (ψ'.comp_comp_comp_eq_id φ' ψ φ hψφ' hψφ) =
      (mapAlgEquiv k φ ψ hφψ hψφ).trans (mapAlgEquiv k φ' ψ' hφψ' hψφ') :=
  algEquiv_ext k fun x ↦ by
    rw [AlgEquiv.trans_apply, mapAlgEquiv_apply, mapAlgEquiv_apply, mapAlgEquiv_apply,
      mapAlgHom_ofPath, mapAlgHom_ofPath, mapAlgHom_ofPath, mapTotalPath_comp_apply]

end Map

end PathAlgebra

end TauCeti
