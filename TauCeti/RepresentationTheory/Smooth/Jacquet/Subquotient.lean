/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
public import TauCeti.RepresentationTheory.Subrepresentation.Comap
public import TauCeti.RepresentationTheory.Subrepresentation.Quotient
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# Filtrations of Jacquet modules

Let `N` be a normal subgroup of a topological group `P`, let `φ : M → P` be a continuous
homomorphism, and let `V` be a smooth representation of `P`. The image of a subrepresentation `S` of
`V` in the Jacquet module `V_N` is a subrepresentation for `M`. A filtration of `V` therefore gives
a filtration of `V_N`. This file computes its graded pieces: if `N` is exhausted by compact
subgroups of pro-order invertible in the coefficient ring, the piece of `V_N` for two
subrepresentations `S ⊆ T` of `V` is the Jacquet module of `T ⧸ S`.

This is the exactness of the functor `V ↦ V_N`, in a form that does not mention the Jacquet modules
of `S` and `T`. That form is needed for the restriction to `P` of a representation of a larger
group: its filtration by supports consists of subrepresentations, and only the graded pieces are
known.

## Main definitions

* `TauCeti.SmoothRep.jacquetImage`: the image of a subrepresentation in the Jacquet module.
* `TauCeti.SmoothRep.jacquetImageSubquotientEquiv`: a subquotient of the Jacquet module is the
  Jacquet module of the subquotient.

## Main results

* `TauCeti.SmoothRep.toSubmodule_jacquetImage`: the image as a submodule.
* `TauCeti.SmoothRep.mk_mem_jacquetImage_iff`: a class lies in the image of `S` exactly when it has
  a representative in `S`.
* `TauCeti.SmoothRep.mk_mem_jacquetImage_iff_mk_mem_coinvariantsKer`: this holds exactly when the
  class of the vector in `V ⧸ S` vanishes in the coinvariants of `V ⧸ S`.
* `TauCeti.SmoothRep.map_mem_jacquetImage`: the images are functorial in the representation.
* `TauCeti.SmoothRep.jacquetImageSubquotientEquiv_mk`: the isomorphism on classes.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §1.9, p. 445 (exactness).
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), Proposition 3.2.3.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe w u v v'

variable {A : Type u} [CommRing A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M]
  (N : Subgroup P) [N.Normal] (φ : M →ₜ* P) {V : SmoothRep.{w} A P}

/-! By definition of `jacquetFunctor`, the space of `(jacquetFunctor A N φ).obj V` is the space of
coinvariants of `V.obj.ρ.comp N.subtype`. The statements below use this to regard a class
`Coinvariants.mk _ v` as a vector of the Jacquet module. -/

/-- The image in the Jacquet module `V_N` of a subrepresentation `S` of `V`, as a subrepresentation
for the action of `M` through `φ : M → P`. -/
noncomputable def jacquetImage (S : Subrepresentation V.obj.ρ) :
    Subrepresentation ((jacquetFunctor A N φ).obj V).obj.ρ where
  toSubmodule := S.toSubmodule.map (Coinvariants.mk (V.obj.ρ.comp N.subtype))
  apply_mem_toSubmodule m x hx := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨_, S.apply_mem_toSubmodule (φ m) hv, (jacquetFunctor_obj_obj_ρ_apply_mk N φ V m v).symm⟩

variable {N φ} {S T : Subrepresentation V.obj.ρ}

variable (N φ S) in
/-- As a submodule, the image of `S` is the image under the projection of `V` onto `V_N`. -/
@[simp]
theorem toSubmodule_jacquetImage : (jacquetImage N φ S).toSubmodule =
    S.toSubmodule.map (Coinvariants.mk (V.obj.ρ.comp N.subtype)) :=
  (rfl)

/-- The image of `S` consists of the classes of the vectors of `S`. -/
@[simp]
theorem mem_jacquetImage_iff {x : ((jacquetFunctor A N φ).obj V).obj} :
    x ∈ jacquetImage N φ S ↔ ∃ v ∈ S, Coinvariants.mk (V.obj.ρ.comp N.subtype) v = x :=
  Iff.rfl

/-- The class of a vector of `S` lies in the image of `S`. -/
theorem mk_mem_jacquetImage {v : V.obj} (hv : v ∈ S) :
    (Coinvariants.mk (V.obj.ρ.comp N.subtype) v : ((jacquetFunctor A N φ).obj V).obj) ∈
      jacquetImage N φ S :=
  mem_jacquetImage_iff.2 ⟨v, hv, rfl⟩

/-- The class of `v` lies in the image of `S` exactly when `v` is congruent to a vector of `S`
modulo the kernel `V(N)` of the projection onto the Jacquet module. -/
theorem mk_mem_jacquetImage_iff {v : V.obj} :
    (Coinvariants.mk (V.obj.ρ.comp N.subtype) v : ((jacquetFunctor A N φ).obj V).obj) ∈
      jacquetImage N φ S ↔ ∃ u ∈ S, v - u ∈ Coinvariants.ker (V.obj.ρ.comp N.subtype) := by
  refine mem_jacquetImage_iff.trans (exists_congr fun u ↦ and_congr_right fun _ ↦ ?_)
  rw [eq_comm]
  exact Coinvariants.mk_eq_iff _

/-- The class of `v` lies in the image of `S` exactly when the class of `v` in `V ⧸ S` vanishes in
the coinvariants of `N`. This is the right exactness of the coinvariants. -/
theorem mk_mem_jacquetImage_iff_mk_mem_coinvariantsKer {v : V.obj} :
    (Coinvariants.mk (V.obj.ρ.comp N.subtype) v : ((jacquetFunctor A N φ).obj V).obj) ∈
      jacquetImage N φ S ↔
        (Submodule.Quotient.mk v : _ ⧸ S.toSubmodule) ∈
          Coinvariants.ker (S.quotient.comp N.subtype) := by
  have h := (S.mkQ.res N.subtype).ker_coinvariantsMap_of_surjective
    (by rw [IntertwiningMap.coe_res]; exact S.mkQ_surjective)
  rw [IntertwiningMap.toLinearMap_res, Subrepresentation.toLinearMap_mkQ, Submodule.ker_mkQ] at h
  refine mem_jacquetImage_iff.trans (Submodule.mem_map.symm.trans ?_)
  rw [← h, LinearMap.mem_ker, Coinvariants.map_mk, IntertwiningMap.coe_res,
    Subrepresentation.coe_mkQ, Submodule.mkQ_apply, Coinvariants.mk_eq_zero]

variable (N φ) in
/-- A larger subrepresentation has a larger image in the Jacquet module. -/
theorem jacquetImage_mono : Monotone (jacquetImage N φ (V := V)) := fun _ _ h _ hx ↦
  let ⟨v, hv, e⟩ := mem_jacquetImage_iff.1 hx
  mem_jacquetImage_iff.2 ⟨v, h hv, e⟩

/-- If a morphism `f : V → W` maps `S` into a subrepresentation `S'` of `W`, the map of Jacquet
modules given by `f` maps the image of `S` into the image of `S'`. -/
theorem map_mem_jacquetImage {W : SmoothRep.{w} A P} {S' : Subrepresentation W.obj.ρ} {f : V ⟶ W}
    (hf : ∀ v ∈ S, f.hom.hom v ∈ S') {x : ((jacquetFunctor A N φ).obj V).obj}
    (hx : x ∈ jacquetImage N φ S) :
    ((jacquetFunctor A N φ).map f).hom.hom x ∈ jacquetImage N φ S' := by
  obtain ⟨v, hv, rfl⟩ := mem_jacquetImage_iff.1 hx
  rw [jacquetFunctor_map_hom_hom_apply_mk]
  exact mk_mem_jacquetImage (hf v hv)

variable (N φ) in
/-- The image of the zero subrepresentation is zero. -/
@[simp]
theorem jacquetImage_bot : jacquetImage N φ (⊥ : Subrepresentation V.obj.ρ) = ⊥ :=
  Subrepresentation.toSubmodule_injective <|
    (toSubmodule_jacquetImage N φ ⊥).trans (Submodule.map_bot _)

variable (N φ) in
/-- The image of `V` is the whole Jacquet module. -/
@[simp]
theorem jacquetImage_top : jacquetImage N φ (⊤ : Subrepresentation V.obj.ρ) = ⊤ :=
  eq_top_iff.2 fun x _ ↦
    let ⟨v, e⟩ := Coinvariants.mk_surjective (V.obj.ρ.comp N.subtype) x
    mem_jacquetImage_iff.2 ⟨v, Subrepresentation.mem_top, e⟩

section Subquotient

variable {W : SmoothRep.{w} A P} (e : (S.comap T.subtype).quotient.Equiv W.obj.ρ)

-- By definition (`resFunctor_obj_obj`) the representation of `(resFunctor A φ).obj W`, the source
-- of `jacquetMk`, is `W.obj.ρ.comp φ`, the target of `f.res φ`.
variable (N φ) in
/-- The map `u ↦ [f u]` to the Jacquet module of `W`, for an intertwining map `f` to `W`. -/
private noncomputable def jacquetMkComp {U : Type*} [AddCommGroup U] [Module A U]
    {τ : Representation A P U} {W : SmoothRep.{w} A P} (f : τ.IntertwiningMap W.obj.ρ) :
    IntertwiningMap (τ.comp (φ : M →* P)) ((jacquetFunctor A N φ).obj W).obj.ρ :=
  (jacquetMk A N φ W).hom.hom.comp (f.res (φ : M →* P))

private theorem jacquetMkComp_apply {U : Type*} [AddCommGroup U] [Module A U]
    {τ : Representation A P U} {W : SmoothRep.{w} A P} (f : τ.IntertwiningMap W.obj.ρ) (u : U) :
    jacquetMkComp N φ f u = Coinvariants.mk (W.obj.ρ.comp N.subtype) (f u) :=
  (IntertwiningMap.comp_apply ..).trans <| (jacquetMk_hom_hom_apply N φ W _).trans <|
    congrArg (Coinvariants.mk (W.obj.ρ.comp N.subtype))
      (congrFun (IntertwiningMap.coe_res f (φ : M →* P)) u)

/-- The map `v ↦ [e [v]]` from `T` onto the Jacquet module of `W ≅ T ⧸ (S ∩ T)`. -/
private noncomputable def subquotientMap : IntertwiningMap (T.toRepresentation.comp (φ : M →* P))
    ((jacquetFunctor A N φ).obj W).obj.ρ :=
  jacquetMkComp N φ (e.toIntertwiningMap.comp (S.comap T.subtype).mkQ)

private theorem subquotientMap_apply (v : T.toSubmodule) :
    subquotientMap (N := N) (φ := φ) e v =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (e (Submodule.Quotient.mk v)) := by
  rw [subquotientMap, jacquetMkComp_apply, IntertwiningMap.comp_apply, Subrepresentation.coe_mkQ,
    Submodule.mkQ_apply, Equiv.coe_toIntertwiningMap]

/-- The map `v ↦ [[v]]` from `T` onto the subquotient of the Jacquet module of `V` given by the
images of `S` and `T`. -/
private noncomputable def imageMap : IntertwiningMap (T.toRepresentation.comp (φ : M →* P))
    ((jacquetImage N φ S).comap (jacquetImage N φ T).subtype).quotient :=
  ((jacquetImage N φ S).comap (jacquetImage N φ T).subtype).mkQ.comp <|
    (jacquetMkComp N φ T.subtype).codRestrict (jacquetImage N φ T) fun v ↦ by
      rw [jacquetMkComp_apply, Subrepresentation.coe_subtype]
      exact mk_mem_jacquetImage v.property

private theorem imageMap_apply (v : T.toSubmodule) :
    imageMap (N := N) (φ := φ) (S := S) v = Submodule.Quotient.mk
      ⟨Coinvariants.mk (V.obj.ρ.comp N.subtype) v.val, mk_mem_jacquetImage v.property⟩ := by
  rw [imageMap, IntertwiningMap.comp_apply, Subrepresentation.coe_mkQ, Submodule.mkQ_apply]
  exact congrArg Submodule.Quotient.mk
    (Subtype.ext ((IntertwiningMap.codRestrict_apply_coe ..).trans <|
      (jacquetMkComp_apply _ v).trans (by rw [Subrepresentation.coe_subtype])))

private theorem subquotientMap_surjective :
    Function.Surjective (subquotientMap (N := N) (φ := φ) e) := fun x ↦ by
  obtain ⟨w, rfl⟩ := Coinvariants.mk_surjective (W.obj.ρ.comp N.subtype) x
  obtain ⟨y, rfl⟩ := EquivLike.surjective e w
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨v, subquotientMap_apply e v⟩

private theorem imageMap_surjective :
    Function.Surjective (imageMap (N := N) (φ := φ) (S := S) (T := T)) := fun x ↦ by
  obtain ⟨⟨_, v, hv, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨⟨v, hv⟩, imageMap_apply _⟩

variable {ι : Type*} {K : ι → Subgroup P} [∀ i, CompactSpace (K i)]

/-- The two maps out of `T` have the same kernel. By Jacquet's lemma the coinvariants of
`W ≅ T ⧸ (S ∩ T)` embed in those of `V ⧸ S`, so that both kernels consist of the `v` whose class in
`V ⧸ S` vanishes in the coinvariants. -/
private theorem ker_subquotientMap_eq (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) :
    (subquotientMap (N := N) (φ := φ) e).ker =
      (imageMap (N := N) (φ := φ) (S := S) (T := T)).ker := by
  -- `j : W → V ⧸ S` sends `e [v]` to `[v]`
  let p : T.toRepresentation.IntertwiningMap S.quotient := S.mkQ.comp T.subtype
  have hp (v : T.toSubmodule) : p v = Submodule.Quotient.mk v.val := by
    rw [IntertwiningMap.comp_apply, Subrepresentation.coe_mkQ, Subrepresentation.coe_subtype,
      Submodule.mkQ_apply]
  have hpS : LinearMap.ker p.toLinearMap = (S.comap T.subtype).toSubmodule := by
    rw [IntertwiningMap.comp_toLinearMap, LinearMap.ker_comp, Subrepresentation.toLinearMap_mkQ,
      Submodule.ker_mkQ, Subrepresentation.toSubmodule_comap]
  let j₀ := (S.comap T.subtype).liftQ p hpS.ge
  have hj₀ : Function.Injective j₀ := by
    rw [← IntertwiningMap.coe_toLinearMap, ← LinearMap.ker_eq_bot,
      Subrepresentation.toLinearMap_liftQ]
    exact Submodule.ker_liftQ_eq_bot _ _ _ hpS.le
  let j : W.obj.ρ.IntertwiningMap S.quotient := j₀.comp e.symm.toIntertwiningMap
  have hj_apply (x : W.obj) : j x = j₀ (e.symm x) := by
    rw [IntertwiningMap.comp_apply, Equiv.coe_toIntertwiningMap]
  have hj : Function.Injective j := fun x y h ↦
    EquivLike.injective e.symm (hj₀ (by rwa [hj_apply, hj_apply] at h))
  have hje (v : T.toSubmodule) : j (e (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v.val := by
    rw [hj_apply, e.symm_apply_apply, Subrepresentation.liftQ_mk, hp]
  refine SetLike.ext fun v ↦ ?_
  calc v ∈ (subquotientMap (N := N) (φ := φ) e).ker
      ↔ e (Submodule.Quotient.mk v) ∈ Coinvariants.ker (W.obj.ρ.comp N.subtype) := by
        rw [IntertwiningMap.mem_ker, subquotientMap_apply]
        exact Coinvariants.mk_eq_zero _
    _ ↔ Submodule.Quotient.mk v.val ∈ Coinvariants.ker (S.quotient.comp N.subtype) := by
        rw [← j.apply_mem_coinvariantsKer_iff_of_injective hj hK hN hA, hje]
    _ ↔ (⟨Coinvariants.mk (V.obj.ρ.comp N.subtype) v.val, mk_mem_jacquetImage v.property⟩ :
          (jacquetImage N φ T).toSubmodule) ∈
            (jacquetImage N φ S).comap (jacquetImage N φ T).subtype := by
        rw [Subrepresentation.mem_comap, Subrepresentation.coe_subtype]
        exact mk_mem_jacquetImage_iff_mk_mem_coinvariantsKer.symm
    _ ↔ v ∈ (imageMap (N := N) (φ := φ) (S := S) (T := T)).ker := by
        rw [IntertwiningMap.mem_ker, imageMap_apply]
        exact (Submodule.Quotient.mk_eq_zero _).symm

variable (N φ) in
/-- **Subquotients of a Jacquet module.** Let `N` be the directed union of compact subgroups of
pro-order invertible in `A`. Let `S` and `T` be subrepresentations of `V`, and let `e` be an
isomorphism of `T ⧸ (S ∩ T)` with a smooth representation `W`. Then the corresponding subquotient of
`V_N`, which is the image of `T` modulo the part lying in the image of `S`, is the Jacquet module
of `W`. For `S ≤ T` this is the graded piece of the filtration of `V_N` induced by `S ≤ T`. -/
noncomputable def jacquetImageSubquotientEquiv (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) :
    ((jacquetImage N φ S).comap (jacquetImage N φ T).subtype).quotient.Equiv
      ((jacquetFunctor A N φ).obj W).obj.ρ :=
  (IntertwiningMap.equivOfSurjectiveOfKerEq _ _ (subquotientMap_surjective e) imageMap_surjective
    (ker_subquotientMap_eq e hK hN hA)).symm

/-- The isomorphism sends the class of `[v]`, for `v` in `T`, to the class of `e [v]`. -/
@[simp]
theorem jacquetImageSubquotientEquiv_mk (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) (v : T.toSubmodule) :
    jacquetImageSubquotientEquiv N φ e hK hN hA (Submodule.Quotient.mk
      ⟨Coinvariants.mk (V.obj.ρ.comp N.subtype) v.val, mk_mem_jacquetImage v.property⟩) =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (e (Submodule.Quotient.mk v)) := by
  rw [← subquotientMap_apply (φ := φ), ← imageMap_apply]
  exact IntertwiningMap.equivOfSurjectiveOfKerEq_symm_apply _ _ (subquotientMap_surjective e)
    imageMap_surjective (ker_subquotientMap_eq e hK hN hA) v

end Subquotient

end TauCeti.SmoothRep
