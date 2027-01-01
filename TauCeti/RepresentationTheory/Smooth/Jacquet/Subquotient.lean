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

* `TauCeti.SmoothRep.mk_mem_jacquetImage_iff`: a class lies in the image of `S` exactly when it has
  a representative in `S`.
* `TauCeti.SmoothRep.mk_mem_jacquetImage_iff_mk_mem_coinvariantsKer`: this holds exactly when the
  class of the vector in `V ⧸ S` vanishes in the coinvariants of `V ⧸ S`.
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

/-- The image in the Jacquet module `V_N` of a subrepresentation `S` of `V`, as a subrepresentation
for the action of `M` through `φ : M → P`. -/
noncomputable def jacquetImage (S : Subrepresentation V.obj.ρ) :
    Subrepresentation ((jacquetFunctor A N φ).obj V).obj.ρ where
  toSubmodule := S.toSubmodule.map (Coinvariants.mk (V.obj.ρ.comp N.subtype))
  apply_mem_toSubmodule m x hx := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨_, S.apply_mem_toSubmodule (φ m) hv, (jacquetFunctor_obj_obj_ρ_apply_mk N φ V m v).symm⟩

variable {N φ} {S T : Subrepresentation V.obj.ρ}

/-- The image of `S` consists of the classes of the vectors of `S`. -/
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
  rw [mk_mem_jacquetImage_iff, ← IntertwiningMap.map_coinvariantsKer_of_surjective
    (S.mkQ.res N.subtype) (by rw [IntertwiningMap.coe_res]; exact S.mkQ_surjective),
    Submodule.mem_map]
  simp only [IntertwiningMap.toLinearMap_apply, IntertwiningMap.coe_res,
    Subrepresentation.coe_mkQ, Submodule.mkQ_apply]
  constructor
  · rintro ⟨u, hu, h⟩
    exact ⟨v - u, h, (Submodule.Quotient.eq _).2 (by simpa using hu)⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨v - x, (Submodule.Quotient.eq _).1 h.symm, by simpa using hx⟩

variable (N φ) in
/-- A larger subrepresentation has a larger image in the Jacquet module. -/
theorem jacquetImage_mono : Monotone (jacquetImage N φ (V := V)) := fun _ _ h _ hx ↦
  let ⟨v, hv, e⟩ := mem_jacquetImage_iff.1 hx
  mem_jacquetImage_iff.2 ⟨v, h hv, e⟩

variable (N φ) in
/-- The image of the zero subrepresentation is zero. -/
@[simp]
theorem jacquetImage_bot : jacquetImage N φ (⊥ : Subrepresentation V.obj.ρ) = ⊥ :=
  Subrepresentation.toSubmodule_injective (Submodule.map_bot _)

variable (N φ) in
/-- The image of `V` is the whole Jacquet module. -/
@[simp]
theorem jacquetImage_top : jacquetImage N φ (⊤ : Subrepresentation V.obj.ρ) = ⊤ :=
  eq_top_iff.2 fun x _ ↦
    let ⟨v, e⟩ := Coinvariants.mk_surjective (V.obj.ρ.comp N.subtype) x
    mem_jacquetImage_iff.2 ⟨v, Subrepresentation.mem_top, e⟩

section Subquotient

variable {W : SmoothRep.{w} A P} (e : (S.comap T.subtype).quotient.Equiv W.obj.ρ)

/-- The map `v ↦ [e [v]]` from `T` onto the Jacquet module of `W ≅ T ⧸ (S ∩ T)`. -/
private noncomputable def subquotientMap : IntertwiningMap (T.toRepresentation.comp (φ : M →* P))
    ((jacquetFunctor A N φ).obj W).obj.ρ where
  toLinearMap := (Coinvariants.mk (W.obj.ρ.comp N.subtype)) ∘ₗ e.toLinearMap ∘ₗ
    (S.comap T.subtype).toSubmodule.mkQ
  isIntertwining' m := LinearMap.ext fun v ↦ by
    have h := e.toIntertwiningMap.isIntertwining _ _ (φ m) (Submodule.Quotient.mk v)
    rw [Subrepresentation.quotient_apply_quotientMk] at h
    exact (congrArg (Coinvariants.mk (W.obj.ρ.comp N.subtype)) h).trans
      (jacquetFunctor_obj_obj_ρ_apply_mk N φ W m _).symm

/-- The map `v ↦ [[v]]` from `T` onto the subquotient of the Jacquet module of `V` given by the
images of `S` and `T`. -/
private noncomputable def imageMap : IntertwiningMap (T.toRepresentation.comp (φ : M →* P))
    ((jacquetImage N φ S).comap (jacquetImage N φ T).subtype).quotient where
  toLinearMap := ((jacquetImage N φ S).comap (jacquetImage N φ T).subtype).toSubmodule.mkQ ∘ₗ
    (Coinvariants.mk (V.obj.ρ.comp N.subtype)).restrict fun _ hv ↦ mk_mem_jacquetImage hv
  isIntertwining' m := LinearMap.ext fun v ↦ by
    refine .trans ?_ (Subrepresentation.quotient_apply_quotientMk _ m _).symm
    exact congrArg Submodule.Quotient.mk
      (Subtype.ext (jacquetFunctor_obj_obj_ρ_apply_mk N φ V m v.val).symm)

private theorem subquotientMap_surjective :
    Function.Surjective (subquotientMap (N := N) (φ := φ) e) :=
  (Coinvariants.mk_surjective _).comp (e.toLinearEquiv.surjective.comp (Submodule.mkQ_surjective _))

private theorem imageMap_surjective :
    Function.Surjective (imageMap (N := N) (φ := φ) (S := S) (T := T)) :=
  (Submodule.mkQ_surjective _).comp fun ⟨_, v, hv, h⟩ ↦ ⟨⟨v, hv⟩, Subtype.ext h⟩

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
  have hpS (v : T.toSubmodule) : p v = 0 ↔ v ∈ S.comap T.subtype := by
    rw [hp, Submodule.Quotient.mk_eq_zero, Subrepresentation.mem_comap,
      Subrepresentation.coe_subtype, Subrepresentation.mem_toSubmodule]
  let j₀ := (S.comap T.subtype).liftQ p fun v hv ↦ (hpS v).2 hv
  have hj₀p (v : T.toSubmodule) : j₀ (Submodule.Quotient.mk v) = p v :=
    Subrepresentation.liftQ_mk _ _ _ v
  have hj₀ : Function.Injective j₀ := (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    induction x using Submodule.Quotient.induction_on with | H v =>
    rw [hj₀p, hpS] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 hx
  let j : W.obj.ρ.IntertwiningMap S.quotient := j₀.comp e.symm.toIntertwiningMap
  have hj : Function.Injective j := hj₀.comp e.symm.toLinearEquiv.injective
  have hje (v : T.toSubmodule) : j (e (Submodule.Quotient.mk v)) = Submodule.Quotient.mk v.val :=
    (congrArg j₀ (e.symm_apply_apply _)).trans ((hj₀p v).trans (hp v))
  refine SetLike.ext fun v ↦ ?_
  calc v ∈ (subquotientMap (N := N) (φ := φ) e).ker
      ↔ e (Submodule.Quotient.mk v) ∈ Coinvariants.ker (W.obj.ρ.comp N.subtype) :=
        Coinvariants.mk_eq_zero _
    _ ↔ Submodule.Quotient.mk v.val ∈ Coinvariants.ker (S.quotient.comp N.subtype) := by
        rw [← j.apply_mem_coinvariantsKer_iff_of_injective hj hK hN hA, hje]
    _ ↔ (⟨Coinvariants.mk (V.obj.ρ.comp N.subtype) v.val, mk_mem_jacquetImage v.property⟩ :
          (jacquetImage N φ T).toSubmodule) ∈
            (jacquetImage N φ S).comap (jacquetImage N φ T).subtype := by
        rw [Subrepresentation.mem_comap, Subrepresentation.coe_subtype]
        exact mk_mem_jacquetImage_iff_mk_mem_coinvariantsKer.symm
    _ ↔ v ∈ (imageMap (N := N) (φ := φ) (S := S) (T := T)).ker :=
        (Submodule.Quotient.mk_eq_zero _).symm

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
theorem jacquetImageSubquotientEquiv_mk (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
    (hA : ∀ i, HasUnitProOrder A (K i)) (v : T.toSubmodule) :
    jacquetImageSubquotientEquiv N φ e hK hN hA (Submodule.Quotient.mk
      ⟨Coinvariants.mk (V.obj.ρ.comp N.subtype) v.val, mk_mem_jacquetImage v.property⟩) =
      Coinvariants.mk (W.obj.ρ.comp N.subtype) (e (Submodule.Quotient.mk v)) :=
  IntertwiningMap.equivOfSurjectiveOfKerEq_symm_apply _ _ (subquotientMap_surjective e)
    imageMap_surjective (ker_subquotientMap_eq e hK hN hA) v

end Subquotient

end TauCeti.SmoothRep
