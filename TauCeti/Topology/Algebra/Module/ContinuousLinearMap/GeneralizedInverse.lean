/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Topology.Algebra.Module.Complement
public import Mathlib.Topology.Maps.Strict.Module
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Topology.Maps.Strict.Module

/-!
# Generalized inverses of continuous linear maps

A *generalized inverse* of a continuous linear map `T : E →L[R] F` is a continuous linear map
`S : F →L[R] E` with `T ∘ S ∘ T = T`. It is *reflexive* if moreover `S ∘ T ∘ S = S`. The
predicate `ContinuousLinearMap.HasGeneralizedInverse` says that `T` has a generalized inverse, in
the style of Mathlib's `ContinuousLinearMap.HasLeftInverse` and
`ContinuousLinearMap.HasRightInverse`. It is defined for topological modules over a semiring.

Some authors reserve the term for reflexive generalized inverses, or for the Moore–Penrose inverse.
Here it means only `T ∘ S ∘ T = T`, and a map with a generalized inverse also has a reflexive one.
Diez and Rudolph call operators with a generalized inverse *regular*; that name is not used here,
since *regular* means cancellable in Mathlib (`IsRegular`). The algebraic counterpart is Tau Ceti's
`LinearMap.exists_comp_comp_eq_self`: every linear map of semisimple modules has a linear
pseudo-inverse `g` with `f ∘ g ∘ f = f`. For continuous linear maps, the generalized inverse is
required to be continuous.

Maps with a continuous left or right inverse have a generalized inverse, and so do the zero map,
invertible maps and continuous projections. Having a generalized inverse is unchanged by composing
with continuous linear equivalences on either side, and it is preserved by
`ContinuousLinearMap.prodMap`.

A generalized inverse `S` of `T` splits off the kernel and the range of `T`: the continuous
projection `S ∘ T` has kernel `ker T`, so its range is a topological complement of `ker T`, and
the continuous projection `T ∘ S` has range `range T`, so its kernel is a topological complement
of `range T`. Moreover `T` is a strict map, since `S` is a continuous section of `T` over its
range. Conversely, for a strict map the restriction of `T` to a topological complement of its
kernel is an isomorphism onto the range, and composing its inverse with a projection onto the
range gives a generalized inverse. So a map has a generalized inverse exactly when it is strict
with closed complemented kernel and range (Diez and Rudolph, Corollary 2.6). Between Banach spaces
strictness is automatic, see `ContinuousLinearMap.hasGeneralizedInverse_iff_closedComplemented`.

## Main definitions

* `ContinuousLinearMap.HasGeneralizedInverse`: `T` has a generalized inverse.

## Main results

* `ContinuousLinearMap.HasGeneralizedInverse.exists_reflexive`: a map with a generalized inverse
  has a reflexive generalized inverse.
* `ContinuousLinearMap.hasGeneralizedInverse_zero`,
  `ContinuousLinearMap.HasLeftInverse.hasGeneralizedInverse`,
  `ContinuousLinearMap.HasRightInverse.hasGeneralizedInverse`,
  `ContinuousLinearMap.IsInvertible.hasGeneralizedInverse`: the zero map, maps with a continuous
  left or right inverse, and invertible maps have a generalized inverse.
* `ContinuousLinearMap.IsIdempotentElem.hasGeneralizedInverse`: a continuous projection is its own
  generalized inverse.
* `ContinuousLinearMap.hasGeneralizedInverse_equiv_comp_iff`,
  `ContinuousLinearMap.hasGeneralizedInverse_comp_equiv_iff`: invariance under composition with
  continuous linear equivalences.
* `ContinuousLinearMap.HasGeneralizedInverse.prodMap`: the product of two maps with a generalized
  inverse has one.
* `ContinuousLinearMap.hasGeneralizedInverse_iff`: over a ring, `T` has a generalized inverse
  if and only if it is a strict map with closed complemented kernel and range.
* `ContinuousLinearMap.hasGeneralizedInverse_and_injective_iff`,
  `ContinuousLinearMap.hasGeneralizedInverse_and_surjective_iff`,
  `ContinuousLinearMap.hasGeneralizedInverse_and_bijective_iff`: an injective, surjective or
  bijective map has a generalized inverse if and only if it has a continuous left inverse, a
  continuous right inverse, or is an isomorphism.
* `ContinuousLinearMap.isTopCompl_ker_range_comp_of_comp_comp_eq_self`,
  `ContinuousLinearMap.isTopCompl_ker_comp_range_of_comp_comp_eq_self`: if `T ∘ S ∘ T = T`, the
  range of `S ∘ T` is a topological complement of `ker T`, and the kernel of `T ∘ S` one of
  `range T`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, §2.1, Corollary 2.6 and Remark 2.7.
-/

public section

open Function Topology

namespace ContinuousLinearMap

variable {R : Type*} [Semiring R] {E E' F F' G : Type*}
  [TopologicalSpace E] [AddCommMonoid E] [Module R E]
  [TopologicalSpace E'] [AddCommMonoid E'] [Module R E']
  [TopologicalSpace F] [AddCommMonoid F] [Module R F]
  [TopologicalSpace F'] [AddCommMonoid F'] [Module R F']
  [TopologicalSpace G] [AddCommMonoid G] [Module R G]

/-- A continuous linear map `T` has a *generalized inverse* if there is a continuous linear map
`S` in the opposite direction with `T ∘ S ∘ T = T`. Such an `S` is a generalized inverse of `T`;
it is *reflexive* if moreover `S ∘ T ∘ S = S`. -/
@[expose] def HasGeneralizedInverse (T : E →L[R] F) : Prop :=
  ∃ S : F →L[R] E, T ∘L S ∘L T = T

variable {T : E →L[R] F}

/-- A map with a generalized inverse has a reflexive generalized inverse: if `T ∘ S ∘ T = T`, then
`S ∘ T ∘ S` is a generalized inverse of `T` that is reflexive. -/
theorem HasGeneralizedInverse.exists_reflexive (h : T.HasGeneralizedInverse) :
    ∃ S : F →L[R] E, T ∘L S ∘L T = T ∧ S ∘L T ∘L S = S := by
  obtain ⟨S, hS⟩ := h
  have hS' (x : E) : T (S (T x)) = T x := by simpa using congr($hS x)
  exact ⟨S ∘L T ∘L S, ext fun x ↦ by simp [hS'], ext fun y ↦ by simp [hS']⟩

/-- The zero map has a generalized inverse, the zero map. -/
theorem hasGeneralizedInverse_zero : (0 : E →L[R] F).HasGeneralizedInverse :=
  ⟨0, zero_comp _⟩

/-- A map with a continuous left inverse has a generalized inverse, the left inverse. -/
theorem HasLeftInverse.hasGeneralizedInverse (h : T.HasLeftInverse) :
    T.HasGeneralizedInverse := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, ext fun x ↦ by simp [hS x]⟩

/-- A map with a continuous right inverse has a generalized inverse, the right inverse. -/
theorem HasRightInverse.hasGeneralizedInverse (h : T.HasRightInverse) :
    T.HasGeneralizedInverse := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, ext fun x ↦ by simp [hS (T x)]⟩

/-- An invertible continuous linear map has a generalized inverse, its inverse. -/
theorem IsInvertible.hasGeneralizedInverse (h : T.IsInvertible) : T.HasGeneralizedInverse :=
  (HasLeftInverse.of_isInvertible h).hasGeneralizedInverse

/-- A continuous projection `P`, that is `P ∘ P = P`, is its own generalized inverse. -/
theorem IsIdempotentElem.hasGeneralizedInverse {P : E →L[R] E} (hP : IsIdempotentElem P) :
    P.HasGeneralizedInverse :=
  ⟨P, by rw [IsIdempotentElem.comp_self hP, IsIdempotentElem.comp_self hP]⟩

/-- Composing with a continuous linear equivalence on the left does not change whether a map has a
generalized inverse. -/
@[simp]
theorem hasGeneralizedInverse_equiv_comp_iff {e : F ≃L[R] G} :
    ((e : F →L[R] G) ∘L T).HasGeneralizedInverse ↔ T.HasGeneralizedInverse := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨S ∘L e, ext fun x ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ⟨S ∘L e.symm, ext fun x ↦ ?_⟩⟩
  · simpa using congr($hS x)
  · simpa using congr($hS x)

/-- Composing with a continuous linear equivalence on the right does not change whether a map has
a generalized inverse. -/
@[simp]
theorem hasGeneralizedInverse_comp_equiv_iff {e : G ≃L[R] E} :
    (T ∘L (e : G →L[R] E)).HasGeneralizedInverse ↔ T.HasGeneralizedInverse := by
  refine ⟨fun ⟨S, hS⟩ ↦ ⟨e ∘L S, ext fun x ↦ ?_⟩, fun ⟨S, hS⟩ ↦ ⟨e.symm ∘L S, ext fun x ↦ ?_⟩⟩
  · simpa using congr($hS (e.symm x))
  · simpa using congr($hS (e x))

/-- If `T` and `T'` have generalized inverses `S` and `S'`, then `S × S'` is a generalized inverse
of `T × T'`. -/
theorem HasGeneralizedInverse.prodMap {T' : E' →L[R] F'} (h : T.HasGeneralizedInverse)
    (h' : T'.HasGeneralizedInverse) : (T.prodMap T').HasGeneralizedInverse := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨S', hS'⟩ := h'
  refine ⟨S.prodMap S', ext fun x ↦ Prod.ext ?_ ?_⟩
  · simpa using congr($hS x.1)
  · simpa using congr($hS' x.2)

variable {S : F →L[R] E}

/-- If `T ∘ S ∘ T = T`, then `S ∘ T` and `T` have the same kernel. -/
theorem ker_comp_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) : (S ∘L T).ker = T.ker := by
  refine le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hx : S (T x) = 0 := LinearMap.mem_ker.mp hx
    have h := congr($hS x)
    simp only [comp_apply, hx, map_zero] at h
    exact LinearMap.mem_ker.mpr h.symm
  · simp_all

/-- If `T ∘ S ∘ T = T`, then `T ∘ S` and `T` have the same range. -/
theorem range_comp_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) : (T ∘L S).range = T.range := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨T x, congr($hS x)⟩

/-- If `T ∘ S ∘ T = T`, then `T` is a strict map. -/
theorem isStrictMap_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) : IsStrictMap T := by
  refine isStrictMap_iff_isQuotientMap_rangeFactorization.mpr <|
    IsQuotientMap.of_inverse (f := fun y : Set.range T ↦ S y)
      (S.continuous.comp continuous_subtypeVal) T.continuous.rangeFactorization ?_
  rintro ⟨_, x, rfl⟩
  exact Subtype.ext congr($hS x)

/-- A continuous linear map with a generalized inverse is a strict map. -/
theorem HasGeneralizedInverse.isStrictMap (hT : T.HasGeneralizedInverse) : IsStrictMap T :=
  let ⟨_, hS⟩ := hT
  isStrictMap_of_comp_comp_eq_self hS

/-- If `T ∘ S ∘ T = T` and `T` is injective, then `S` is a left inverse of `T`. -/
theorem leftInverse_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) (hT : Injective T) :
    LeftInverse S T :=
  fun x ↦ hT congr($hS x)

/-- If `T ∘ S ∘ T = T` and `T` is surjective, then `S` is a right inverse of `T`. -/
theorem rightInverse_of_comp_comp_eq_self (hS : T ∘L S ∘L T = T) (hT : Surjective T) :
    RightInverse S T := by
  intro y
  obtain ⟨x, rfl⟩ := hT y
  exact congr($hS x)

/-- An injective continuous linear map has a generalized inverse if and only if it has a
continuous left inverse. -/
theorem hasGeneralizedInverse_and_injective_iff :
    T.HasGeneralizedInverse ∧ Injective T ↔ T.HasLeftInverse := by
  refine ⟨fun ⟨⟨S, hS⟩, hT⟩ ↦ ⟨S, leftInverse_of_comp_comp_eq_self hS hT⟩, fun hT ↦ ?_⟩
  exact ⟨hT.hasGeneralizedInverse, hT.injective⟩

/-- A surjective continuous linear map has a generalized inverse if and only if it has a
continuous right inverse. -/
theorem hasGeneralizedInverse_and_surjective_iff :
    T.HasGeneralizedInverse ∧ Surjective T ↔ T.HasRightInverse := by
  refine ⟨fun ⟨⟨S, hS⟩, hT⟩ ↦ ⟨S, rightInverse_of_comp_comp_eq_self hS hT⟩, fun hT ↦ ?_⟩
  exact ⟨hT.hasGeneralizedInverse, hT.surjective⟩

/-- A bijective continuous linear map has a generalized inverse if and only if it is an
isomorphism. -/
theorem hasGeneralizedInverse_and_bijective_iff :
    T.HasGeneralizedInverse ∧ Bijective T ↔ T.IsInvertible := by
  refine ⟨fun ⟨⟨S, hS⟩, hT⟩ ↦ ?_, fun hT ↦ ⟨hT.hasGeneralizedInverse, hT.bijective⟩⟩
  exact IsInvertible.of_inverse (ext <| rightInverse_of_comp_comp_eq_self hS hT.surjective)
    (ext <| leftInverse_of_comp_comp_eq_self hS hT.injective)

end ContinuousLinearMap

namespace ContinuousLinearMap

variable {R E F : Type*} [Ring R]
  [TopologicalSpace E] [AddCommGroup E] [Module R E]
  [TopologicalSpace F] [AddCommGroup F] [Module R F]
  {T : E →L[R] F} {S : F →L[R] E}

/-- If `T ∘ S ∘ T = T`, then the range of the idempotent `S ∘ T` is a topological complement of
the kernel of `T`. -/
theorem isTopCompl_ker_range_comp_of_comp_comp_eq_self [ContinuousSub E]
    (hS : T ∘L S ∘L T = T) : T.ker.IsTopCompl (S ∘L T).range := by
  have h := IsIdempotentElem.isTopCompl (isIdempotentElem_comp_of_comp_comp_eq_self hS)
  rw [ker_comp_of_comp_comp_eq_self hS] at h
  exact h.symm

/-- If `T ∘ S ∘ T = T`, then the kernel of the idempotent `T ∘ S` is a topological complement of
the range of `T`. -/
theorem isTopCompl_ker_comp_range_of_comp_comp_eq_self [ContinuousSub F]
    (hS : T ∘L S ∘L T = T) : (T ∘L S).ker.IsTopCompl T.range := by
  have h := IsIdempotentElem.isTopCompl (isIdempotentElem_comp_of_comp_comp_eq_self' hS)
  rw [range_comp_of_comp_comp_eq_self hS] at h
  exact h.symm

/-- The kernel of a continuous linear map with a generalized inverse is closed complemented. -/
theorem HasGeneralizedInverse.closedComplemented_ker [ContinuousSub E]
    (hT : T.HasGeneralizedInverse) : T.ker.ClosedComplemented :=
  let ⟨_, hS⟩ := hT
  (isTopCompl_ker_range_comp_of_comp_comp_eq_self hS).closedComplemented

/-- The range of a continuous linear map with a generalized inverse is closed complemented. -/
theorem HasGeneralizedInverse.closedComplemented_range (hT : T.HasGeneralizedInverse) :
    T.range.ClosedComplemented := by
  obtain ⟨_, hS⟩ := hT
  rw [← range_comp_of_comp_comp_eq_self hS]
  exact (IsIdempotentElem.isTopCompl
    (isIdempotentElem_comp_of_comp_comp_eq_self' hS)).closedComplemented

/-- A strict continuous linear map whose kernel and range are closed complemented has a
generalized inverse. -/
theorem _root_.Topology.IsStrictMap.hasGeneralizedInverse [IsTopologicalAddGroup E]
    (hT : IsStrictMap T) (hker : T.ker.ClosedComplemented) (hrange : T.range.ClosedComplemented) :
    T.HasGeneralizedInverse := by
  obtain ⟨C, hC⟩ := hker.exists_isTopCompl
  obtain ⟨q, hq⟩ := hrange
  -- `T` restricted to `C` is an isomorphism onto its range, through `E ⧸ ker T`.
  let e : C ≃L[R] T.range :=
    (Submodule.quotientEquivOfIsTopCompl _ C hC).symm.trans
      (ContinuousLinearEquiv.quotKerEquivRange (fₗ := (T : E →ₗ[R] F)) hT)
  have he (y : T.range) : T (e.symm y) = y := by
    obtain ⟨c, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, ContinuousLinearEquiv.trans_apply,
      Submodule.quotientEquivOfIsTopCompl_symm_apply]
    exact (ContinuousLinearEquiv.quotKerEquivRange_apply_mk hT c).symm
  refine ⟨C.subtypeL ∘L (e.symm : T.range →L[R] C) ∘L q, ext fun x ↦ ?_⟩
  simpa [hq ⟨T x, LinearMap.mem_range_self _ x⟩] using he ⟨T x, LinearMap.mem_range_self _ x⟩

/-- **Characterization of operators with a generalized inverse.** A continuous linear map
between topological modules over a ring, with a topological group as source, has a generalized
inverse if and only if it is a strict map whose kernel and range are closed complemented. -/
theorem hasGeneralizedInverse_iff [IsTopologicalAddGroup E] :
    T.HasGeneralizedInverse ↔
      IsStrictMap T ∧ T.ker.ClosedComplemented ∧ T.range.ClosedComplemented :=
  ⟨fun hT ↦ ⟨hT.isStrictMap, hT.closedComplemented_ker, hT.closedComplemented_range⟩,
    fun ⟨hT, hker, hrange⟩ ↦ hT.hasGeneralizedInverse hker hrange⟩


end ContinuousLinearMap
