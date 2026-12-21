/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.Span.Basic
public import TauCeti.RingTheory.Grassmannian.Interval.Basic

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.RingTheory.Spectrum.Prime.Rank.BaseChange

/-!
# Intervals of a flag under a change of chart

Let `A → B` be a ring map. Consider nested Grassmannian kernels `U ≤ V` in an `A`-module `M`
and `U' ≤ V'` in a `B`-module `N`. The four ambient quotients are finite projective of constant
rank. Any `A`-linear map `f : M → N` with `f(U) ⊆ U'` and `f(V) ⊆ V'` induces
`flagIntervalRestrict : V ⧸ U → V' ⧸ U'`, even for intervals of different ranks.

If `V ⧸ U` and `V' ⧸ U'` both have rank `e`, the induced map is a base change exactly when
`U'` and `f(V)` together span `V'` (`isBaseChange_flagIntervalRestrict_iff`). In particular it
is a base change when `f(V)` spans `V'` (`isBaseChange_flagIntervalRestrict`), as happens for
`f = m ↦ 1 ⊗ m` and the extended kernels (`toSubmodule_baseChange_eq_span`).
No flatness of `B` is needed. The inverse comparison takes the class of `f x` to `1 ⊗ [x]`
(`IsBaseChange.equiv_symm_flagIntervalRestrict_mk`), and cancellation takes `p ⊗ [f x]` to
`p ⊗ [x]` (`IsBaseChange.cancelBaseChange_tmul_flagIntervalRestrict_mk`). For the tensor chart the
same rules apply directly to the class represented by `1 ⊗ x`.

Now suppose `f` is a base change, `M ⧸ U` and `N ⧸ U'` have rank `e + d`, and `M ⧸ V` and
`N ⧸ V'` have rank `d`. Then the two inclusions already force `f(U)` and `f(V)` to span
`U'` and `V'`, respectively.
Over a further `B`-algebra `C`, `flagIntervalEquiv` classifies intermediate kernels of corank
`r + d` by finite projective quotients of constant rank `r` of the extended interval module.
Transporting such a quotient of `C ⊗[B] (V' ⧸ U')` along the base change `V ⧸ U → V' ⧸ U'`
and refining over `M` gives the same kernel as refining over `N` and cancelling `f`
(`IsBaseChange.grassmannianEquiv_flagIntervalEquiv`).

## Source

The interval map, its base-change property and the naturality theorem are
adapted from `IntervalBaseChange` and `IntervalNaturality` in Richard Eager's unpublished Lean
formalization of Grassmannians.
-/

public section

open scoped TensorProduct

namespace Module.Grassmannian

variable {A B M N : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [Module B N]
  [IsScalarTower A B N] {d e : ℕ} (U : G(e + d, M; A)) (V : G(d, M; A))
  (h : U.toSubmodule ≤ V.toSubmodule)

section Restrict

variable {d' e' : ℕ} (U' : G(e' + d', N; B)) (V' : G(d', N; B))
  (h' : U'.toSubmodule ≤ V'.toSubmodule) (f : M →ₗ[A] N)

/-- The map `V ⧸ U → V' ⧸ U'` induced by `f`, when the `B`-span of `f(U)` lies in `U'` and
the `B`-span of `f(V)` lies in `V'`. -/
noncomputable def flagIntervalRestrict
    (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
    (hV : Submodule.span B (f '' V.toSubmodule) ≤ V'.toSubmodule) :
    flagIntervalModule U V h →ₗ[A] flagIntervalModule U' V' h' :=
  -- Form both maps over `algebraMap A B` so the target is the original quotient over `B`.
  let F := f.toSemilinearMapOfCompHom (σ := algebraMap A B)
    fun a m ↦ (IsScalarTower.algebraMap_smul B a m).symm
  let g := F.restrict (p := V.toSubmodule) (q := V'.toSubmodule)
    (by simpa only [F, LinearMap.coe_toSemilinearMapOfCompHom, SetLike.mem_coe] using
      Submodule.span_image_le_iff.1 hV)
  let q := (flagInterval U V h).toSubmodule.mapQ (flagInterval U' V' h').toSubmodule g
    (fun x hx ↦ by
      simp only [toSubmodule_flagInterval, Submodule.mem_comap, Submodule.subtype_apply,
        g, F, LinearMap.coe_restrict_apply, LinearMap.coe_toSemilinearMapOfCompHom] at hx ⊢
      exact Submodule.span_image_le_iff.1 hU _ hx)
  q.toLinearMapOfCompHom fun a m ↦ (IsScalarTower.algebraMap_smul B a m).symm

variable {U V h U' V' h' f}

/-- On the class of `x ∈ V`, `flagIntervalRestrict` is the class of `f x ∈ V'`. -/
@[simp]
theorem flagIntervalRestrict_mk (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
    (hV : Submodule.span B (f '' V.toSubmodule) ≤ V'.toSubmodule) (x : V.toSubmodule) :
    flagIntervalRestrict U V h U' V' h' f hU hV (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨f x, Submodule.span_image_le_iff.1 hV x x.property⟩ :
        V'.toSubmodule) := by
  simp only [flagIntervalRestrict, LinearMap.coe_toLinearMapOfCompHom, Submodule.mapQ_apply,
    LinearMap.restrict_apply, LinearMap.coe_toSemilinearMapOfCompHom]

section Inverse

variable {hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule}
  {hV : Submodule.span B (f '' V.toSubmodule) ≤ V'.toSubmodule}
  (hq : IsBaseChange B (flagIntervalRestrict U V h U' V' h' f hU hV))

/-- The inverse comparison sends the class of `f x` to the tensor of `1` with the class of
`x`. This also applies after `flagIntervalRestrict_mk` has simplified the class. -/
@[simp]
theorem _root_.IsBaseChange.equiv_symm_flagIntervalRestrict_mk (x : V.toSubmodule) :
    hq.equiv.symm (Submodule.Quotient.mk
      (⟨f x, Submodule.span_image_le_iff.1 hV x x.property⟩ : V'.toSubmodule)) =
      (1 : B) ⊗ₜ[A] Submodule.Quotient.mk x := by
  rw [← flagIntervalRestrict_mk (h := h) (h' := h') hU hV, hq.equiv_symm_apply]

/-- Cancelling the interval base change replaces the class of `f x` in a pure tensor by the
class of `x`, with the left factor unchanged. -/
@[simp]
theorem _root_.IsBaseChange.cancelBaseChange_tmul_flagIntervalRestrict_mk
    (C : Type*) [Semiring C] [Algebra A C] [Algebra B C]
    {P : Type*} [AddCommMonoid P] [Module A P] [Module B P] [Module C P]
    [IsScalarTower A B P] [IsScalarTower A C P] [IsScalarTower B C P]
    (p : P) (x : V.toSubmodule) :
    hq.cancelBaseChange C P (p ⊗ₜ[B] Submodule.Quotient.mk
      (⟨f x, Submodule.span_image_le_iff.1 hV x x.property⟩ : V'.toSubmodule)) =
      p ⊗ₜ[A] Submodule.Quotient.mk x := by
  rw [← flagIntervalRestrict_mk (h := h) (h' := h') hU hV, hq.cancelBaseChange_tmul]

end Inverse

section TensorChart

variable {U' : G(e' + d', B ⊗[A] M; B)} {V' : G(d', B ⊗[A] M; B)}
  {h' : U'.toSubmodule ≤ V'.toSubmodule}
  {hU : Submodule.span B (TensorProduct.mk A B M 1 '' U.toSubmodule) ≤ U'.toSubmodule}
  {hV : Submodule.span B (TensorProduct.mk A B M 1 '' V.toSubmodule) ≤ V'.toSubmodule}
  (hq : IsBaseChange B
    (flagIntervalRestrict U V h U' V' h' (TensorProduct.mk A B M 1) hU hV))

-- `TensorProduct.mk_apply` simplifies the representative before the inverse rules above fire.
/-- In the tensor chart the inverse comparison sends the class of `1 ⊗ x` to `1 ⊗ [x]`. -/
@[simp]
theorem _root_.IsBaseChange.equiv_symm_flagIntervalRestrict_mk_tmul (x : V.toSubmodule) :
    hq.equiv.symm (Submodule.Quotient.mk
      (⟨(1 : B) ⊗ₜ[A] (x : M), Submodule.span_image_le_iff.1 hV x x.property⟩ : V'.toSubmodule)) =
      (1 : B) ⊗ₜ[A] Submodule.Quotient.mk x := by
  simpa only [TensorProduct.mk_apply] using hq.equiv_symm_flagIntervalRestrict_mk x

/-- In the tensor chart cancellation sends `p ⊗ [1 ⊗ x]` to `p ⊗ [x]`. -/
@[simp]
theorem _root_.IsBaseChange.cancelBaseChange_tmul_flagIntervalRestrict_mk_tmul
    (C : Type*) [Semiring C] [Algebra A C] [Algebra B C]
    {P : Type*} [AddCommMonoid P] [Module A P] [Module B P] [Module C P]
    [IsScalarTower A B P] [IsScalarTower A C P] [IsScalarTower B C P]
    (p : P) (x : V.toSubmodule) :
    hq.cancelBaseChange C P (p ⊗ₜ[B] Submodule.Quotient.mk
      (⟨(1 : B) ⊗ₜ[A] (x : M), Submodule.span_image_le_iff.1 hV x x.property⟩ : V'.toSubmodule)) =
      p ⊗ₜ[A] Submodule.Quotient.mk x := by
  simpa only [TensorProduct.mk_apply] using hq.cancelBaseChange_tmul_flagIntervalRestrict_mk C p x

end TensorChart

/-- For any restriction `g : V → V'` of `f`, projecting after `g` agrees with applying
`flagIntervalRestrict` after projecting. -/
theorem flagIntervalRestrict_comp_mkQ
    (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
    (g : V.toSubmodule →ₗ[A] V'.toSubmodule) (hg : ∀ x, (g x : N) = f x) :
    flagIntervalRestrict U V h U' V' h' f hU (Submodule.span_image_le_iff.2 fun x hx ↦ by
      rw [← hg ⟨x, hx⟩]
      exact (g ⟨x, hx⟩).property) ∘ₗ (flagInterval U V h).toSubmodule.mkQ =
      (flagInterval U' V' h').toSubmodule.mkQ.restrictScalars A ∘ₗ g := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
    flagIntervalRestrict_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext (hg x).symm)

end Restrict

variable {U V h} {f : M →ₗ[A] N}

variable (h) in
/-- Between intervals of the same rank, the map induced by `f` is a base change exactly when
the image of `V` spans `V'` modulo `U'`. The coranks of `V` and `V'` may differ. -/
theorem isBaseChange_flagIntervalRestrict_iff {d' : ℕ} {U' : G(e + d', N; B)} {V' : G(d', N; B)}
    (h' : U'.toSubmodule ≤ V'.toSubmodule)
    (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
    (hV : Submodule.span B (f '' V.toSubmodule) ≤ V'.toSubmodule) :
    IsBaseChange B (flagIntervalRestrict U V h U' V' h' f hU hV) ↔
      V'.toSubmodule = U'.toSubmodule ⊔ Submodule.span B (f '' V.toSubmodule) := by
  let K := (flagInterval U V h).toSubmodule
  let K' := (flagInterval U' V' h').toSubmodule
  let g (x : V.toSubmodule) : V'.toSubmodule :=
    ⟨f x, Submodule.span_image_le_iff.1 hV x x.property⟩
  -- Compute the two images before and after projecting to the quotient.
  have him : V'.toSubmodule.subtype '' Set.range g = f '' V.toSubmodule := by
    rw [← Set.range_comp, Set.image_eq_range]
    exact congrArg Set.range (funext fun x ↦ by
      simp only [Function.comp_apply, Submodule.subtype_apply, g])
  have hr : Set.range (flagIntervalRestrict U V h U' V' h' f hU hV) =
      K'.mkQ '' Set.range g := by
    rw [← K.mkQ_surjective.range_comp, ← Set.range_comp]
    congr 1
    funext x
    simp only [Function.comp_apply, Submodule.mkQ_apply, flagIntervalRestrict_mk, g]
  rw [IsBaseChange.iff_span_range_eq_top_and_rankAtStalk_eq, and_iff_left (fun m _ ↦
    ((flagInterval U' V' h').rankAtStalk_eq _).trans ((flagInterval U V h).rankAtStalk_eq _).symm)]
  -- Test spanning in the quotient, then compare the submodules in the ambient module.
  rw [hr, Submodule.span_image_mkQ_eq_top_iff,
    ← (Submodule.map_injective_of_injective V'.toSubmodule.injective_subtype).eq_iff,
    Submodule.map_sup, Submodule.map_subtype_top, Submodule.map_span, him]
  simp only [K', toSubmodule_flagInterval, Submodule.map_comap_subtype, inf_eq_right.mpr h',
    eq_comm]

variable (h) in
/-- When `f(V)` spans `V'`, the induced map between intervals of the same rank is a base change. -/
theorem isBaseChange_flagIntervalRestrict {d' : ℕ} {U' : G(e + d', N; B)} {V' : G(d', N; B)}
    (h' : U'.toSubmodule ≤ V'.toSubmodule)
    (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
    (hV : V'.toSubmodule = Submodule.span B (f '' V.toSubmodule)) :
    IsBaseChange B (flagIntervalRestrict U V h U' V' h' f hU hV.ge) := by
  rw [isBaseChange_flagIntervalRestrict_iff, ← hV, sup_eq_right.mpr h']

section Naturality

variable {U' : G(e + d, N; B)} {V' : G(d, N; B)} {h' : U'.toSubmodule ≤ V'.toSubmodule}
  {C : Type*} [CommRing C] [Algebra A C] [Algebra B C] [IsScalarTower A B C]

variable (h) in
/-- **Refinement of an interval is compatible with a change of chart.** Let `f : M → N` be a
base change along `A → B` with `f(U) ⊆ U'` and `f(V) ⊆ V'` and matching quotient ranks.
Over a `B`-algebra `C`, let `S` be a finite projective quotient of `C ⊗[B] (V' ⧸ U')` of constant
rank `r`. Cancelling `f` takes the intermediate kernel of corank `r + d` defined by `S` in
`C ⊗[B] N` to the one in `C ⊗[A] M` defined by transporting `S` along `V ⧸ U → V' ⧸ U'`. -/
theorem _root_.IsBaseChange.grassmannianEquiv_flagIntervalEquiv (hf : IsBaseChange B f)
    (hU : Submodule.span B (f '' U.toSubmodule) ≤ U'.toSubmodule)
    (hV : Submodule.span B (f '' V.toSubmodule) ≤ V'.toSubmodule) {r : ℕ}
    (S : G(r, C ⊗[B] flagIntervalModule U' V' h'; C)) :
    hf.grassmannianEquiv C (flagIntervalEquiv U' V' h' r C S).val =
      (flagIntervalEquiv U V h r C
        ((isBaseChange_flagIntervalRestrict h h' hU
          (toSubmodule_eq_span_of_span_le hf.liftBaseChange_bijective.2 hV)).grassmannianEquiv
            C S)).val := by
  have hq := isBaseChange_flagIntervalRestrict h h' hU
    (toSubmodule_eq_span_of_span_le hf.liftBaseChange_bijective.2 hV)
  obtain ⟨g, hgf, hg⟩ := hf.exists_isBaseChange_restrict_of_span_le hV
  let K := (flagInterval U V h).toSubmodule
  let K' := (flagInterval U' V' h').toSubmodule
  -- Cancelling `f` and the restriction `V → V'` is compatible with the inclusions of `V`, `V'`.
  have hV' : (hf.cancelBaseChange C C).toLinearMap ∘ₗ V'.toSubmodule.subtype.baseChange C =
      V.toSubmodule.subtype.baseChange C ∘ₗ (hg.cancelBaseChange C C).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.baseChange_eq_lTensor]
    exact hg.cancelBaseChange_lTensor hf C (φ := V.toSubmodule.subtype)
      (φ' := V'.toSubmodule.subtype) (by ext x; simp [hgf]) x
  -- The interval map is induced by the restriction, so the quotient maps commute with both.
  have hcomm : K'.mkQ.restrictScalars A ∘ₗ g =
      flagIntervalRestrict U V h U' V' h' f hU hV ∘ₗ K.mkQ :=
    (flagIntervalRestrict_comp_mkQ hU g hgf).symm
  -- Cancelling the restriction and the interval map is compatible with the quotient maps.
  have hK (y : C ⊗[A] V.toSubmodule) :
      K'.mkQ.baseChange C ((hg.cancelBaseChange C C).symm y) =
        (hq.cancelBaseChange C C).symm (K.mkQ.baseChange C y) := by
    rw [LinearEquiv.eq_symm_apply, LinearMap.baseChange_eq_lTensor,
      LinearMap.baseChange_eq_lTensor, hg.cancelBaseChange_lTensor hq C hcomm,
      LinearEquiv.apply_symm_apply]
  ext : 1
  simp only [IsBaseChange.toSubmodule_grassmannianEquiv, toSubmodule_flagIntervalEquiv_apply]
  rw [← Submodule.map_comp, hV', Submodule.map_comp]
  congr 1
  rw [Submodule.map_equiv_eq_comap_symm, Submodule.map_equiv_eq_comap_symm,
    ← Submodule.comap_comp, ← Submodule.comap_comp]
  congr 1
  exact LinearMap.ext hK

end Naturality

end Module.Grassmannian
