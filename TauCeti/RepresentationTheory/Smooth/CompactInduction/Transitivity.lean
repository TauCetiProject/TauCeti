/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
public import TauCeti.RepresentationTheory.Induction.Transitivity
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.AlgebraicInduction
public import TauCeti.RepresentationTheory.Smooth.Res
import TauCeti.Topology.Algebra.Group.Quotient.SubgroupOf

/-!
# Transitivity of compact induction

Let `K ≤ H` be subgroups of a locally profinite group `G`, with `H` closed. Compact induction
`c-Ind_K^H` takes smooth representations of `K` seen as a subgroup `K.subgroupOf H` of `H`, and
`c-Ind_K^G` takes smooth representations of `K` seen as a subgroup of `G`. This file proves the
**transitivity of compact induction** `c-Ind_H^G ∘ c-Ind_K^H ≅ c-Ind_K^G`. The isomorphism sends
`F` to `g ↦ F(g)(1)`, and its inverse sends `f` to `g ↦ (h ↦ f(h g))`, as for smooth induction
(`TauCeti.SmoothRep.indCompIndIso`).

The point is that the two conditions on supports agree. If `f` has compact support modulo `K`, then
`h ↦ f(h g)` has compact support modulo `K`, because `H ⧸ K → G ⧸ K` is a closed embedding for `H`
closed. If `F` has compact support modulo `H` and is fixed by the compact open subgroup `U`, then
its support is covered by finitely many `U`-orbits, on each of which the values of `F` are
translates of a single vector of `c-Ind_K^H`. That `K` is closed is not needed.

For open subgroups, compact induction is algebraic induction, and the isomorphism is the
transitivity of algebraic induction `TauCeti.Rep.indFunctorSubgroupOfIso`.

## Main definitions

* `Representation.compactInductionCompactInductionEquiv`: the equivalence of representations of `G`
  between `c-Ind_H^G (c-Ind_K^H σ)` and `c-Ind_K^G σ`.
* `TauCeti.SmoothRep.cIndCompCIndIso`: the natural isomorphism
  `c-Ind_K^H ⋙ c-Ind_H^G ≅ c-Ind_K^G`, with `c-Ind_K^G` precomposed with the restriction along the
  identification of `K` with `K.subgroupOf H`.

## Main results

* `Representation.compactInductionCompactInductionEquiv_apply_val_val`,
  `Representation.compactInductionCompactInductionEquiv_symm_apply_val_val_val_val`: the
  formulas for the equivalence and its inverse.
* `Representation.compactInductionCompactInductionEquiv_compactInductionOfSmooth`: for open
  subgroups, the equivalence sends iterated identity-coset vectors to identity-coset vectors;
  `Representation.compactInductionCompactInductionEquiv_compactInductionUnit` is the version for
  smooth `σ`.
* `TauCeti.SmoothRep.compactInductionToInd_cIndCompCIndIso_hom_app`: for open subgroups, the
  isomorphism `TauCeti.SmoothRep.cIndCompCIndIso` is the transitivity of algebraic induction
  `TauCeti.Rep.indFunctorSubgroupOfIso`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §2.4, Proposition 2.4.5.
-/

public section

open CategoryTheory Set
open Subgroup (subgroupOfEquivOfLe quotientSubgroupOfToQuotient)

namespace Representation

variable {A G V W : Type*} [Semiring A] [Group G] [TopologicalSpace G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] {H K : Subgroup G}

section RestrictSupport

variable [IsTopologicalGroup G] {σ : Representation A (K.subgroupOf H) V} (hKH : K ≤ H)

/-- Restriction to `H` of a function in the coinduction of `σ` from `K` to `G`, as a function in the
coinduction from `K.subgroupOf H` to `H`. It commutes with the action of `H`. -/
private def coindVRestrict :
    IntertwiningMap ((coind K.subtype (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).comp
      H.subtype) (σ.coind (K.subgroupOf H).subtype) :=
  { toFun f := ⟨fun x ↦ f.val x, fun k x ↦ by
      simpa only [MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        MulEquiv.symm_apply_apply, Subgroup.subtype_apply, Subgroup.subgroupOfEquivOfLe_apply_coe,
        Subgroup.coe_mul] using f.property (subgroupOfEquivOfLe hKH k) x⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    isIntertwining' h := LinearMap.ext fun f ↦ Subtype.ext (funext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.comp_apply,
        coe_coind_apply, Subgroup.subtype_apply, Subgroup.coe_mul]) }

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem coindVRestrict_apply
    (f : coindV K.subtype (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)) (x : H) :
    (coindVRestrict hKH f).val x = f.val x :=
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem coindSupport_coindVRestrict
    (f : coindV K.subtype (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)) :
    coindSupport (coindVRestrict hKH f) =
      quotientSubgroupOfToQuotient K H ⁻¹' coindSupport f := by
  ext q
  induction q using QuotientGroup.induction_on with | _ x
  obtain ⟨y, rfl⟩ := inv_surjective x
  rw [coindSupport_mk_inv_mem_iff, mem_preimage, Subgroup.quotientSubgroupOfToQuotient_apply_mk,
    Subgroup.coe_inv, coindSupport_mk_inv_mem_iff, coindVRestrict_apply]

private theorem coindVRestrict_mem_compactInduction (hH : IsClosed (H : Set G))
    {f : coindV K.subtype (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)}
    (hf : f ∈ compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)) :
    coindVRestrict hKH f ∈ σ.compactInduction := by
  obtain ⟨hs, hc⟩ := mem_compactInduction_iff.1 hf
  refine mem_compactInduction_iff.2 ⟨(coindVRestrict hKH).apply_mem_smoothVectors ?_, ?_⟩
  · -- A vector smooth for `G` is smooth for the restriction to `H`.
    rw [mem_smoothVectors_iff, stabilizer_comp]
    exact (mem_smoothVectors_iff.1 hs).preimage continuous_subtypeVal
  · rw [coindSupport_coindVRestrict]
    exact (Subgroup.isClosedEmbedding_quotientSubgroupOfToQuotient hKH hH).isCompact_preimage hc

/-- Restriction to `H` as a linear map from `c-Ind_K^G σ` to `c-Ind_K^H σ`. -/
private def compactInductionRestrict (σ : Representation A (K.subgroupOf H) V)
    (hH : IsClosed (H : Set G)) :
    (compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toSubmodule →ₗ[A]
      σ.compactInduction.toSubmodule where
  toFun f := ⟨coindVRestrict hKH f.val, coindVRestrict_mem_compactInduction hKH hH f.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem compactInductionRestrict_apply (hH : IsClosed (H : Set G))
    (f : (compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toSubmodule)
    (x : H) : (compactInductionRestrict hKH σ hH f).val.val x = f.val.val x :=
  rfl

end RestrictSupport

section Transitivity

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
  {σ : Representation A (K.subgroupOf H) V} {τ : Representation A (K.subgroupOf H) W}
  (hKH : K ≤ H)

/-- The function `g ↦ F(g)(1)` attached to a vector `F` of `c-Ind_H^G (c-Ind_K^H σ)`. It commutes
with the action of `G`. -/
private def coindVEvalOne :
    (σ.compactInduction.toRepresentation.coind H.subtype).IntertwiningMap
      (coind K.subtype (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)) :=
  { toFun F := ⟨fun g ↦ (F.val g).val.val 1, fun k g ↦ by
      -- `x` is `k`, seen as an element of the subgroup `K.subgroupOf H` of `H`.
      let x : K.subgroupOf H := (subgroupOfEquivOfLe hKH).symm k
      have hx : ((x : H) : G) = k := Subgroup.subgroupOfEquivOfLe_symm_apply_coe_coe hKH k
      have h₁ := F.property (x : H) g
      have h₂ := (F.val g).val.property x 1
      rw [Subgroup.subtype_apply, hx] at h₁
      rw [Subgroup.subtype_apply, mul_one] at h₂
      beta_reduce
      rw [Subgroup.subtype_apply, h₁, compactInduction_apply_apply, one_mul, h₂,
        MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    isIntertwining' g := LinearMap.ext fun F ↦ Subtype.ext (funext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, coe_coind_apply]) }

omit [WeaklyLocallyCompactSpace G] in
private theorem coindVEvalOne_apply (F : σ.compactInduction.toRepresentation.coindV H.subtype)
    (g : G) : (coindVEvalOne hKH F).val g = (F.val g).val.val 1 :=
  rfl

omit [WeaklyLocallyCompactSpace G] in
/-- The value of `F(g)` at `x` is the value of `F(x g)` at `1`. -/
private theorem coindV_compactInduction_val_val
    (F : σ.compactInduction.toRepresentation.coindV H.subtype) (g : G) (x : H) :
    (F.val g).val.val x = (F.val (x * g)).val.val 1 := by
  have h : F.val (x * g) = _ := F.property x g
  rw [h, compactInduction_apply_apply, one_mul]

/-- If `F` has compact support modulo `H`, with values of compact support modulo `K`, then
`g ↦ F(g)(1)` has compact support modulo `K`. -/
private theorem coindVEvalOne_mem_compactInduction
    {F : σ.compactInduction.toRepresentation.coindV H.subtype}
    (hF : F ∈ σ.compactInduction.toRepresentation.compactInduction) :
    coindVEvalOne hKH F ∈
      compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom) := by
  obtain ⟨hs, hc⟩ := mem_compactInduction_iff.1 hF
  have hs' := (coindVEvalOne hKH).apply_mem_smoothVectors hs
  refine mem_compactInduction_iff.2 ⟨hs', ?_⟩
  -- `F` is right invariant under a compact open subgroup `U`.
  obtain ⟨U, hUc, hU⟩ := mem_smoothVectors_iff_exists_isCompact_openSubgroup.1 hs
  have hFU (g u : G) (hu : u ∈ U) : F.val (g * u) = F.val g := by
    have := congrArg (fun v ↦ v.val g) (mem_stabilizer.1 (hU hu))
    simpa only [coe_coind_apply] using this
  -- Finitely many `U`-orbits `U x⁻¹ H` cover the support of `F`.
  obtain ⟨t, ht⟩ := hc.elim_finite_subcover
    (fun x : G ↦ (QuotientGroup.mk : G → G ⧸ H) '' ((· * x⁻¹) '' (U : Set G)))
    (fun x ↦ QuotientGroup.isOpenMap_coe _ (isOpenMap_mul_right _ _ U.isOpen))
    (fun q _ ↦ by
      induction q using QuotientGroup.induction_on with | _ y
      exact mem_iUnion.2 ⟨y⁻¹, _, ⟨1, U.one_mem, rfl⟩, by simp⟩)
  -- On the orbit of `x`, the function is a translate of `F x`, whose support is compact.
  refine (t.isCompact_biUnion fun x _ ↦ (hUc.prod (mem_compactInduction_iff.1
    (F.val x).property).2).image (f := fun p : G × (H ⧸ K.subgroupOf H) ↦
      p.1 • x⁻¹ • quotientSubgroupOfToQuotient K H p.2) (by
        have := Subgroup.continuous_quotientSubgroupOfToQuotient K H
        fun_prop)).of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hs') ?_
  rw [coindSupport_def]
  rintro _ ⟨g, hg, rfl⟩
  have hg1 : (F.val g).val.val 1 ≠ 0 := by
    simpa only [Function.mem_support, coindVEvalOne_apply] using hg
  have hg0 : F.val g ≠ 0 := fun h ↦ hg1 (by simp [h])
  obtain ⟨x, hx, _, ⟨u, hu, rfl⟩, hgx⟩ := mem_iUnion₂.1 (ht (coindSupport_mk_inv_mem_iff.2 hg0))
  -- Then `g = h x u⁻¹` for an element `h` of `H`.
  have hh : g * u * x⁻¹ ∈ H := by
    have := H.inv_mem (QuotientGroup.eq.1 hgx)
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using this
  let h : H := ⟨g * u * x⁻¹, hh⟩
  have hval : (F.val x).val.val h ≠ 0 := by
    rw [coindV_compactInduction_val_val]
    simpa only [h, inv_mul_cancel_right, hFU g u hu] using hg1
  refine mem_iUnion₂.2 ⟨x, hx, (u, ((h⁻¹ : H) : H ⧸ K.subgroupOf H)),
    ⟨hu, coindSupport_mk_inv_mem_iff.2 hval⟩, ?_⟩
  simp [h, mul_assoc]

/-- The function `g ↦ (x ↦ f(x g))` on `G` with values in `c-Ind_K^H σ` attached to a vector `f` of
`c-Ind_K^G σ`. It commutes with the action of `G`. -/
private def compactInductionCurry (hH : IsClosed (H : Set G)) :
    IntertwiningMap
      (compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toRepresentation
      (σ.compactInduction.toRepresentation.coind H.subtype) where
  toFun f := ⟨fun g ↦ compactInductionRestrict hKH σ hH
      ((compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toRepresentation g f),
    fun h g ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
      rw [compactInduction_apply_apply, compactInductionRestrict_apply,
        compactInductionRestrict_apply, compactInduction_apply_apply, compactInduction_apply_apply,
        Subgroup.coe_mul, Subgroup.subtype_apply, mul_assoc]))⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [map_add, Submodule.coe_add, Pi.add_apply])
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ by
    simp only [map_smul, Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply])
  isIntertwining' g := LinearMap.ext fun f ↦ Subtype.ext (funext fun y ↦ by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, coe_coind_apply, map_mul,
      mul_apply_eq_comp])

omit [WeaklyLocallyCompactSpace G] in
private theorem compactInductionCurry_apply (hH : IsClosed (H : Set G))
    (f : (compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toSubmodule)
    (g : G) (x : H) : ((compactInductionCurry hKH hH f).val g).val.val x = f.val.val (x * g) :=
  (compactInductionRestrict_apply hKH hH _ x).trans (compactInduction_apply_apply f g x)

omit [WeaklyLocallyCompactSpace G] in
private theorem compactInductionCurry_mem_compactInduction (hH : IsClosed (H : Set G))
    (f : (compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toSubmodule) :
    compactInductionCurry hKH hH f ∈ σ.compactInduction.toRepresentation.compactInduction := by
  obtain ⟨-, hc⟩ := mem_compactInduction_iff.1 f.property
  have hs' := (compactInductionCurry hKH hH).apply_mem_smoothVectors (IsSmooth.mem_smoothVectors f)
  -- The support modulo `H` is contained in the image of the support modulo `K`.
  refine mem_compactInduction_iff.2 ⟨hs', (hc.image
    (f := Subgroup.quotientMapOfLE hKH) (QuotientGroup.continuous_mk.quotient_lift _)
    ).of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hs') ?_⟩
  rw [coindSupport_def]
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : H, f.val.val (x * g) ≠ 0 := by
    by_contra! h
    exact hg (Subtype.ext (Subtype.ext (funext fun x ↦
      (compactInductionCurry_apply hKH hH f g x).trans (h x))))
  refine ⟨_, coindSupport_mk_inv_mem_iff.2 hx, ?_⟩
  rw [Subgroup.quotientMapOfLE_apply_mk, QuotientGroup.eq]
  simp

variable (σ) in
/-- **Transitivity of compact induction.** For subgroups `K ≤ H` of a locally profinite group `G`,
with `H` closed, and a representation `σ` of `K`, seen as a subgroup of `H`, the representation
`c-Ind_H^G (c-Ind_K^H σ)` is equivalent to `c-Ind_K^G σ`. The equivalence sends `F` to
`g ↦ F(g)(1)`, and its inverse sends `f` to `g ↦ (x ↦ f(x g))`. -/
def compactInductionCompactInductionEquiv (hH : IsClosed (H : Set G)) :
    σ.compactInduction.toRepresentation.compactInduction.toRepresentation.Equiv
      (compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toRepresentation :=
  Representation.Equiv.mk
    { toFun F := ⟨coindVEvalOne hKH F.val, coindVEvalOne_mem_compactInduction hKH F.property⟩
      invFun f :=
        ⟨compactInductionCurry hKH hH f, compactInductionCurry_mem_compactInduction hKH hH f⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      left_inv F := Subtype.ext (Subtype.ext (funext fun g ↦ Subtype.ext (Subtype.ext
        (funext fun x ↦ (compactInductionCurry_apply hKH hH _ g x).trans
          (coindV_compactInduction_val_val F.val g x).symm))))
      right_inv f := Subtype.ext (Subtype.ext (funext fun g ↦
        (compactInductionCurry_apply hKH hH f g 1).trans (by rw [Subgroup.coe_one, one_mul]))) }
    fun g ↦ LinearMap.ext fun F ↦ Subtype.ext (Subtype.ext (funext fun x ↦ by
      simp only [LinearMap.comp_apply, compactInduction_apply_apply]
      exact congrArg (fun v : σ.compactInduction.toSubmodule ↦ v.val.val 1)
        (compactInduction_apply_apply F g x)))

-- The two formulas below are not `@[simp]`: `simp` first rewrites `MulEquiv.toMonoidHom` in the
-- types of their left-hand sides.

/-- **The equivalence `c-Ind_H^G (c-Ind_K^H σ) ≃ c-Ind_K^G σ` sends `F` to `g ↦ F(g)(1)`.** -/
theorem compactInductionCompactInductionEquiv_apply_val_val (hH : IsClosed (H : Set G))
    (F : σ.compactInduction.toRepresentation.compactInduction.toSubmodule) (g : G) :
    (compactInductionCompactInductionEquiv σ hKH hH F).val.val g = (F.val.val g).val.val 1 :=
  (rfl)

/-- **The equivalence `c-Ind_K^G σ ≃ c-Ind_H^G (c-Ind_K^H σ)` sends `f` to `g ↦ (x ↦ f(x g))`**, for
`g` in `G` and `x` in `H`. -/
theorem compactInductionCompactInductionEquiv_symm_apply_val_val_val_val (hH : IsClosed (H : Set G))
    (f : (compactInduction (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)).toSubmodule)
    (g : G) (x : H) :
    (((compactInductionCompactInductionEquiv σ hKH hH).symm f).val.val g).val.val x =
      f.val.val (x * g) :=
  compactInductionCurry_apply hKH hH f g x

/-- Transitivity of compact induction is natural in the representation of `K`. -/
theorem compactInductionCompactInductionEquiv_natural (hH : IsClosed (H : Set G))
    (φ : σ.IntertwiningMap τ)
    (F : σ.compactInduction.toRepresentation.compactInduction.toSubmodule) :
    compactInductionCompactInductionEquiv τ hKH hH
        (compactInductionMap (compactInductionMap φ) F) =
      compactInductionMap (φ.res (subgroupOfEquivOfLe hKH).symm.toMonoidHom)
        (compactInductionCompactInductionEquiv σ hKH hH F) := by
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  rw [compactInductionCompactInductionEquiv_apply_val_val, compactInductionMap_apply_apply,
    compactInductionMap_apply_apply, compactInductionMap_apply_apply, IntertwiningMap.coe_res,
    compactInductionCompactInductionEquiv_apply_val_val]

end Transitivity

section Open

variable [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G]
  {σ : Representation A (K.subgroupOf H) V} (hKH : K ≤ H)

/-- For open subgroups `K ≤ H`, transitivity of compact induction sends the identity-coset vector of
the identity-coset vector of `w` to the identity-coset vector of `w`. -/
theorem compactInductionCompactInductionEquiv_compactInductionOfSmooth (hH : IsOpen (H : Set G))
    (hK : IsOpen (K : Set G)) {w : V} (hw : IsOpen (σ.stabilizer w : Set (K.subgroupOf H))) :
    compactInductionCompactInductionEquiv σ hKH (H.isClosed_of_isOpen hH)
        (compactInductionOfSmooth hH (IsSmooth.isOpen_stabilizer
          (compactInductionOfSmooth (Subgroup.subgroupOf_isOpen H K hK) hw))) =
      compactInductionOfSmooth hK (τ := σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom) (w := w)
        (by
          rw [stabilizer_comp]
          exact hw.preimage (Subgroup.subgroupOfContinuousMulEquivOfLe hKH).symm.continuous) := by
  classical
  refine Subtype.ext (Subtype.ext (funext fun g ↦ ?_))
  rw [compactInductionCompactInductionEquiv_apply_val_val, compactInductionOfSmooth_apply,
    compactInductionOfSmooth_apply]
  by_cases hgH : g ∈ H
  · rw [dite_eq_left hgH, compactInduction_apply_apply, one_mul, compactInductionOfSmooth_apply]
    by_cases hgK : g ∈ K
    · rw [dite_eq_left hgK, dite_eq_left (Subgroup.mem_subgroupOf.2 hgK),
        MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
      exact congrArg (fun k ↦ σ k w) (Subtype.ext (Subtype.ext
        (Subgroup.subgroupOfEquivOfLe_symm_apply_coe_coe hKH ⟨g, hgK⟩).symm))
    · rw [dite_eq_right hgK, dite_eq_right (mt Subgroup.mem_subgroupOf.1 hgK)]
  · rw [dite_eq_right hgH, dite_eq_right (mt (@hKH g) hgH)]
    simp

/-- For open subgroups `K ≤ H` and smooth `σ`, transitivity of compact induction sends the
identity-coset vector of the identity-coset vector of `w` to the identity-coset vector of `w`. This
is not a simp lemma, because the left side contains the openness of `K` in `G` only inside a
proof. -/
theorem compactInductionCompactInductionEquiv_compactInductionUnit [IsSmooth σ]
    (hH : IsOpen (H : Set G)) (hK : IsOpen (K : Set G)) (w : V) :
    compactInductionCompactInductionEquiv σ hKH (H.isClosed_of_isOpen hH)
        (compactInductionUnit hH (compactInductionUnit (Subgroup.subgroupOf_isOpen H K hK) w)) =
      compactInductionUnit hK w := by
  rw [compactInductionUnit_apply (Subgroup.subgroupOf_isOpen H K hK) w
      (IsSmooth.isOpen_stabilizer w),
    compactInductionUnit_apply hH _ (IsSmooth.isOpen_stabilizer _),
    compactInductionUnit_apply hK w (IsSmooth.isOpen_stabilizer w)]
  exact compactInductionCompactInductionEquiv_compactInductionOfSmooth hKH hH hK _

end Open

section Algebraic

variable {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] [AddCommGroup V] [Module A V] {H K : Subgroup G}
  {σ : Representation A (K.subgroupOf H) V} [IsSmooth σ] (hKH : K ≤ H)

/-- For open subgroups `K ≤ H`, transitivity of compact induction corresponds to the map `Φ` from
iterated algebraic induction to algebraic induction that sends `⟦1 ⊗ ⟦k ⊗ w⟧⟧` to `⟦k ⊗ w⟧`. -/
private theorem compactInductionToInd_compactInductionCompactInductionEquiv
    (hH : IsOpen (H : Set G)) (hK : IsOpen (K : Set G))
    (Φ : ((σ.ind (K.subgroupOf H).subtype).ind H.subtype).IntertwiningMap
      (ind K.subtype (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom)))
    (hΦ : ∀ (k : H) (w : V), Φ (IndV.mk H.subtype _ 1 (IndV.mk (K.subgroupOf H).subtype σ k w)) =
      IndV.mk K.subtype (σ.comp (subgroupOfEquivOfLe hKH).symm.toMonoidHom) k w)
    (F : σ.compactInduction.toRepresentation.compactInduction.toSubmodule) :
    compactInductionToInd hK
        (compactInductionCompactInductionEquiv σ hKH (H.isClosed_of_isOpen hH) F) =
      Φ (IntertwiningMap.ind H.subtype (compactInductionToInd (σ := σ)
        (Subgroup.subgroupOf_isOpen H K hK))
        (compactInductionToInd (V := σ.compactInduction.toSubmodule) hH F)) := by
  have hK' := Subgroup.subgroupOf_isOpen H K hK
  let E := compactInductionCompactInductionEquiv σ hKH (H.isClosed_of_isOpen hH)
  let L := (compactInductionToInd hK).comp E.toIntertwiningMap
  let R := Φ.comp (((compactInductionToInd (σ := σ) hK').ind H.subtype).comp
    (compactInductionToInd (V := σ.compactInduction.toSubmodule) hH))
  suffices hLR : L.toLinearMap = R.toLinearMap by
    simpa only [L, R, E, IntertwiningMap.toLinearMap_apply, IntertwiningMap.comp_apply,
      Equiv.coe_toIntertwiningMap] using LinearMap.congr_fun hLR F
  -- The translates of the iterated identity-coset vectors span the source.
  refine LinearMap.ext_on (span_range_compactInduction_compactInductionUnit_eq_top hH
    (span_range_compactInduction_compactInductionUnit_eq_top (τ := σ) hK'
      (Submodule.span_univ (R := A)))) ?_
  rintro _ ⟨⟨g, _, ⟨k, w, -⟩, rfl⟩, rfl⟩
  -- Both sides send the translate by `g k` of the vector of `w` to the translate of `⟦1 ⊗ w⟧`.
  have hL : L (compactInductionUnit hH (σ.compactInduction.toRepresentation k
      (compactInductionUnit hK' w))) = IndV.mk K.subtype _ (k : G)⁻¹ w := by
    have h₂ : L (compactInductionUnit hH (compactInductionUnit hK' w)) =
        IndV.mk K.subtype _ 1 w := by
      simp only [L, E, IntertwiningMap.comp_apply, Equiv.coe_toIntertwiningMap]
      rw [compactInductionCompactInductionEquiv_compactInductionUnit hKH hH hK w,
        compactInductionToInd_compactInductionUnit]
    rw [(compactInductionUnit hH).isIntertwining]
    refine (IntertwiningMap.isIntertwining _ _ L (k : G) _).trans ?_
    rw [h₂, ind_mk, one_mul]
  have hR : R (compactInductionUnit hH (σ.compactInduction.toRepresentation k
      (compactInductionUnit hK' w))) = IndV.mk K.subtype _ (k : G)⁻¹ w := by
    simp only [R, IntertwiningMap.comp_apply]
    rw [compactInductionToInd_compactInductionUnit, IntertwiningMap.ind_mk,
      IntertwiningMap.isIntertwining, compactInductionToInd_compactInductionUnit, ind_mk, one_mul,
      hΦ, Subgroup.coe_inv]
  exact (IntertwiningMap.isIntertwining _ _ L g _).trans <|
    (congrArg _ (hL.trans hR.symm)).trans (IntertwiningMap.isIntertwining _ _ R g _).symm

end Algebraic

end Representation

namespace TauCeti.SmoothRep

open _root_.Representation

universe u v w

variable {G : Type v} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [WeaklyLocallyCompactSpace G] {H K : Subgroup G}

section Functor

variable (A : Type u) [Ring A]

/-- **Transitivity of compact induction.** For subgroups `K ≤ H` of a locally profinite group `G`,
with `H` closed, compact induction from `K` to `H` followed by compact induction from `H` to `G` is
naturally isomorphic to compact induction from `K` to `G`. Here `K` is a subgroup of `H` as
`K.subgroupOf H`, and compact induction from `K` to `G` is precomposed with restriction along the
identification `K ≃ₜ* K.subgroupOf H`. -/
noncomputable def cIndCompCIndIso (h : K ≤ H) (hH : IsClosed (H : Set G)) :
    cIndFunctor.{u, v, w} A (K.subgroupOf H) ⋙ cIndFunctor.{u, v, w} A H ≅
      resFunctor.{max v w} A
          (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom ⋙
        cIndFunctor.{u, v, w} A K :=
  NatIso.ofComponents
    (fun W ↦ mkIso (compactInductionCompactInductionEquiv W.obj.ρ h hH).toLinearEquiv fun g ↦
      (compactInductionCompactInductionEquiv W.obj.ρ h hH).isIntertwining' g)
    fun f ↦ ObjectProperty.hom_ext _ (Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext
      fun F ↦ (compactInductionCompactInductionEquiv_natural h hH f.hom.hom F).trans
        (congrArg (fun φ ↦ compactInductionMap φ _)
          (IntertwiningMap.ext (f.hom.hom.toLinearMap_res _))))))

-- The formulas below are not `@[simp]`, as the evaluation lemmas for `cIndFunctor`: `simp` first
-- normalizes the functor objects in the types of their left-hand sides.

/-- **The isomorphism `c-Ind_H^G (c-Ind_K^H W) ≅ c-Ind_K^G W` sends `F` to `g ↦ F(g)(1)`.** -/
theorem cIndCompCIndIso_hom_app_hom_hom_apply_val_val (h : K ≤ H) (hH : IsClosed (H : Set G))
    (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (F : ((cIndFunctor.{u, v, w} A H).obj ((cIndFunctor.{u, v, w} A (K.subgroupOf H)).obj W)).obj)
    (g : G) :
    (((cIndCompCIndIso.{u, v, w} A h hH).hom.app W).hom.hom F).val.val g =
      (F.val.val g).val.val 1 :=
  compactInductionCompactInductionEquiv_apply_val_val h hH F g

/-- **The isomorphism `c-Ind_K^G W ≅ c-Ind_H^G (c-Ind_K^H W)` sends `f` to
`g ↦ (k ↦ f(k g))`**, for `g` in `G` and `k` in `H`. -/
theorem cIndCompCIndIso_inv_app_hom_hom_apply_val_val_val_val (h : K ≤ H)
    (hH : IsClosed (H : Set G)) (W : SmoothRep.{max v w} A (K.subgroupOf H))
    (f : ((cIndFunctor.{u, v, w} A K).obj ((resFunctor.{max v w} A
      (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom).obj W)).obj)
    (g : G) (k : H) :
    ((((cIndCompCIndIso.{u, v, w} A h hH).inv.app W).hom.hom f).val.val g).val.val k =
      f.val.val (k * g) :=
  compactInductionCompactInductionEquiv_symm_apply_val_val_val_val h hH f g k

end Functor

section Open

variable (A : Type u) [CommRing A]

/-- **For open subgroups, transitivity of compact induction is transitivity of algebraic
induction.** Under the identification `Representation.compactInductionToInd` of compact induction
from an open subgroup with algebraic induction, the isomorphism `cIndCompCIndIso` is
`TauCeti.Rep.indFunctorSubgroupOfIso`. -/
theorem compactInductionToInd_cIndCompCIndIso_hom_app (h : K ≤ H) (hH : IsOpen (H : Set G))
    (hK : IsOpen (K : Set G)) (W : SmoothRep.{max u v w} A (K.subgroupOf H))
    (F : ((cIndFunctor.{u, v, max u w} A H).obj
      ((cIndFunctor.{u, v, max u w} A (K.subgroupOf H)).obj W)).obj) :
    compactInductionToInd (σ := ((resFunctor A (Subgroup.subgroupOfContinuousMulEquivOfLe
        h).symm.toContinuousMonoidHom).obj W).obj.ρ) hK
        (((cIndCompCIndIso.{u, v, max u w} A h (H.isClosed_of_isOpen hH)).hom.app W).hom.hom F) =
      ((Rep.indFunctorSubgroupOfIso.{u, v, w} h).hom.app W.obj).hom
        ((compactInductionToInd (σ := W.obj.ρ) (hK.preimage continuous_subtypeVal)).ind H.subtype
          (compactInductionToInd hH F)) :=
  compactInductionToInd_compactInductionCompactInductionEquiv h hH hK
    ((Rep.indFunctorSubgroupOfIso.{u, v, w} h).hom.app W.obj).hom
    (fun k w ↦ (Rep.indFunctorSubgroupOfIso_hom_app_hom_apply_mk_mk h W.obj k 1 w).trans
      (by rw [mul_one])) F

end Open

end TauCeti.SmoothRep
