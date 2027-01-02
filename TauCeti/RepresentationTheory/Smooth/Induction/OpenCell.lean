/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.CompactSupport
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.Topology.Algebra.Group.Conjugacy
public import TauCeti.Topology.LocallyConstant.CompactSupport.MapCoeff
import TauCeti.Logic.Function.Extend
import TauCeti.Topology.Algebra.Group.OpenCell
import TauCeti.Topology.LocallyConstant.Basic

/-!
# Vectors of an induced representation supported in an open cell

Let `P` and `N` be subgroups of a topological group `G` and `w` an element of `G` such that
`(p, n) ↦ p * w * n` is an open embedding of `P × N` in `G`. The image `P w N` is then an *open
cell*. Let `X` be a smooth representation of `P`. A locally constant function `t : N → X` with
compact support extends to a vector of the smooth induction `Ind_P^G X` that vanishes outside
`P w N`, by `p * w * n ↦ p • t n`. These are exactly the vectors supported in `P w N` whose support
is compact modulo `P`.

The extension by zero commutes with the right translations by `N`. If `m` normalizes `N` and
`w m = m' w` with `m' ∈ P`, then `m` sends the extension of `t` to that of `n ↦ m' • t (m⁻¹ n m)`.
So the extension by zero describes the contribution of the open cell to the restriction of
`Ind_P^G X` to the normalizer of `N`.

## Main definitions

* `TauCeti.SmoothRep.cellExtend h`: extension by zero, a linear map from the locally constant
  functions `N → X` with compact support to `Ind_P^G X`.

## Main results

* `TauCeti.SmoothRep.cellExtend_apply_mul_mul`, `TauCeti.SmoothRep.cellExtend_apply_eq_zero`: the
  values on and outside the cell.
* `TauCeti.SmoothRep.cellExtend_injective`, `TauCeti.SmoothRep.exists_cellExtend_eq`,
  `TauCeti.SmoothRep.isCompact_coindSupport_cellExtend`: the map is injective, and its image
  consists of the vectors that vanish outside the cell and have compact support modulo `P`.
* `TauCeti.SmoothRep.cellExtend_compactlySupportedRightRep`: the map is equivariant for `N`.
* `TauCeti.SmoothRep.ρ_cellExtend`: the action of an element that normalizes `N`.
* `TauCeti.SmoothRep.indFunctor_map_cellExtend`: the map is natural in `X`.

## References

* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  unpublished notes, §0.1 and §6.
* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter III, §3.1.
-/

public section

open CategoryTheory Function LocallyConstant Representation Topology
open scoped Pointwise

namespace TauCeti.SmoothRep

universe u v w'

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N : Subgroup G} {w : G} {X : SmoothRep.{max v w'} A P}

section Fun

/-- The extension by zero of `p * w * n ↦ ρ p (t n)`. -/
private noncomputable def cellFun (X : SmoothRep.{max v w'} A P) (w : G) (t : N → X.obj) :
    G → X.obj :=
  extend (fun x : P × N ↦ (x.1 : G) * w * x.2) (fun x ↦ X.obj.ρ x.1 (t x.2)) 0

omit [IsTopologicalGroup G] in
private theorem cellFun_apply_eq_zero {t : N → X.obj} {g : G}
    (hg : ∀ (p : P) (n : N), (p : G) * w * n ≠ g) : cellFun X w t g = 0 :=
  extend_apply' _ _ _ fun ⟨x, hx⟩ ↦ hg x.1 x.2 hx

variable (h : IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * w * x.2)
include h

omit [IsTopologicalGroup G] in
private theorem cellFun_apply (t : N → X.obj) (p : P) (n : N) :
    cellFun X w t (p * w * n) = X.obj.ρ p (t n) :=
  h.injective.extend_apply (fun x : P × N ↦ X.obj.ρ x.1 (t x.2)) 0 (p, n)

omit [IsTopologicalGroup G] in
private theorem cellFun_mul (t : N → X.obj) (p : P) (g : G) :
    cellFun X w t (p * g) = X.obj.ρ p (cellFun X w t g) := by
  by_cases hg : ∃ (p : P) (n : N), (p : G) * w * n = g
  · obtain ⟨p', n, rfl⟩ := hg
    have e : (p : G) * (p' * w * n) = (p * p' : P) * w * n := by
      rw [Subgroup.coe_mul]; group
    rw [e, cellFun_apply h, cellFun_apply h, map_mul, mul_apply_eq_comp]
  · push Not at hg
    rw [cellFun_apply_eq_zero hg, map_zero]
    refine cellFun_apply_eq_zero fun p' n hp ↦ hg (p⁻¹ * p') n ?_
    rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, mul_assoc, ← mul_assoc _ w, hp,
      inv_mul_cancel_left]

private theorem isLocallyConstant_cellFun (t : compactlySupported A N X.obj) :
    IsLocallyConstant (cellFun X w t.val) := by
  have := X.property
  have htc := hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 t.property)
  -- The function is an orbit map on the open set `P w S`, for the support `S` of `t`.
  let S := support t.val
  let e : P × S → G := fun y ↦ (y.1 : G) * w * (y.2 : N)
  rw [← extend_comp_eq_of_forall_notMem_range (f := e) (v := cellFun X w t.val) (e := 0)
    fun g hg ↦ ?_]
  · have he : IsOpenEmbedding e :=
      h.comp (IsOpenEmbedding.id.prodMap t.val.isClopen_support.isOpen.isOpenEmbedding_subtypeVal)
    have hr : Set.range e = (P : Set G) * ((w * ·) '' (Subtype.val '' S)) := by
      ext g
      simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_mul, SetLike.mem_coe,
        Set.exists_mem_image, exists_prop, mul_assoc, e]
    refine IsLocallyConstant.extend_zero ?_ he ?_
    · have he : cellFun X w t.val ∘ e = fun y ↦ X.obj.ρ y.1 (t.val (y.2 : N)) :=
        funext fun y ↦ cellFun_apply h t.val y.1 y.2
      rw [he, IsLocallyConstant.iff_eventually_eq]
      rintro ⟨p, n⟩
      have h₁ := (IsLocallyConstant.iff_eventually_eq _).1
        (isLocallyConstant_orbit X.obj.ρ (t.val (n : N))) p
      have h₂ := (IsLocallyConstant.iff_eventually_eq _).1
        (t.val.isLocallyConstant.comp_continuous (continuous_subtypeVal (p := (· ∈ S)))) n
      filter_upwards [h₁.prodMk_nhds h₂] with y hy
      exact (congrArg (X.obj.ρ y.1) hy.2).trans hy.1
    · rw [hr]
      exact P.isClosed_mul_of_isOpen_of_isCompact
        ((htc.image continuous_subtypeVal).image (continuous_const_mul w)) (hr ▸ he.isOpen_range)
  · by_cases hg' : ∃ (p : P) (n : N), (p : G) * w * n = g
    · obtain ⟨p, n, rfl⟩ := hg'
      have hn : t.val n = 0 := by_contra fun hn ↦ hg ⟨(p, ⟨n, hn⟩), rfl⟩
      rw [cellFun_apply h, hn, map_zero, Pi.zero_apply]
    · push Not at hg'
      exact cellFun_apply_eq_zero hg'

private theorem cellFun_mem_compactInduction
    (t : compactlySupported A N X.obj) :
    (⟨cellFun X w t.val, mem_coindV.2 (cellFun_mul h t.val)⟩ : X.obj.ρ.coindV P.subtype) ∈
      X.obj.ρ.compactInduction := by
  have hl := isLocallyConstant_cellFun h t
  have htc := hasCompactSupport_iff_isCompact_support.1 (mem_compactlySupported.1 t.property)
  refine mem_compactInduction_iff_isLocallyConstant.2 ⟨hl, ?_⟩
  -- The support modulo `P` is a closed subset of the image of the support of `t`.
  refine (htc.image (f := fun n : N ↦ (((w * n)⁻¹ : G) : G ⧸ P)) <|
    QuotientGroup.continuous_mk.comp ((continuous_const_mul w).comp
      continuous_subtypeVal).inv).of_isClosed_subset ?_ fun y hy ↦ ?_
  · refine (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).isQuotientMap.isClosed_preimage.1 ?_
    convert (LocallyConstant.isClopen_support ⟨_, hl⟩).isClosed using 1
    ext g
    exact coindSupport_mk_inv_mem_iff
  · obtain ⟨g, rfl⟩ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).surjective y
    have hg := coindSupport_mk_inv_mem_iff.1 hy
    obtain ⟨p, n, rfl⟩ : ∃ (p : P) (n : N), (p : G) * w * n = g := by
      by_contra! hg'
      exact hg (cellFun_apply_eq_zero hg')
    refine ⟨n, fun hn ↦ hg ?_, QuotientGroup.mk_inv_eq_mk_inv_iff.2 (by simp [mul_assoc])⟩
    exact (cellFun_apply h t.val p n).trans (by rw [hn, map_zero])

end Fun

variable (h : IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * w * x.2)

/-- **Extension by zero from an open cell** `P w N`: the vector of `Ind_P^G X` with value `p • t n`
at `p * w * n` and with value `0` outside `P w N`, for a locally constant function `t : N → X` with
compact support. -/
noncomputable def cellExtend :
    compactlySupported A N X.obj →ₗ[A] ((indFunctor.{u, v, w'} A P).obj X).obj where
  toFun t := ⟨⟨cellFun X w t.val, _⟩,
    (mem_compactInduction_iff.1 (cellFun_mem_compactInduction h t)).1⟩
  map_add' s t := indFunctor_obj_ext fun g ↦ by
    change cellFun X w (s + t).val g = cellFun X w s.val g + cellFun X w t.val g
    by_cases hg : ∃ (p : P) (n : N), (p : G) * w * n = g
    · obtain ⟨p, n, rfl⟩ := hg
      rw [cellFun_apply h, cellFun_apply h, cellFun_apply h, ← map_add]
      rfl
    · push Not at hg
      rw [cellFun_apply_eq_zero hg, cellFun_apply_eq_zero hg, cellFun_apply_eq_zero hg, add_zero]
  map_smul' a t := indFunctor_obj_ext fun g ↦ by
    change cellFun X w (a • t).val g = a • cellFun X w t.val g
    by_cases hg : ∃ (p : P) (n : N), (p : G) * w * n = g
    · obtain ⟨p, n, rfl⟩ := hg
      rw [cellFun_apply h, cellFun_apply h, ← map_smul]
      rfl
    · push Not at hg
      rw [cellFun_apply_eq_zero hg, cellFun_apply_eq_zero hg, smul_zero]

variable (t : compactlySupported A N X.obj)

/-- The extension of `t` has the value `ρ p (t n)` at `p * w * n`. -/
theorem cellExtend_apply_mul_mul (p : P) (n : N) :
    (cellExtend h t).val.val (p * w * n) = X.obj.ρ p (t.val n) :=
  cellFun_apply h t.val p n

/-- The extension of `t` vanishes outside `P w N`. -/
theorem cellExtend_apply_eq_zero {g : G} (hg : ∀ (p : P) (n : N), (p : G) * w * n ≠ g) :
    (cellExtend h t).val.val g = 0 :=
  cellFun_apply_eq_zero hg

/-- The extension of `t` has the value `t n` at `w * n`. -/
@[simp]
theorem cellExtend_apply_mul (n : N) : (cellExtend h t).val.val (w * n) = t.val n := by
  simpa using cellExtend_apply_mul_mul.{u, v, w'} h t 1 n

/-- The extension of `t` has compact support modulo `P`. -/
theorem isCompact_coindSupport_cellExtend : IsCompact (coindSupport (cellExtend h t).val) :=
  (mem_compactInduction_iff.1 (cellFun_mem_compactInduction h t)).2

/-- Two vectors of `Ind_P^G X` that vanish outside `P w N` are equal if they agree on `w N`. -/
theorem indFunctor_obj_ext_of_forall_mul_mul_ne {f f' : ((indFunctor.{u, v, w'} A P).obj X).obj}
    (hf : ∀ g, (∀ (p : P) (n : N), (p : G) * w * n ≠ g) → f.val.val g = 0)
    (hf' : ∀ g, (∀ (p : P) (n : N), (p : G) * w * n ≠ g) → f'.val.val g = 0)
    (hw : ∀ n : N, f.val.val (w * n) = f'.val.val (w * n)) : f = f' := by
  refine indFunctor_obj_ext fun g ↦ ?_
  by_cases hg : ∃ (p : P) (n : N), (p : G) * w * n = g
  · obtain ⟨p, n, rfl⟩ := hg
    rw [mul_assoc, indFunctor_obj_apply_mul, indFunctor_obj_apply_mul, hw]
  · push Not at hg
    rw [hf g hg, hf' g hg]

/-- Extension by zero from the open cell is injective. -/
theorem cellExtend_injective : Injective (cellExtend (X := X) h) := fun s t hst ↦
  compactlySupported.ext fun n ↦ by
    rw [← cellExtend_apply_mul h s, hst, cellExtend_apply_mul]

/-- **The image of extension by zero**: a vector of `Ind_P^G X` that vanishes outside `P w N` and
has compact support modulo `P` is the extension of its restriction to `w N`. -/
theorem exists_cellExtend_eq {f : ((indFunctor.{u, v, w'} A P).obj X).obj}
    (hf : ∀ g, (∀ (p : P) (n : N), (p : G) * w * n ≠ g) → f.val.val g = 0)
    (hfc : IsCompact (coindSupport f.val)) : ∃ t, cellExtend h t = f := by
  have hl : IsLocallyConstant f.val.val := isLocallyConstant_coindV_of_mem_smoothVectors f.property
  -- The support of `n ↦ f (w * n)` is the preimage of that of `f` in `G ⧸ P`.
  have he := Subgroup.isOpenEmbedding_mk_inv_of_isOpenEmbedding_mul h
  let t : LocallyConstant N X.obj :=
    ⟨fun n ↦ f.val.val (w * n), hl.comp_continuous (by fun_prop)⟩
  have ht : IsCompact (support t) := by
    convert he.isInducing.isCompact_preimage' hfc fun y hy ↦ ?_ using 1
    · ext n
      exact coindSupport_mk_inv_mem_iff.symm
    · obtain ⟨g, rfl⟩ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).surjective y
      obtain ⟨p, n, rfl⟩ : ∃ (p : P) (n : N), (p : G) * w * n = g := by
        by_contra! hg
        exact coindSupport_mk_inv_mem_iff.1 hy (hf g hg)
      exact ⟨n, QuotientGroup.mk_inv_eq_mk_inv_iff.2 (by simp [mul_assoc])⟩
  exact ⟨⟨t, mem_compactlySupported.2 (hasCompactSupport_iff_isCompact_support.2 ht)⟩,
    indFunctor_obj_ext_of_forall_mul_mul_ne (fun g hg ↦ cellExtend_apply_eq_zero h _ hg) hf
      fun n ↦ cellExtend_apply_mul h _ n⟩

/-- **Extension by zero is equivariant for `N`**, which acts on functions on `N` by right
translation. -/
theorem cellExtend_compactlySupportedRightRep (n : N) :
    cellExtend h (compactlySupportedRightRep A N X.obj n t) =
      ((indFunctor.{u, v, w'} A P).obj X).obj.ρ n (cellExtend h t) := by
  refine indFunctor_obj_ext_of_forall_mul_mul_ne
    (fun g hg ↦ cellExtend_apply_eq_zero h _ hg) (fun g hg ↦ ?_) fun n' ↦ ?_
  · rw [indFunctor_obj_ρ_apply_val_val]
    refine cellExtend_apply_eq_zero h _ fun p n' hn' ↦ hg p (n' * n⁻¹) ?_
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_assoc, hn', mul_inv_cancel_right]
  · rw [indFunctor_obj_ρ_apply_val_val, mul_assoc, ← Subgroup.coe_mul, cellExtend_apply_mul,
      cellExtend_apply_mul, compactlySupportedRightRep_apply_coe]

/-- **Translation of extensions.** If `m` normalizes `N` and `w m = m' w` with `m' ∈ P`, then the
translate by `m` of the extension of `t` is the extension of `n ↦ ρ m' (t (m⁻¹ n m))`. -/
theorem ρ_cellExtend {m : G} (hm : m ∈ Subgroup.normalizer (N : Set G)) {m' : P}
    (hm' : w * m = m' * w) :
    ((indFunctor.{u, v, w'} A P).obj X).obj.ρ m (cellExtend h t) =
      cellExtend h (compactlySupported.map (X.obj.ρ m')
        (compactlySupported.congrLeftₗ A X.obj (N.normalizerConj ⟨m, hm⟩).toHomeomorph t)) := by
  have hc (n : N) : (((N.normalizerConj ⟨m, hm⟩).symm n : N) : G) = m⁻¹ * n * m :=
    N.coe_normalizerConj_symm_apply _ _
  refine indFunctor_obj_ext_of_forall_mul_mul_ne (fun g hg ↦ ?_)
    (fun g hg ↦ cellExtend_apply_eq_zero h _ hg) fun n ↦ ?_
  · rw [indFunctor_obj_ρ_apply_val_val]
    refine cellExtend_apply_eq_zero h _ fun p n hn ↦
      hg (p * m'⁻¹) (N.normalizerConj ⟨m, hm⟩ n) ?_
    have hw : (m' : G)⁻¹ * w * m = w := by rw [mul_assoc, hm', inv_mul_cancel_left]
    rw [N.coe_normalizerConj_apply]
    calc ((p * m'⁻¹ : P) : G) * w * (m * n * m⁻¹)
      _ = p * ((m' : G)⁻¹ * w * m) * n * m⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      _ = g := by rw [hw, hn, mul_inv_cancel_right]
  · have e : w * n * m = m' * w * ((N.normalizerConj ⟨m, hm⟩).symm n : N) := by
      rw [hc, ← hm']
      group
    rw [indFunctor_obj_ρ_apply_val_val, e, cellExtend_apply_mul_mul, cellExtend_apply_mul,
      compactlySupported.map_apply, compactlySupported.congrLeftₗ_apply]
    rfl

/-- Extension by zero is natural in the inducing representation. -/
theorem indFunctor_map_cellExtend {Y : SmoothRep.{max v w'} A P} (g : X ⟶ Y) :
    ((indFunctor.{u, v, w'} A P).map g).hom.hom (cellExtend h t) =
      cellExtend h (compactlySupported.map g.hom.hom.toLinearMap t) := by
  refine indFunctor_obj_ext_of_forall_mul_mul_ne (fun x hx ↦ ?_)
    (fun x hx ↦ cellExtend_apply_eq_zero h _ hx) fun n ↦ ?_
  · rw [indFunctor_map_hom_hom_apply_val_val, cellExtend_apply_eq_zero h _ hx, map_zero]
  · rw [indFunctor_map_hom_hom_apply_val_val, cellExtend_apply_mul, cellExtend_apply_mul,
      compactlySupported.map_apply]
    rfl

end TauCeti.SmoothRep
