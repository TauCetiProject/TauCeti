/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact
public import TauCeti.Topology.Algebra.Group.BigCell
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Basic
import TauCeti.Logic.Function.Extend
import TauCeti.Data.Nat.Cast.Field
import TauCeti.RepresentationTheory.EquivariantExtension
import TauCeti.Topology.Algebra.Group.Compact
import TauCeti.Topology.Algebra.Group.Subgroup

/-!
# Smooth induction and the open big cell

Let `P` be a subgroup of a topological group `G` with an open big cell `P w N = G \ P`
(`Subgroup.HasOpenBigCell`), and let `X` be a smooth representation of `P`. The vectors `f` of
`Ind_P^G X` with `f 1 = 0` are the ones supported on the big cell. They are determined by the
function `n ↦ f (w * n)` on `N`, which is locally constant, with compact support if `f` has compact
support modulo `P`; this holds for every `f` if `G ⧸ P` is compact. This file computes the image of
these vectors in the coinvariants `(Ind_P^G X)_N`.

For a compact open subgroup `U` of `N` and a vector `x` of `X`, the *cell section* `f_{U,x}` is the
vector of `Ind_P^G X` supported on `P w U` with `f_{U,x} (w * u) = x` for `u ∈ U`. For `U ≤ V` the
class of `f_{V,x}` in the coinvariants is `[V : U]` times the class of `f_{U,x}`.

Suppose that `N` is a directed union of compact open subgroups whose pro-orders are invertible in
the commutative coefficient ring `A`. Then for fixed `U` the map `x ↦ [f_{U,x}]` is an isomorphism
of `X` with the space of classes of vectors `f` with `f 1 = 0` and with compact support modulo `P`.

Let `m` be an element of `G` that normalizes `N`, with `m' = w m w⁻¹ ∈ P`. If conjugation by `m` on
`N` has modulus `q ^ k` for a natural number `q` that is a unit in `A`, then
`m [f_{U,x}] = q ^ k [f_{U, m' x}]`. The proofs use averages over compact subgroups and no Haar
measure, so that the coefficients can be any commutative ring.

## Main definitions

* `TauCeti.SmoothRep.cellSection`: the linear map `x ↦ f_{U,x}`.

## Main results

* `TauCeti.SmoothRep.cellSection_apply_mul_mul_of_mem`,
  `TauCeti.SmoothRep.cellSection_apply_eq_zero`: the values of a cell section on and outside
  `P w U`.
* `TauCeti.SmoothRep.isCompact_coindSupport_cellSection`: the support of `f_{U,x}` modulo `P` is
  compact.
* `TauCeti.SmoothRep.le_stabilizer_cellSection`: the elements of `U` fix `f_{U,x}`.
* `TauCeti.SmoothRep.ρ_weyl_cellSection_apply_one`: the translate of `f_{U,x}` by `w` has the value
  `x` at `1`.
* `TauCeti.SmoothRep.ρ_cellSection`: the translate of `f_{U,x}` by an element `m` of `G` with
  `w m w⁻¹ ∈ P` and `m U m⁻¹ ≤ N`.
* `TauCeti.SmoothRep.relNorm_cellSection`: the relative norm of `f_{U,x}` from `U` to `V` is
  `f_{V,x}`.
* `TauCeti.SmoothRep.relIndex_smul_coinvariantsMk_cellSection`: comparison of the classes for two
  subgroups `U`.
* `TauCeti.SmoothRep.coinvariantsMk_ρ_cellSection`: the action on the classes of an element `m`
  that normalizes `N`, with `w m w⁻¹ ∈ P`.
* `TauCeti.SmoothRep.coinvariantsMk_cellSection_eq_zero_iff`: the map `x ↦ [f_{U,x}]` is injective.
* `TauCeti.SmoothRep.exists_coinvariantsMk_cellSection_eq`: its image contains the class of every
  `f` with `f 1 = 0` and with compact support modulo `P`. For such an `f` the function
  `n ↦ f (w * n)` has compact support, by
  `TauCeti.SmoothRep.isCompact_setOf_apply_weyl_mul_ne_zero_of_hasOpenBigCell`.
* `TauCeti.SmoothRep.nonempty_coinvariants_indFunctor_linearEquiv_prod_of_hasOpenBigCell`: if `N`
  acts trivially on `X` and `G ⧸ P` is compact, then `(Ind_P^G X)_N` is, as a module, the sum of two
  copies of `X`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.3.
-/

public section

open CategoryTheory Function Representation Topology
open scoped Pointwise

namespace TauCeti.SmoothRep

universe u v w'

variable {A : Type u} [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N U V : Subgroup G} {w : G} {X : SmoothRep.{max v w'} A P}

/-! ### Cell functions -/

section CellFun

/-- The function on `G` with value `ρ p x` at `p * w * u`, for `p ∈ P` and `u ∈ U`, and with value
`0` outside `P w U`: the equivariant extension of the value `x` at `w`. -/
private noncomputable abbrev cellFun (X : SmoothRep.{max v w'} A P) (w : G) (U : Subgroup G)
    (x : X.obj) : G → X.obj :=
  X.obj.ρ.cosetExtension P.subtype (fun _ : Unit ↦ w) U fun _ ↦ x

variable (h : P.HasOpenBigCell N w) (hUN : U ≤ N) (x : X.obj)

include h hUN

omit [IsTopologicalGroup G] in
private theorem cosetCompatible_cellFun :
    X.obj.ρ.CosetCompatible P.subtype (fun _ : Unit ↦ w) U fun _ ↦ x := by
  refine (X.obj.ρ.cosetCompatible_iff _ _ _ _).2 fun p _ _ hp ↦ ?_
  have hp₁ : p = 1 := (h.mul_mul_inj (n := 1) (n' := ⟨_, hUN hp⟩).1 (by simp [mul_assoc])).1
  rw [hp₁, map_one, one_apply_eq_self]

omit [IsTopologicalGroup G] in
private theorem cellFun_apply_of_mem (p : P) {n : G} (hn : n ∈ U) :
    cellFun X w U x (p * w * n) = X.obj.ρ p x :=
  X.obj.ρ.cosetExtension_eq_of_mk_eq P.subtype _ U _ (cosetCompatible_cellFun h hUN x) (h := ())
    (QuotientGroup.mk_mul_of_mem _ hn).symm

omit [IsTopologicalGroup G] in
omit h hUN in
private theorem cellFun_apply_eq_zero_of_forall_ne {g : G}
    (hg : ∀ (p : P) (u : U), (p : G) * w * u ≠ g) : cellFun X w U x g = 0 :=
  X.obj.ρ.cosetExtension_eq_zero_of_not_exists P.subtype _ U _ fun ⟨p, _, hp⟩ ↦
    hg p ⟨_, QuotientGroup.eq.1 hp⟩ (mul_inv_cancel_left _ _)

private theorem isLocallyConstant_cellFun (ho : IsOpen (U.subgroupOf N : Set N))
    (hc : IsCompact (U : Set G)) : IsLocallyConstant (cellFun X w U x) := by
  have := X.property
  -- On the open set `P w U` the function is an orbit map of `X`.
  rw [← extend_comp_eq_of_forall_notMem_range (f := fun y : P × U ↦ (y.1 : G) * w * y.2)
    (v := cellFun X w U x) (e := 0) fun g hg ↦
      cellFun_apply_eq_zero_of_forall_ne x fun p u hu ↦ hg ⟨(p, u), hu⟩]
  refine IsLocallyConstant.extend_zero ?_ (h.isOpenEmbedding_of_isOpen hUN ho) ?_
  · have he : cellFun X w U x ∘ (fun y : P × U ↦ (y.1 : G) * w * y.2) = fun y ↦ X.obj.ρ y.1 x :=
      funext fun y ↦ cellFun_apply_of_mem h hUN x y.1 y.2.property
    exact he ▸ (isLocallyConstant_orbit X.obj.ρ x).comp_continuous continuous_fst
  -- The range is `P w U`, the product of a closed and of a compact set.
  convert h.isClosed.mul_right_of_isCompact (hc.image (continuous_const_mul w)) using 1
  ext g
  simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_mul, SetLike.mem_coe,
    Set.exists_mem_image, exists_prop, mul_assoc]

private theorem cellFun_mem_compactInduction (ho : IsOpen (U.subgroupOf N : Set N))
    (hc : IsCompact (U : Set G)) :
    (⟨cellFun X w U x, mem_coindV.2 <|
      X.obj.ρ.cosetExtension_mul_left P.subtype _ U _ (cosetCompatible_cellFun h hUN x)⟩ :
        X.obj.ρ.coindV P.subtype) ∈ X.obj.ρ.compactInduction := by
  have hl := isLocallyConstant_cellFun h hUN x ho hc
  refine mem_compactInduction_iff_isLocallyConstant.2 ⟨hl, ?_⟩
  -- The support modulo `P` is a closed subset of the image of `U` under `u ↦ (w * u)⁻¹ P`.
  refine (hc.image (f := fun u ↦ (((w * u)⁻¹ : G) : G ⧸ P)) <| QuotientGroup.continuous_mk.comp
    (continuous_const_mul w).inv).of_isClosed_subset ?_ fun y hy ↦ ?_
  · refine (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).isQuotientMap.isClosed_preimage.1 ?_
    convert (LocallyConstant.isClopen_support ⟨_, hl⟩).isClosed using 1
    ext g
    exact coindSupport_mk_inv_mem_iff
  · obtain ⟨g, rfl⟩ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).surjective y
    obtain ⟨p, u, rfl⟩ : ∃ (p : P) (u : U), (p : G) * w * u = g := by
      by_contra! hg
      exact coindSupport_mk_inv_mem_iff.1 hy (cellFun_apply_eq_zero_of_forall_ne x hg)
    exact ⟨u, u.property, QuotientGroup.mk_inv_eq_mk_inv_iff.2 (by simp [mul_assoc])⟩

end CellFun

/-! ### Cell sections -/

section CellSection

variable (h : P.HasOpenBigCell N w)
include h

omit [IsTopologicalGroup G] in
/-- A vector `f` of `Ind_P^G X` is determined by `f 1` and by the values `f (w * n)`. -/
theorem indFunctor_obj_ext_of_hasOpenBigCell [SeparatelyContinuousMul G]
    {f f' : ((indFunctor.{u, v, w'} A P).obj X).obj}
    (h₁ : f.val.val 1 = f'.val.val 1) (hw : ∀ n ∈ N, f.val.val (w * n) = f'.val.val (w * n)) :
    f = f' := by
  have hcov := indFunctor_obj_apply_mul.{u, v, w'} X
  refine indFunctor_obj_ext fun g ↦ ?_
  by_cases hg : g ∈ P
  · rw [← mul_one g, hcov f ⟨g, hg⟩, hcov f' ⟨g, hg⟩, h₁]
  · obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hg
    rw [mul_assoc, hcov, hcov, hw n n.property]

/-- If a vector `f` of the coinduction from `P` has compact support modulo `P` and `f 1 = 0`, then
the function `n ↦ f (w * n)` on `N` has compact support. -/
theorem isCompact_setOf_apply_weyl_mul_ne_zero_of_hasOpenBigCell {W : Type*} [AddCommMonoid W]
    [Module A W] {σ : Representation A P W} {f : σ.coindV P.subtype}
    (hfc : IsCompact (coindSupport f)) (hf : f.val 1 = 0) :
    IsCompact {n : N | f.val (w * n) ≠ 0} := by
  convert h.isOpenEmbedding_mk_inv.isInducing.isCompact_preimage' hfc fun q hq ↦ ?_ using 1
  · ext n
    exact coindSupport_mk_inv_mem_iff.symm
  · obtain ⟨g, rfl⟩ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).surjective q
    have hgP : g ∉ P := fun hgP ↦ coindSupport_mk_inv_mem_iff.1 hq <| by
      simpa [hf] using mem_coindV.1 f.property ⟨g, hgP⟩ 1
    obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hgP
    exact ⟨n, QuotientGroup.mk_inv_eq_mk_inv_iff.2 (by simp [mul_assoc])⟩

variable (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))

/-- **The cell section** `f_{U,x}`, linear in `x`: the vector of `Ind_P^G X` supported on `P w U`
with `f_{U,x} (w * u) = x` for `u` in the compact open subgroup `U` of `N`. -/
noncomputable def cellSection : X.obj →ₗ[A] ((indFunctor.{u, v, w'} A P).obj X).obj where
  toFun x := ⟨⟨cellFun X w U x, _⟩,
    (mem_compactInduction_iff.1 (cellFun_mem_compactInduction h hUN x ho hc)).1⟩
  map_add' x y := indFunctor_obj_ext fun g ↦
    X.obj.ρ.cosetExtension_add P.subtype _ U (fun _ ↦ x) (fun _ ↦ y) g
  map_smul' a x := indFunctor_obj_ext fun g ↦
    X.obj.ρ.cosetExtension_smul P.subtype _ U a (fun _ ↦ x) g

variable (x : X.obj)

/-- The cell section `f_{U,x}` has the value `ρ p x` at `p * w * n`, for `p ∈ P` and `n ∈ U`. -/
theorem cellSection_apply_mul_mul_of_mem (p : P) {n : G} (hn : n ∈ U) :
    (cellSection h hUN ho hc x).val.val (p * w * n) = X.obj.ρ p x :=
  cellFun_apply_of_mem h hUN x p hn

/-- The cell section `f_{U,x}` vanishes outside `P w U`. -/
theorem cellSection_apply_eq_zero {g : G} (hg : ∀ (p : P) (u : U), (p : G) * w * u ≠ g) :
    (cellSection h hUN ho hc x).val.val g = 0 :=
  cellFun_apply_eq_zero_of_forall_ne x hg

/-- A cell section vanishes on `P`, the complement of the big cell. -/
@[simp]
theorem cellSection_apply_coe (p : P) : (cellSection h hUN ho hc x).val.val p = 0 :=
  cellSection_apply_eq_zero h hUN ho hc x fun p' u hu ↦
    h.mul_mul_notMem p' ⟨u, hUN u.property⟩ (hu ▸ p.property)

/-- A cell section vanishes at `1`. -/
@[simp]
theorem cellSection_apply_one : (cellSection h hUN ho hc x).val.val 1 = 0 :=
  cellSection_apply_coe h hUN ho hc x 1

/-- The cell section `f_{U,x}` has the value `x` on `w U`. -/
theorem cellSection_apply_weyl_mul_of_mem {n : G} (hn : n ∈ U) :
    (cellSection h hUN ho hc x).val.val (w * n) = x := by
  simpa using cellSection_apply_mul_mul_of_mem.{u, v, w'} h hUN ho hc x 1 hn

/-- The cell section `f_{U,x}` has the value `x` at `w`. -/
@[simp]
theorem cellSection_apply_weyl : (cellSection h hUN ho hc x).val.val w = x := by
  simpa using cellSection_apply_weyl_mul_of_mem.{u, v, w'} h hUN ho hc x U.one_mem

/-- The cell section `f_{U,x}` vanishes at `w * n` for `n ∈ N` outside `U`. -/
theorem cellSection_apply_weyl_mul_of_notMem {n : G} (hn : n ∈ N) (hnU : n ∉ U) :
    (cellSection h hUN ho hc x).val.val (w * n) = 0 :=
  cellSection_apply_eq_zero h hUN ho hc x fun p u hu ↦ hnU <| by
    have hun := (h.mul_mul_inj (p' := 1) (n := ⟨u, hUN u.property⟩) (n' := ⟨n, hn⟩)).1
      (by simpa using hu)
    exact Subtype.mk_eq_mk.1 hun.2 ▸ u.property

/-- The cell section `f_{U,x}` has compact support modulo `P`, so that it is a vector of the compact
induction from `P`. -/
theorem isCompact_coindSupport_cellSection :
    IsCompact (coindSupport (cellSection h hUN ho hc x).val) :=
  (mem_compactInduction_iff.1 (cellFun_mem_compactInduction h hUN x ho hc)).2

/-- The elements of `U` fix the cell section `f_{U,x}`. -/
theorem le_stabilizer_cellSection :
    U ≤ stabilizer ((indFunctor.{u, v, w'} A P).obj X).obj.ρ (cellSection h hUN ho hc x) :=
  fun u hu ↦ mem_stabilizer.2 <| indFunctor_obj_ext fun g ↦ by
    rw [indFunctor_obj_ρ_apply_val_val]
    exact X.obj.ρ.cosetExtension_mul_right P.subtype _ U (fun _ ↦ x) g hu

/-- The translate by `w` of the cell section `f_{U,x}` has the value `x` at `1`. -/
theorem ρ_weyl_cellSection_apply_one :
    (((indFunctor.{u, v, w'} A P).obj X).obj.ρ w (cellSection h hUN ho hc x)).val.val 1 = x := by
  rw [indFunctor_obj_ρ_apply_val_val, one_mul, cellSection_apply_weyl]

/-- The cell section is natural in the inducing representation. -/
theorem indFunctor_map_cellSection {Y : SmoothRep.{max v w'} A P} (g : X ⟶ Y) (x : X.obj) :
    ((indFunctor.{u, v, w'} A P).map g).hom.hom (cellSection h hUN ho hc x) =
      cellSection h hUN ho hc (g.hom.hom x) := by
  refine indFunctor_obj_ext_of_hasOpenBigCell h ?_ fun n hn ↦ ?_
  · rw [indFunctor_map_hom_hom_apply_val_val, cellSection_apply_one, cellSection_apply_one,
      map_zero]
  · rw [indFunctor_map_hom_hom_apply_val_val]
    by_cases hnU : n ∈ U
    · rw [cellSection_apply_weyl_mul_of_mem h _ _ _ _ hnU,
        cellSection_apply_weyl_mul_of_mem h _ _ _ _ hnU]
    · rw [cellSection_apply_weyl_mul_of_notMem h _ _ _ _ hn hnU,
        cellSection_apply_weyl_mul_of_notMem h _ _ _ _ hn hnU, map_zero]

/-- **Translation of cell sections.** If `w m = m' w` with `m' ∈ P`, then `m f_{U,x} = f_{V, m' x}`
for `V = m U m⁻¹`, if `V` is contained in `N`. -/
theorem ρ_cellSection {m : G} {m' : P} (hm' : w * m = m' * w)
    (hV : U.map (MulAut.conj m).toMonoidHom = V) (hVN : V ≤ N)
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G)) :
    ((indFunctor.{u, v, w'} A P).obj X).obj.ρ m (cellSection h hUN ho hc x) =
      cellSection h hVN hVo hVc (X.obj.ρ m' x) := by
  refine indFunctor_obj_ext fun g ↦ ?_
  rw [indFunctor_obj_ρ_apply_val_val]
  by_cases hg : ∃ (p : P) (v : V), (p : G) * w * v = g
  · obtain ⟨p, v, rfl⟩ := hg
    obtain ⟨u, hu, huv⟩ : ∃ u ∈ U, m * u * m⁻¹ = v := by simpa using hV.ge v.property
    have hpv : (p : G) * w * v * m = (p * m' : P) * w * u := by
      rw [← huv, Subgroup.coe_mul, mul_assoc (p : G) m', ← hm']
      group
    rw [hpv, cellSection_apply_mul_mul_of_mem h _ _ _ _ _ hu,
      cellSection_apply_mul_mul_of_mem h _ _ _ _ _ v.property, map_mul, mul_apply_eq_comp]
  · rw [cellSection_apply_eq_zero h _ _ _ _ fun p v hv ↦ hg ⟨p, v, hv⟩]
    -- If `g m = p w u`, then `g = p m'⁻¹ w (m u m⁻¹)`.
    refine cellSection_apply_eq_zero h _ _ _ _ fun p u hu ↦
      hg ⟨p * m'⁻¹, ⟨m * u * m⁻¹, hV ▸ ⟨u, u.property, rfl⟩⟩, ?_⟩
    have hw : (m' : G)⁻¹ * w * m = w := by rw [mul_assoc, hm', inv_mul_cancel_left]
    calc ((p * m'⁻¹ : P) : G) * w * (m * u * m⁻¹)
      _ = p * ((m' : G)⁻¹ * w * m) * u * m⁻¹ := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      _ = g := by rw [hw, hu, mul_inv_cancel_right]

/-- **The relative norm of a cell section** `f_{U,x}` from `U` to a larger compact open subgroup `V`
of `N` is the cell section `f_{V,x}`: the set `w V` is the disjoint union of the translates of
`w U`. -/
theorem relNorm_cellSection (hUV : U ≤ V) (hVN : V ≤ N) (hVo : IsOpen (V.subgroupOf N : Set N))
    (hVc : IsCompact (V : Set G)) [Fintype (V ⧸ U.subgroupOf V)] :
    relNorm (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp V.subtype) (U.subgroupOf V)
        (cellSection h (hUV.trans hVN) ho hc x) = cellSection h hVN hVo hVc x := by
  set f := cellSection h (hUV.trans hVN) ho hc x
  have hev (g : G) : (relNorm (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp V.subtype)
      (U.subgroupOf V) f).val.val g = ∑ q : V ⧸ U.subgroupOf V, f.val.val (g * (q.out : V)) := by
    rw [← indEval_apply, relNorm_apply, map_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [indEval_apply, MonoidHom.comp_apply, indFunctor_obj_ρ_apply_val_val,
        Subgroup.subtype_apply]
  refine indFunctor_obj_ext_of_hasOpenBigCell h ?_ fun n hn ↦ ?_
  · rw [hev, cellSection_apply_one]
    exact Finset.sum_eq_zero fun q _ ↦ by
      rw [one_mul]
      exact cellSection_apply_coe h _ ho hc x ⟨_, h.le (hVN q.out.property)⟩
  simp only [hev, mul_assoc]
  by_cases hnV : n ∈ V
  · -- Only the coset of `n⁻¹` contributes.
    have hmem (q : V ⧸ U.subgroupOf V) :
        n * (q.out : V) ∈ U ↔ ((⟨n, hnV⟩⁻¹ : V) : V ⧸ U.subgroupOf V) = q := by
      conv_rhs => rw [← QuotientGroup.out_eq' q, QuotientGroup.eq, inv_inv,
        Subgroup.mem_subgroupOf, Subgroup.coe_mul]
    rw [cellSection_apply_weyl_mul_of_mem h _ _ _ _ hnV, Finset.sum_eq_single _
      (fun q _ hq ↦ cellSection_apply_weyl_mul_of_notMem h _ _ _ _
        (N.mul_mem hn (hVN q.out.property)) fun hq' ↦ hq ((hmem q).1 hq').symm) (by simp)]
    exact cellSection_apply_weyl_mul_of_mem h _ _ _ _ ((hmem _).2 rfl)
  · rw [cellSection_apply_weyl_mul_of_notMem h _ _ _ _ hn hnV]
    exact Finset.sum_eq_zero fun q _ ↦ cellSection_apply_weyl_mul_of_notMem h _ _ _ _
      (N.mul_mem hn (hVN q.out.property)) fun hq ↦
        hnV ((V.mul_mem_cancel_right q.out.property).1 (hUV hq))

end CellSection

/-! ### Averages -/

section Average

variable {A : Type u} [CommRing A] {X : SmoothRep.{max v w'} A P} (h : P.HasOpenBigCell N w)
  (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))

include h in
/-- If `f` vanishes at `1` and on `w (N \ U)`, then its average over `U` is a cell section. -/
private theorem smoothAverage_eq_cellSection [CompactSpace U] (hU : HasUnitProOrder A U)
    {f : ((indFunctor.{u, v, w'} A P).obj X).obj} (hf : f.val.val 1 = 0)
    (hfU : ∀ n ∈ N, n ∉ U → f.val.val (w * n) = 0) :
    smoothAverage (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp U.subtype) hU f =
      cellSection h hUN ho hc ((smoothAverage
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp U.subtype) hU f).val.val w) := by
  set ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ
  set F := smoothAverage (ρ.comp U.subtype) hU f
  -- If evaluation at a point is constant on the orbit of `f`, it does not see the average.
  have key (g : G) (hg : ∀ u : U, f.val.val (g * u) = f.val.val g) : F.val.val g = f.val.val g := by
    rw [← indEval_apply, ← indEval_apply]
    refine map_smoothAverage_of_forall_apply_eq (ρ.comp U.subtype) hU (indEval P X g) fun u ↦ ?_
    rw [indEval_apply, indEval_apply, MonoidHom.comp_apply, indFunctor_obj_ρ_apply_val_val]
    exact hg u
  refine indFunctor_obj_ext_of_hasOpenBigCell h ?_ fun n hn ↦ ?_
  · rw [cellSection_apply_one, key 1 fun u ↦ by
      rw [one_mul, indFunctor_obj_apply_eq_zero_of_mem hf (h.le (hUN u.property)), hf], hf]
  · by_cases hnU : n ∈ U
    · rw [cellSection_apply_weyl_mul_of_mem h _ _ _ _ hnU, ← indFunctor_obj_ρ_apply_val_val X n F w]
      exact congrArg (fun k ↦ k.val.val w)
        (apply_smoothAverage_apply (ρ.comp U.subtype) hU ⟨n, hnU⟩ f)
    · rw [cellSection_apply_weyl_mul_of_notMem h _ _ _ _ hn hnU, key _ fun u ↦ ?_, hfU n hn hnU]
      rw [hfU n hn hnU, mul_assoc]
      exact hfU _ (N.mul_mem hn (hUN u.property))
        fun hnu ↦ hnU ((U.mul_mem_cancel_right u.property).1 hnu)

/-- The average of `f_{U,x}` over a larger compact open subgroup `V` is `f_{V, x / [V : U]}`. -/
private theorem smoothAverage_cellSection [CompactSpace V] (hUV : U ≤ V) (hVN : V ≤ N)
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G))
    (hV : HasUnitProOrder A V) (x : X.obj) :
    smoothAverage (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp V.subtype) hV
        (cellSection h (hUV.trans hVN) ho hc x) =
      cellSection h hVN hVo hVc (Ring.inverse (U.relIndex V : A) • x) := by
  have hH : IsOpen (U.subgroupOf V : Set V) := ho.preimage (Subgroup.continuous_inclusion hVN)
  have := (U.subgroupOf V).quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (V ⧸ U.subgroupOf V)
  have hs : U.subgroupOf V ≤ stabilizer
      (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp V.subtype)
        (cellSection h (hUV.trans hVN) ho hc x) := fun u hu ↦ by
    rw [mem_stabilizer, MonoidHom.comp_apply, Subgroup.subtype_apply]
    exact mem_stabilizer.1 (le_stabilizer_cellSection h _ ho hc x (Subgroup.mem_subgroupOf.1 hu))
  rw [smoothAverage_apply_eq_relNorm _ hV hH hs,
    relNorm_cellSection h ho hc x hUV hVN hVo hVc, map_smul, Subgroup.relIndex]

end Average

/-! ### Classes in the coinvariants -/

section Coinvariants

variable {A : Type u} [CommRing A] {X : SmoothRep.{max v w'} A P} (h : P.HasOpenBigCell N w)

/-- For `U ≤ V`, the class of `f_{V,x}` is `[V : U]` times the class of `f_{U,x}`. -/
theorem coinvariantsMk_cellSection_eq_relIndex_smul (hUV : U ≤ V) (hVN : V ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G))
    (x : X.obj) :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
        (cellSection h hVN hVo hVc x) =
      (U.relIndex V : A) • Coinvariants.mk
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
          (cellSection h (hUV.trans hVN) ho hc x) := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc
  have := (U.subgroupOf V).quotient_finite_of_isOpen
    (ho.preimage (Subgroup.continuous_inclusion hVN))
  have := Fintype.ofFinite (V ⧸ U.subgroupOf V)
  -- Modulo the augmentation submodule, the relative norm is multiplication by the index.
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, Coinvariants.mk_eq_iff,
    ← relNorm_cellSection h ho hc x hUV hVN hVo hVc]
  exact coinvariantsKer_comp_le
    (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) (Subgroup.inclusion hVN)
      (relNorm_sub_index_nsmul_mem _)

/-- For compact open subgroups `U` and `V` of `N`, the classes of `f_{U,x}` and `f_{V,x}` are
`[U : U ∩ V]` and `[V : U ∩ V]` times the class of `f_{U ∩ V, x}`. -/
private theorem exists_coinvariantsMk_cellSection_eq_relIndex_smul (hUN : U ≤ N) (hVN : V ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G)) (x : X.obj) :
    ∃ z, Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
          (cellSection h hUN ho hc x) = (V.relIndex U : A) • z ∧
      Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
          (cellSection h hVN hVo hVc x) = (U.relIndex V : A) • z := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hc
  have hDo : IsOpen ((U ⊓ V).subgroupOf N : Set N) := by
    rw [Subgroup.subgroupOf, Subgroup.comap_inf]
    exact ho.inter hVo
  have hDc : IsCompact ((U ⊓ V : Subgroup G) : Set G) :=
    isCompact_iff_compactSpace.2 <| Subgroup.compactSpace_of_le_of_isOpen_subgroupOf inf_le_left
      (hDo.preimage (Subgroup.continuous_inclusion hUN))
  refine ⟨Coinvariants.mk _ (cellSection h (inf_le_left.trans hUN) hDo hDc x), ?_, ?_⟩
  · rw [coinvariantsMk_cellSection_eq_relIndex_smul h inf_le_left hUN hDo hDc ho hc,
      Subgroup.inf_relIndex_left]
  · rw [coinvariantsMk_cellSection_eq_relIndex_smul h inf_le_right hVN hDo hDc hVo hVc,
      Subgroup.inf_relIndex_right]

/-- **Comparison of the classes of cell sections for two subgroups**:
`[U : U ∩ V] • [f_{V,x}] = [V : U ∩ V] • [f_{U,x}]` for compact open subgroups `U` and `V` of
`N`. -/
theorem relIndex_smul_coinvariantsMk_cellSection (hUN : U ≤ N) (hVN : V ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G)) (x : X.obj) :
    (V.relIndex U : A) • Coinvariants.mk
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) (cellSection h hVN hVo hVc x) =
      (U.relIndex V : A) • Coinvariants.mk
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) (cellSection h hUN ho hc x) := by
  obtain ⟨z, hU, hV⟩ := exists_coinvariantsMk_cellSection_eq_relIndex_smul h hUN hVN ho hc hVo hVc x
  rw [hU, hV, smul_comm]

/-- **The action on the classes of cell sections.** Let `m` normalize `N`, with `w m = m' w` for
`m' ∈ P`, and suppose that conjugation by `m` on `N` has modulus `q ^ k`. If `a` is a unit of `A`
with `a = q`, then `m [f_{U,x}] = a ^ k [f_{U, m' x}]`. -/
theorem coinvariantsMk_ρ_cellSection [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
    (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) {m : G}
    (hmN : m ∈ Subgroup.normalizer (N : Set G)) {m' : P} (hm' : w * m = m' * w) {q : ℕ}
    {a : Aˣ} (ha : (a : A) = q) {k : ℤ} (hk : N.conjModulus ⟨m, hmN⟩ = (q : ℚ≥0) ^ k) (x : X.obj) :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ m (cellSection h hUN ho hc x)) =
      a ^ k • Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
        (cellSection h hUN ho hc (X.obj.ρ m' x)) := by
  let V : Subgroup G := U.map (MulAut.conj m).toMonoidHom
  have hVN : V ≤ N := by
    rw [← Subgroup.mem_normalizer_iff_map_conj_eq.1 hmN]
    exact Subgroup.map_mono hUN
  have hVc : IsCompact (V : Set G) := by
    rw [Subgroup.coe_map]
    exact hc.image ((continuous_const_mul m).mul_const m⁻¹)
  have hVo : IsOpen (V.subgroupOf N : Set N) := by
    convert ho.preimage (N.normalizerConj ⟨m, hmN⟩).symm.continuous using 1
    ext n
    exact (Subgroup.mem_map_equiv (f := MulAut.conj m)).trans (by simp [Subgroup.mem_subgroupOf])
  rw [Subgroup.conjModulus_apply_eq_indexRatio _ hUN ho hc, Subgroup.indexRatio_def] at hk
  have hindex : (U.relIndex V : A) = ((a ^ k : Aˣ) : A) * V.relIndex U :=
    Nat.cast_eq_zpow_mul_of_div_eq_zpow hk ha
  -- Both sides are multiples of the class of `f_{U ∩ V, m' x}`.
  obtain ⟨z, hzU, hzV⟩ :=
    exists_coinvariantsMk_cellSection_eq_relIndex_smul h hUN hVN ho hc hVo hVc (X.obj.ρ m' x)
  rw [ρ_cellSection h hUN ho hc x hm' rfl hVN hVo hVc, hzU, hzV, hindex, Units.smul_def, smul_smul]

section Exhaustion

variable {κ : Type*} {K : κ → Subgroup G} (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
  (hKo : ∀ i, IsOpen ((K i).subgroupOf N : Set N)) (hKc : ∀ i, IsCompact (K i : Set G))
  (hKA : ∀ i, HasUnitProOrder A (K i)) [Nonempty κ]

include hK hN hKo hKc hKA in
/-- **The class of a cell section determines the vector**: if `N` is a directed union of compact
open subgroups of invertible pro-order, then `[f_{U,x}] = 0` only for `x = 0`. -/
theorem coinvariantsMk_cellSection_eq_zero_iff (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N))
    (hc : IsCompact (U : Set G)) {x : X.obj} :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
      (cellSection h hUN ho hc x) = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero, map_zero]⟩
  have (i : κ) : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hKc i)
  set ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ
  obtain ⟨i, hi⟩ := (ρ.mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero hK hN
    hKA).1 ((Coinvariants.mk_eq_zero _).1 hx)
  -- Enlarge `K i` so that it contains `U`.
  obtain ⟨j, hj⟩ := Subgroup.exists_subset_of_isCompact hK hN hKo hc hUN
  obtain ⟨l, hil, hjl⟩ := hK i j
  have hUl : U ≤ K l := le_trans hj hjl
  have hl : smoothAverage (ρ.comp (K l).subtype) (hKA l) (cellSection h hUN ho hc x) = 0 := by
    rw [← LinearMap.mem_ker, ker_smoothAverage] at hi ⊢
    exact coinvariantsKer_comp_le (ρ.comp (K l).subtype) (Subgroup.inclusion hil) hi
  have hlN : K l ≤ N := hN ▸ le_iSup K l
  rw [smoothAverage_cellSection h ho hc hUl hlN (hKo l) (hKc l) (hKA l)] at hl
  have hw := congrArg (indEval P X w) hl
  rw [indEval_apply, cellSection_apply_weyl, map_zero] at hw
  have hu : IsUnit (U.relIndex (K l) : A) :=
    (hKA l).isUnit_index (H := U.subgroupOf (K l)) (ho.preimage (Subgroup.continuous_inclusion hlN))
  exact hu.ringInverse.smul_eq_zero.1 hw

include hK hN hKo hKc hKA in
/-- **The classes of cell sections exhaust the big cell**: if `N` is a directed union of compact
open subgroups of invertible pro-order, then the class of every vector `f` with `f 1 = 0` and with
compact support modulo `P` is the class of a cell section `f_{U,x}`, for each fixed `U`. Conversely,
`f_{U,x}` is such a vector (`cellSection_apply_one`, `isCompact_coindSupport_cellSection`). -/
theorem exists_coinvariantsMk_cellSection_eq (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    {f : ((indFunctor.{u, v, w'} A P).obj X).obj} (hfc : IsCompact (coindSupport f.val))
    (hf : f.val.val 1 = 0) : ∃ x : X.obj,
      Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
        (cellSection h hUN ho hc x) =
      Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) f := by
  have (i : κ) : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hKc i)
  -- Some `K l` contains `U` and the support of `n ↦ f (w * n)`.
  obtain ⟨l, hl⟩ := Subgroup.exists_subset_of_isCompact hK hN hKo
    (hc.union ((isCompact_setOf_apply_weyl_mul_ne_zero_of_hasOpenBigCell h hfc hf).image
      continuous_subtypeVal))
    (Set.union_subset hUN (Subtype.coe_image_subset _ _))
  have hUl : U ≤ K l := Set.subset_union_left.trans hl
  have hlN : K l ≤ N := hN ▸ le_iSup K l
  have hav := smoothAverage_eq_cellSection h hlN (hKo l) (hKc l) (hKA l) hf fun n hn hnl ↦
    of_not_not fun hne ↦ hnl (hl (.inr ⟨⟨n, hn⟩, hne, rfl⟩))
  refine ⟨(U.relIndex (K l) : A) • ((smoothAverage (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp
    (K l).subtype) (hKA l) f).val.val w), ?_⟩
  rw [map_smul, map_smul, ← coinvariantsMk_cellSection_eq_relIndex_smul h hUl hlN ho hc (hKo l)
    (hKc l), ← hav, coinvariantsMk_smoothAverage _ (hKA l) hlN]

include h hK hN hKo hKc hKA in
/-- Suppose that `P` has the open big cell `P w N`, that `G ⧸ P` is compact, and that `N` is a
directed union of compact open subgroups of pro-order invertible in the coefficient ring. If `N`
acts trivially on `X`, then the coinvariants of `N` in `Ind_P^G X` are, as a module, the sum of two
copies of `X`. -/
theorem nonempty_coinvariants_indFunctor_linearEquiv_prod_of_hasOpenBigCell [CompactSpace (G ⧸ P)]
    (hX : ∀ p : P, (p : G) ∈ N → X.obj.ρ p = 1) :
    Nonempty (Coinvariants (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) ≃ₗ[A]
      X.obj × X.obj) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hUN : K i ≤ N := hN ▸ le_iSup K i
  set ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ
  -- Evaluation at `1` maps the coinvariants onto `X`. The classes of the cell sections `f_{U,x}`
  -- for `U = K i` are the kernel, and the classes of their translates by `w` give a linear section.
  let f := Coinvariants.mk (ρ.comp N.subtype) ∘ₗ cellSection h hUN (hKo i) (hKc i)
  -- Evaluation at `1` is invariant under `N`, so it descends to the coinvariants.
  have hinv (n : N) : indEval P X 1 ∘ₗ (ρ.comp N.subtype) n = indEval P X 1 := by
    ext k
    have hk := indFunctor_obj_apply_mul X k ⟨n, h.le n.property⟩ 1
    rw [mul_one, hX _ n.property, one_apply_eq_self] at hk
    rw [LinearMap.comp_apply, indEval_apply, indEval_apply, MonoidHom.comp_apply,
      indFunctor_obj_ρ_apply_val_val, one_mul]
    exact hk
  let g := Coinvariants.lift (ρ.comp N.subtype) (indEval P X 1) hinv
  have hf : Injective f := (injective_iff_map_eq_zero f).2 fun x ↦
    (coinvariantsMk_cellSection_eq_zero_iff h hK hN hKo hKc hKA hUN (hKo i) (hKc i)).1
  have hex : Exact f g := fun y ↦ by
    obtain ⟨k, rfl⟩ := Coinvariants.mk_surjective _ y
    rw [Coinvariants.lift_mk, indEval_apply]
    refine ⟨fun hk ↦ exists_coinvariantsMk_cellSection_eq h hK hN hKo hKc hKA hUN (hKo i) (hKc i)
      (isClosed_coindSupport_of_mem_smoothVectors k.property).isCompact hk, fun ⟨x, hx⟩ ↦ ?_⟩
    rw [← indEval_apply, ← Coinvariants.lift_mk (ρ.comp N.subtype) (indEval P X 1) hinv, ← hx,
      LinearMap.comp_apply, Coinvariants.lift_mk, indEval_apply, cellSection_apply_one]
  refine ⟨(hex.splitSurjectiveEquiv hf ⟨Coinvariants.mk (ρ.comp N.subtype) ∘ₗ ρ w ∘ₗ
    cellSection h hUN (hKo i) (hKc i), LinearMap.ext fun x ↦ ?_⟩).val⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, Coinvariants.lift_mk,
    indEval_apply, ρ_weyl_cellSection_apply_one, LinearMap.id_apply]

end Exhaustion

end Coinvariants

end TauCeti.SmoothRep
