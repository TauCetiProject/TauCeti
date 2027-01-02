/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Coinvariants.Whittaker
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
The same holds in the Whittaker coinvariants `(Ind_P^G X)_{N,ψ}` of a smooth character `ψ` of `N`
that is trivial on `U`. If `ψ` is nontrivial and `N` acts trivially on `X`, then every class has a
representative with `f 1 = 0`, because `n f - f` has this property and the class `(ψ n - 1) [f]`.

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
* `TauCeti.SmoothRep.whittakerCoinvariantsMk_cellSection_eq_zero_iff`,
  `TauCeti.SmoothRep.exists_whittakerCoinvariantsMk_cellSection_eq`: the same two statements for the
  Whittaker coinvariants of a smooth character of `N`.
* `TauCeti.SmoothRep.nonempty_whittakerCoinvariants_indFunctor_linearEquiv_of_hasOpenBigCell`: if
  `N` acts trivially on `X`, `G ⧸ P` is compact and `ψ` is a nontrivial smooth character of `N`, in
  the sense that `ψ n - 1` is a unit for some `n`, then `(Ind_P^G X)_{N,ψ}` is a copy of `X`.
* `TauCeti.SmoothRep.nonempty_coinvariants_indFunctor_linearEquiv_prod_of_hasOpenBigCell`: if `N`
  acts trivially on `X` and `G ⧸ P` is compact, then `(Ind_P^G X)_N` is, as a module, the sum of two
  copies of `X`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.3.
* W. Casselman and J. Shalika, *The unramified principal series of `p`-adic groups II. The Whittaker
  function*, Compositio Math. 41 (1980), 207–231, §1.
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

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hK hN in
/-- As subgroups of `N`, the subgroups `K i` form a directed family with union `N`. -/
private theorem directed_subgroupOf_and_iSup_eq_top :
    Directed (· ≤ ·) (fun i ↦ (K i).subgroupOf N) ∧ ⨆ i, (K i).subgroupOf N = ⊤ := by
  have hd : Directed (· ≤ ·) fun i ↦ (K i).subgroupOf N :=
    hK.mono_comp _ fun _ _ hij ↦ Subgroup.comap_mono hij
  refine ⟨hd, eq_top_iff.2 fun n _ ↦ (Subgroup.mem_iSup_of_directed hd).2 ?_⟩
  exact (Subgroup.mem_iSup_of_directed hK).1 (hN ▸ n.property)

include h in
/-- The vectors `f` of `Ind_P^G X` with `f 1 = 0` form a subrepresentation for `N`. -/
private noncomputable def bigCellSubrepresentation (X : SmoothRep.{max v w'} A P) :
    Subrepresentation (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) where
  toSubmodule := LinearMap.ker (indEval P X 1)
  apply_mem_toSubmodule n f hf := by
    rw [LinearMap.mem_ker, indEval_apply] at hf ⊢
    rw [MonoidHom.comp_apply, indFunctor_obj_ρ_apply_val_val, one_mul]
    exact indFunctor_obj_apply_eq_zero_of_mem hf (h.le n.property)

private theorem mem_bigCellSubrepresentation {f : ((indFunctor.{u, v, w'} A P).obj X).obj} :
    f ∈ bigCellSubrepresentation h X ↔ f.val.val 1 = 0 :=
  LinearMap.mem_ker.trans (by rw [indEval_apply])

variable {ψ : N →* Aˣ} (hψ : IsSmoothCharacter ψ)

include hK hN hKc hKA hψ in
/-- **The Whittaker class of a cell section determines the vector**: if `N` is a directed union of
compact open subgroups of invertible pro-order, and the smooth character `ψ` of `N` is trivial on
`U`, then `f_{U,x}` has class `0` in the Whittaker coinvariants `(Ind_P^G X)_{N,ψ}` only for
`x = 0`. -/
theorem whittakerCoinvariantsMk_cellSection_eq_zero_iff (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hUψ : U.subgroupOf N ≤ ψ.ker) {x : X.obj} :
    WhittakerCoinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) ψ
      (cellSection h hUN ho hc x) = 0 ↔ x = 0 := by
  have hKN (i : κ) : K i ≤ N := hN ▸ le_iSup K i
  have (i : κ) : CompactSpace ((K i).subgroupOf N) := isCompact_iff_compactSpace.1 <|
    IsInducing.subtypeVal.isCompact_preimage' (hKc i) (by simpa using hKN i)
  have := ((indFunctor.{u, v, w'} A P).obj X).property
  have hev (f : ((indFunctor.{u, v, w'} A P).obj X).obj) (n : N) : indEval P X w
      ((((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) n f) = f.val.val (w * n) := by
    rw [indEval_apply, MonoidHom.comp_apply, indFunctor_obj_ρ_apply_val_val, Subgroup.subtype_apply]
  obtain ⟨hd, htop⟩ := directed_subgroupOf_and_iSup_eq_top hK hN
  refine WhittakerCoinvariants.mk_section_eq_zero_iff hψ ho hUψ (e := indEval P X w)
    (fun x n hn ↦ ?_) (fun x ↦ ?_) (fun x n hn ↦ ?_) hd htop
    fun i ↦ (Subgroup.hasUnitProOrder_subgroupOf_iff (hKN i)).2 (hKA i)
  · exact mem_stabilizer.2 (mem_stabilizer.1 (le_stabilizer_cellSection h hUN ho hc x hn))
  · rw [indEval_apply, cellSection_apply_weyl]
  · rw [hev, cellSection_apply_weyl_mul_of_notMem h hUN ho hc x n.property hn]

include hK hN hKo hKc hKA hψ in
/-- **The Whittaker classes of cell sections exhaust the big cell**: if `N` is a directed union of
compact open subgroups of invertible pro-order, and the smooth character `ψ` of `N` is trivial on
`U`, then every vector `f` with `f 1 = 0` and with compact support modulo `P` has the class of some
`f_{U,x}` in the Whittaker coinvariants `(Ind_P^G X)_{N,ψ}`. -/
theorem exists_whittakerCoinvariantsMk_cellSection_eq (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hUψ : U.subgroupOf N ≤ ψ.ker) {f : ((indFunctor.{u, v, w'} A P).obj X).obj}
    (hfc : IsCompact (coindSupport f.val)) (hf : f.val.val 1 = 0) : ∃ x : X.obj,
      WhittakerCoinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) ψ
        (cellSection h hUN ho hc x) =
      WhittakerCoinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) ψ f := by
  have hKN (i : κ) : K i ≤ N := hN ▸ le_iSup K i
  have (i : κ) : CompactSpace ((K i).subgroupOf N) := isCompact_iff_compactSpace.1 <|
    IsInducing.subtypeVal.isCompact_preimage' (hKc i) (by simpa using hKN i)
  have := ((indFunctor.{u, v, w'} A P).obj X).property
  have hev (f : ((indFunctor.{u, v, w'} A P).obj X).obj) (n : N) : indEval P X w
      ((((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) n f) = f.val.val (w * n) := by
    rw [indEval_apply, MonoidHom.comp_apply, indFunctor_obj_ρ_apply_val_val, Subgroup.subtype_apply]
  obtain ⟨hd, htop⟩ := directed_subgroupOf_and_iSup_eq_top hK hN
  obtain ⟨i, hi⟩ := Subgroup.exists_subset_of_isCompact hK hN hKo hc hUN
  obtain ⟨j, hj⟩ := Subgroup.exists_subset_of_isCompact hK hN hKo
    ((isCompact_setOf_apply_weyl_mul_ne_zero_of_hasOpenBigCell h hfc hf).image
      continuous_subtypeVal) (Subtype.coe_image_subset _ _)
  refine WhittakerCoinvariants.exists_mk_section_eq
    (ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) hψ ho hUψ
    (e := indEval P X w) (s := cellSection h hUN ho hc)
    (fun x n hn ↦ ?_) (fun x ↦ ?_) (fun x n hn ↦ ?_) hd htop
    (fun i ↦ (Subgroup.hasUnitProOrder_subgroupOf_iff (hKN i)).2 (hKA i))
    (bigCellSubrepresentation h X) (fun x ↦ ?_) (fun f hf hfw ↦ ?_)
    ⟨i, Subgroup.comap_mono hi⟩ ((mem_bigCellSubrepresentation h).2 hf)
    ⟨j, fun n hn ↦ (hev f n).trans (of_not_not fun hne ↦ hn (hj ⟨n, hne, rfl⟩))⟩
  · exact mem_stabilizer.2 (mem_stabilizer.1 (le_stabilizer_cellSection h hUN ho hc x hn))
  · rw [indEval_apply, cellSection_apply_weyl]
  · rw [hev, cellSection_apply_weyl_mul_of_notMem h hUN ho hc x n.property hn]
  · exact (mem_bigCellSubrepresentation h).2 (cellSection_apply_one h hUN ho hc x)
  · exact indFunctor_obj_ext_of_hasOpenBigCell h ((mem_bigCellSubrepresentation h).1 hf)
      fun n hn ↦ (hev f ⟨n, hn⟩).symm.trans (hfw ⟨n, hn⟩)

include hK hN hKc hKA in
/-- **The class of a cell section determines the vector**: if `N` is a directed union of compact
open subgroups of invertible pro-order, then `[f_{U,x}] = 0` only for `x = 0`. -/
theorem coinvariantsMk_cellSection_eq_zero_iff (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N))
    (hc : IsCompact (U : Set G)) {x : X.obj} :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
      (cellSection h hUN ho hc x) = 0 ↔ x = 0 := by
  rw [← whittakerCoinvariantsMk_cellSection_eq_zero_iff h hK hN hKc hKA (ψ := 1)
      isSmoothCharacter_one hUN ho hc (by simp), ← map_zero (WhittakerCoinvariants.mk _ _),
    WhittakerCoinvariants.mk_one_eq_mk_one_iff, map_zero]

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
  obtain ⟨x, hx⟩ := exists_whittakerCoinvariantsMk_cellSection_eq h hK hN hKo hKc hKA (ψ := 1)
    isSmoothCharacter_one hUN ho hc (by simp) hfc hf
  exact ⟨x, WhittakerCoinvariants.mk_one_eq_mk_one_iff.1 hx⟩

include hK hN hKo hKc hKA hψ in
/-- **The Whittaker coinvariants of an induced representation.** Suppose that `P` has the open big
cell `P w N`, that `G ⧸ P` is compact, and that `N` is a directed union of compact open subgroups of
pro-order invertible in the coefficient ring. Let `ψ` be a smooth character of `N` such that
`ψ n - 1` is a unit for some `n`. If `N` acts trivially on `X`, then `x ↦ [f_{U,x}]` is a bijection
of `X` with the Whittaker coinvariants `(Ind_P^G X)_{N,ψ}`, for every compact open subgroup `U` of
`N` contained in the kernel of `ψ`. -/
theorem bijective_whittakerCoinvariantsMk_cellSection [CompactSpace (G ⧸ P)]
    (hX : ∀ p : P, (p : G) ∈ N → X.obj.ρ p = 1) {n : N} (hn : IsUnit ((ψ n : A) - 1))
    (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hUψ : U.subgroupOf N ≤ ψ.ker) :
    Bijective fun x : X.obj ↦
      WhittakerCoinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) ψ
        (cellSection h hUN ho hc x) := by
  set ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype
  constructor
  · exact (injective_iff_map_eq_zero (WhittakerCoinvariants.mk ρ ψ ∘ₗ cellSection h hUN ho hc)).2
      fun x ↦ (whittakerCoinvariantsMk_cellSection_eq_zero_iff h hK hN hKc hKA hψ hUN ho hc
        hUψ).1
  -- The class of `f` is a multiple of the one of `n f - f`, and this function vanishes at `1`.
  refine fun y ↦ ?_
  obtain ⟨f, rfl⟩ := Coinvariants.mk_surjective _ y
  have hf : (ρ n f - f).val.val 1 = 0 := by
    have h1 := indFunctor_obj_apply_mul X f ⟨n, h.le n.property⟩ 1
    rw [mul_one, hX _ n.property, one_apply_eq_self] at h1
    refine sub_eq_zero.2 (Eq.trans ?_ h1)
    rw [MonoidHom.comp_apply, indFunctor_obj_ρ_apply_val_val, one_mul, Subgroup.subtype_apply]
  obtain ⟨x, hx⟩ := exists_whittakerCoinvariantsMk_cellSection_eq h hK hN hKo hKc hKA hψ hUN ho hc
    hUψ (isClosed_coindSupport_of_mem_smoothVectors (ρ n f - f).property).isCompact hf
  refine ⟨Ring.inverse ((ψ n : A) - 1) • x, ?_⟩
  calc WhittakerCoinvariants.mk ρ ψ (cellSection h hUN ho hc (Ring.inverse ((ψ n : A) - 1) • x))
    _ = Ring.inverse ((ψ n : A) - 1) • WhittakerCoinvariants.mk ρ ψ (ρ n f - f) := by
      rw [map_smul, map_smul, hx]
    _ = WhittakerCoinvariants.mk ρ ψ f := by
      rw [WhittakerCoinvariants.mk_self_apply_sub, smul_smul, Ring.inverse_mul_cancel _ hn,
        one_smul]

include h hK hN hKo hKc hKA hψ in
/-- Suppose that `P` has the open big cell `P w N`, that `G ⧸ P` is compact, and that `N` is a
directed union of compact open subgroups of pro-order invertible in the coefficient ring. Let `ψ` be
a smooth character of `N` such that `ψ n - 1` is a unit for some `n`. If `N` acts trivially on `X`,
then the Whittaker coinvariants `(Ind_P^G X)_{N,ψ}` are, as a module, a copy of `X`. -/
theorem nonempty_whittakerCoinvariants_indFunctor_linearEquiv_of_hasOpenBigCell
    [CompactSpace (G ⧸ P)] (hX : ∀ p : P, (p : G) ∈ N → X.obj.ρ p = 1) {n : N}
    (hn : IsUnit ((ψ n : A) - 1)) :
    Nonempty (WhittakerCoinvariants (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) ψ
      ≃ₗ[A] X.obj) := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hKN : K i ≤ N := hN ▸ le_iSup K i
  have : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hKc i)
  -- Shrink `K i` to a subgroup of the kernel of `ψ`.
  let U : Subgroup G := K i ⊓ ψ.ker.map N.subtype
  have hU : U.subgroupOf N = (K i).subgroupOf N ⊓ ψ.ker := by
    rw [Subgroup.subgroupOf, Subgroup.comap_inf, Subgroup.comap_map_eq_self_of_injective
      N.subtype_injective, Subgroup.subgroupOf]
  have ho : IsOpen (U.subgroupOf N : Set N) := hU ▸ (hKo i).inter (isSmoothCharacter_iff.1 hψ)
  have hc : IsCompact (U : Set G) := isCompact_iff_compactSpace.2 <|
    Subgroup.compactSpace_of_le_of_isOpen_subgroupOf inf_le_left
      (ho.preimage (Subgroup.continuous_inclusion hKN))
  exact ⟨(LinearEquiv.ofBijective (WhittakerCoinvariants.mk _ ψ ∘ₗ
    cellSection h (inf_le_left.trans hKN) ho hc) <|
      bijective_whittakerCoinvariantsMk_cellSection h hK hN hKo hKc hKA hψ hX hn _ ho hc
        (hU ▸ inf_le_right)).symm⟩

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
    (coinvariantsMk_cellSection_eq_zero_iff h hK hN hKc hKA hUN (hKo i) (hKc i)).1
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
