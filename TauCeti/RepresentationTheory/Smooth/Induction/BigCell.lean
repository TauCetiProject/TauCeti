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
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Modulus.Character
import TauCeti.Topology.Algebra.Group.ClosedSubgroup

/-!
# Smooth induction and the open big cell

Let `P` be a subgroup of a topological group `G` with an open big cell `P w N = G \ P`
(`Subgroup.IsBigCell`), such that `G ⧸ P` is compact, and let `X` be a smooth representation of `P`.
The vectors `f` of `Ind_P^G X` with `f 1 = 0` are the ones supported on the big cell. They are
determined by the function `n ↦ f (w * n)` on `N`, which is locally constant with compact support.
This file computes the image of these vectors in the coinvariants `(Ind_P^G X)_N`.

For a compact open subgroup `U` of `N` and a vector `x` of `X`, the *cell section* `f_{U,x}` is the
vector of `Ind_P^G X` supported on `P w U` with `f_{U,x} (w * u) = x` for `u ∈ U`. If `N` is a
directed union of compact open subgroups whose pro-orders are invertible in the coefficient ring
`A`, then for fixed `U` the map `x ↦ [f_{U,x}]` is an isomorphism of `X` with the space of classes
of vectors `f` with `f 1 = 0`. An element `m` of `P` that normalizes `N`, and with
`m' = w m w⁻¹ ∈ P`, acts by `m [f_{U,x}] = δ(m) [f_{U, m' x}]`, where `δ(m)` is the modulus of
conjugation by `m` on `N`. The proofs use averages over compact subgroups and no Haar measure, so
that the coefficients can be any commutative ring.

## Main definitions

* `TauCeti.SmoothRep.cellSection`: the linear map `x ↦ f_{U,x}`.

## Main results

* `TauCeti.SmoothRep.ρ_cellSection`: the translate of a cell section by an element of `P`.
* `TauCeti.SmoothRep.relIndex_smul_mk_cellSection`: the dependence of the class on `U`.
* `TauCeti.SmoothRep.mk_ρ_cellSection`: the action of `P` on the classes.
* `TauCeti.SmoothRep.mk_cellSection_eq_zero_iff`: the map `x ↦ [f_{U,x}]` is injective.
* `TauCeti.SmoothRep.exists_mk_cellSection_eq`: its image contains the class of every `f` with
  `f 1 = 0`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.3.
-/

public section

open CategoryTheory Function Representation Topology
open scoped Pointwise

namespace TauCeti.SmoothRep

universe u v w'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N U V : Subgroup G} {w : G} {X : SmoothRep.{max v w'} A P}

/-! ### Cell functions -/

section CellFun

/-- The function on `G` with value `ρ p x` at `p * w * u`, for `p ∈ P` and `u ∈ U`, and with value
`0` outside `P w U`. -/
private noncomputable def cellFun (X : SmoothRep.{max v w'} A P) (w : G) (U : Subgroup G)
    (x : X.obj) : G → X.obj :=
  extend (fun y : P × U ↦ (y.1 : G) * w * y.2) (fun y ↦ X.obj.ρ y.1 x) 0

variable (h : P.IsBigCell N w) (hUN : U ≤ N) (x : X.obj)

include h hUN

omit [IsTopologicalGroup G] in
private theorem cellFun_apply_of_mem (p : P) {n : G} (hn : n ∈ U) :
    cellFun X w U x (p * w * n) = X.obj.ρ p x := by
  have hinj : Injective fun y : P × U ↦ (y.1 : G) * w * y.2 :=
    h.isOpenEmbedding.injective.comp (injective_id.prodMap (Subgroup.inclusion_injective hUN))
  exact hinj.extend_apply _ _ (p, ⟨n, hn⟩)

omit [IsTopologicalGroup G] in
private theorem cellFun_apply_of_notMem (p : P) {n : G} (hn : n ∈ N) (hnU : n ∉ U) :
    cellFun X w U x (p * w * n) = 0 := by
  refine extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hnU ?_
  have hyn := h.isOpenEmbedding.injective (a₁ := (y.1, ⟨y.2, hUN y.2.property⟩))
    (a₂ := (p, ⟨n, hn⟩)) hy
  have hyn' : (y.2 : G) = n := congrArg (fun z ↦ (z.2 : G)) hyn
  exact hyn' ▸ y.2.property

omit [IsTopologicalGroup G] in
private theorem cellFun_apply_eq_zero {g : G} (hg : g ∈ P) : cellFun X w U x g = 0 :=
  extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ h.mul_mul_notMem y.1 ⟨y.2, hUN y.2.property⟩ (hy ▸ hg)

omit [IsTopologicalGroup G] in
private theorem cellFun_weyl_mul_of_mem {n : G} (hn : n ∈ U) : cellFun X w U x (w * n) = x := by
  simpa using cellFun_apply_of_mem.{u, v, w'} h hUN x 1 hn

omit [IsTopologicalGroup G] in
private theorem cellFun_weyl_mul_of_notMem {n : G} (hn : n ∈ N) (hnU : n ∉ U) :
    cellFun X w U x (w * n) = 0 := by
  simpa using cellFun_apply_of_notMem.{u, v, w'} h hUN x 1 hn hnU

omit [IsTopologicalGroup G] in
private theorem cellFun_apply_mul (p : P) (g : G) :
    cellFun X w U x (p * g) = X.obj.ρ p (cellFun X w U x g) := by
  by_cases hg : g ∈ P
  · rw [cellFun_apply_eq_zero h hUN x hg, map_zero,
      cellFun_apply_eq_zero h hUN x (P.mul_mem p.property hg)]
  · obtain ⟨p', n, rfl⟩ := h.exists_eq_of_notMem hg
    have hp : (p : G) * (p' * w * n) = (p * p' : P) * w * n := by simp [mul_assoc]
    rw [hp]
    by_cases hn : (n : G) ∈ U
    · rw [cellFun_apply_of_mem h hUN x _ hn, cellFun_apply_of_mem h hUN x _ hn, map_mul,
        mul_apply_eq_comp]
    · rw [cellFun_apply_of_notMem h hUN x _ n.property hn,
        cellFun_apply_of_notMem h hUN x _ n.property hn, map_zero]

private theorem isLocallyConstant_cellFun (ho : IsOpen (U.subgroupOf N : Set N))
    (hc : IsCompact (U : Set G)) : IsLocallyConstant (cellFun X w U x) := by
  have := X.property
  refine IsLocallyConstant.extend_zero
    ((isLocallyConstant_orbit X.obj.ρ x).comp_continuous continuous_fst)
    (h.isOpenEmbedding_of_isOpen hUN ho) ?_
  -- The range is `P w U`, the product of a closed and of a compact set.
  convert h.isClosed.mul_right_of_isCompact (hc.image (continuous_const_mul w)) using 1
  ext g
  simp only [Set.mem_range, Prod.exists, Subtype.exists, Set.mem_mul, SetLike.mem_coe,
    Set.exists_mem_image, exists_prop, mul_assoc]

private theorem cellFun_mem_smoothVectors [CompactSpace (G ⧸ P)]
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) :
    (⟨cellFun X w U x, mem_coindV.2 (cellFun_apply_mul h hUN x)⟩ : X.obj.ρ.coindV P.subtype) ∈
      (X.obj.ρ.coind P.subtype).smoothVectors := by
  have hl := isLocallyConstant_cellFun h hUN x ho hc
  refine (mem_compactInduction_iff.1 <| mem_compactInduction_iff_isLocallyConstant.2 ⟨hl, ?_⟩).1
  -- The support modulo `P` is closed in the compact space `G ⧸ P`.
  refine IsClosed.isCompact ?_
  refine (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).isQuotientMap.isClosed_preimage.1 ?_
  convert (LocallyConstant.isClopen_support ⟨_, hl⟩).isClosed using 1
  ext g
  exact coindSupport_mk_inv_mem_iff

end CellFun

/-! ### Cell sections -/

section CellSection

variable (h : P.IsBigCell N w)
include h

omit [IsTopologicalGroup G] in
/-- A vector `f` of `Ind_P^G X` is determined by `f 1` and by the values `f (w * n)`. -/
theorem indFunctor_obj_ext_of_isBigCell [SeparatelyContinuousMul G]
    {f f' : ((indFunctor.{u, v, w'} A P).obj X).obj}
    (h₁ : f.val.val 1 = f'.val.val 1) (hw : ∀ n ∈ N, f.val.val (w * n) = f'.val.val (w * n)) :
    f = f' := by
  have hcov (f : ((indFunctor.{u, v, w'} A P).obj X).obj) (p : P) (g : G) :
      f.val.val (p * g) = X.obj.ρ p (f.val.val g) := f.val.property p g
  refine indFunctor_obj_ext fun g ↦ ?_
  by_cases hg : g ∈ P
  · rw [← mul_one g, hcov f ⟨g, hg⟩, hcov f' ⟨g, hg⟩, h₁]
  · obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hg
    rw [mul_assoc, hcov, hcov, hw n n.property]

variable [CompactSpace (G ⧸ P)] (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N))
  (hc : IsCompact (U : Set G))

/-- **The cell section** `f_{U,x}`, linear in `x`: the vector of `Ind_P^G X` supported on `P w U`
with `f_{U,x} (w * u) = x` for `u` in the compact open subgroup `U` of `N`. -/
noncomputable def cellSection : X.obj →ₗ[A] ((indFunctor.{u, v, w'} A P).obj X).obj where
  toFun x := ⟨⟨cellFun X w U x, _⟩, cellFun_mem_smoothVectors h hUN x ho hc⟩
  map_add' x y := by
    refine indFunctor_obj_ext_of_isBigCell h ?_ fun n hn ↦ ?_
    · simp [cellFun_apply_eq_zero h hUN _ P.one_mem]
    · by_cases hnU : n ∈ U
      · simp [cellFun_weyl_mul_of_mem h hUN _ hnU]
      · simp [cellFun_weyl_mul_of_notMem h hUN _ hn hnU]
  map_smul' a x := by
    refine indFunctor_obj_ext_of_isBigCell h ?_ fun n hn ↦ ?_
    · simp [cellFun_apply_eq_zero h hUN _ P.one_mem]
    · by_cases hnU : n ∈ U
      · simp [cellFun_weyl_mul_of_mem h hUN _ hnU]
      · simp [cellFun_weyl_mul_of_notMem h hUN _ hn hnU]

variable (x : X.obj)

/-- A cell section vanishes at `1`. -/
@[simp]
theorem cellSection_apply_one : (cellSection h hUN ho hc x).val.val 1 = 0 :=
  cellFun_apply_eq_zero h hUN x P.one_mem

/-- The cell section `f_{U,x}` has the value `x` on `w U`. -/
theorem cellSection_apply_of_mem {n : G} (hn : n ∈ U) :
    (cellSection h hUN ho hc x).val.val (w * n) = x :=
  cellFun_weyl_mul_of_mem h hUN x hn

/-- The cell section `f_{U,x}` vanishes at `w * n` for `n ∈ N` outside `U`. -/
theorem cellSection_apply_of_notMem {n : G} (hn : n ∈ N) (hnU : n ∉ U) :
    (cellSection h hUN ho hc x).val.val (w * n) = 0 :=
  cellFun_weyl_mul_of_notMem h hUN x hn hnU

/-- The cell section is natural in the inducing representation. -/
theorem indFunctor_map_cellSection {Y : SmoothRep.{max v w'} A P} (g : X ⟶ Y) (x : X.obj) :
    ((indFunctor.{u, v, w'} A P).map g).hom.hom (cellSection h hUN ho hc x) =
      cellSection h hUN ho hc (g.hom.hom x) := by
  refine indFunctor_obj_ext_of_isBigCell h ?_ fun n hn ↦ ?_
  · rw [indFunctor_map_hom_hom_apply_val_val, cellSection_apply_one, cellSection_apply_one,
      map_zero]
  · rw [indFunctor_map_hom_hom_apply_val_val]
    by_cases hnU : n ∈ U
    · rw [cellSection_apply_of_mem h _ _ _ _ hnU, cellSection_apply_of_mem h _ _ _ _ hnU]
    · rw [cellSection_apply_of_notMem h _ _ _ _ hn hnU,
        cellSection_apply_of_notMem h _ _ _ _ hn hnU, map_zero]

/-- **Translation of cell sections.** If `m ∈ P` normalizes `N` and `w m = m' w` with `m' ∈ P`, then
`m f_{U,x} = f_{V, m' x}` for `V = m U m⁻¹`. -/
theorem ρ_cellSection {m : G} (hm : m ∈ P) (hmN : m ∈ Subgroup.normalizer (N : Set G))
    {m' : P} (hm' : w * m = m' * w) (hV : U.map (MulAut.conj m).toMonoidHom = V) (hVN : V ≤ N)
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G)) :
    ((indFunctor.{u, v, w'} A P).obj X).obj.ρ m (cellSection h hUN ho hc x) =
      cellSection h hVN hVo hVc (X.obj.ρ m' x) := by
  refine indFunctor_obj_ext_of_isBigCell h ?_ fun n hn ↦ ?_
  · rw [indFunctor_obj_ρ_apply_val_val, cellSection_apply_one, one_mul]
    exact cellFun_apply_eq_zero h hUN x hm
  · have hn' : m⁻¹ * n * m ∈ N := by
      simpa using (Subgroup.mem_normalizer_iff''.1 hmN n).1 hn
    have hg : w * n * m = m' * (w * (m⁻¹ * n * m)) := by
      rw [← mul_assoc (m' : G), ← hm']; group
    have hcov : (cellSection h hUN ho hc x).val.val (w * n * m) =
        X.obj.ρ m' ((cellSection h hUN ho hc x).val.val (w * (m⁻¹ * n * m))) :=
      hg ▸ (cellSection h hUN ho hc x).val.property m' _
    have hmem : n ∈ V ↔ m⁻¹ * n * m ∈ U := by
      rw [← hV]
      -- The homomorphism in `hV` is the coercion of the equivalence `MulAut.conj m`.
      exact (Subgroup.mem_map_equiv (f := MulAut.conj m)).trans (by simp)
    rw [indFunctor_obj_ρ_apply_val_val, hcov]
    by_cases hnV : n ∈ V
    · rw [cellSection_apply_of_mem h _ _ _ _ hnV, cellSection_apply_of_mem h _ _ _ _ (hmem.1 hnV)]
    · rw [cellSection_apply_of_notMem h _ _ _ _ hn hnV,
        cellSection_apply_of_notMem h _ _ _ _ hn' (mt hmem.2 hnV), map_zero]

end CellSection

/-! ### Averages -/

section Average

variable (h : P.IsBigCell N w) [CompactSpace (G ⧸ P)] (hUN : U ≤ N)
  (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) [CompactSpace U]
  (hU : HasUnitProOrder A U)

/-- Evaluation at a point, as a linear map. -/
private noncomputable def evalAt (X : SmoothRep.{max v w'} A P) (g : G) :
    ((indFunctor.{u, v, w'} A P).obj X).obj →ₗ[A] X.obj where
  toFun f := f.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include h in
/-- If `f` vanishes at `1` and on `w (N \ U)`, then its average over `U` is a cell section. -/
private theorem smoothAverage_eq_cellSection
    {f : ((indFunctor.{u, v, w'} A P).obj X).obj} (hf : f.val.val 1 = 0)
    (hfU : ∀ n ∈ N, n ∉ U → f.val.val (w * n) = 0) :
    smoothAverage (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp U.subtype) hU f =
      cellSection h hUN ho hc ((smoothAverage
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp U.subtype) hU f).val.val w) := by
  set ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ
  set F := smoothAverage (ρ.comp U.subtype) hU f
  -- If evaluation at a point is constant on the orbit of `f`, it does not see the average.
  have key (g : G) (hg : ∀ u : U, f.val.val (g * u) = f.val.val g) : F.val.val g = f.val.val g :=
    map_smoothAverage_of_forall_apply_eq (ρ.comp U.subtype) hU (evalAt X g) hg
  have hfP {p : G} (hp : p ∈ P) : f.val.val p = 0 := by
    simpa [hf] using f.val.property ⟨p, hp⟩ 1
  refine indFunctor_obj_ext_of_isBigCell h ?_ fun n hn ↦ ?_
  · rw [cellSection_apply_one, key 1 fun u ↦ by rw [one_mul, hfP (h.le (hUN u.property)), hf], hf]
  · by_cases hnU : n ∈ U
    · rw [cellSection_apply_of_mem h _ _ _ _ hnU]
      exact congrArg (fun k ↦ k.val.val w)
        (apply_smoothAverage_apply (ρ.comp U.subtype) hU ⟨n, hnU⟩ f)
    · rw [cellSection_apply_of_notMem h _ _ _ _ hn hnU, key _ fun u ↦ ?_, hfU n hn hnU]
      rw [hfU n hn hnU, mul_assoc]
      exact hfU _ (N.mul_mem hn (hUN u.property))
        fun hnu ↦ hnU ((U.mul_mem_cancel_right u.property).1 hnu)

omit [CompactSpace U] in
/-- The average of `f_{U,x}` over a larger compact open subgroup `V` is `f_{V, x / [V : U]}`. -/
private theorem smoothAverage_cellSection [CompactSpace V] (hUV : U ≤ V) (hVN : V ≤ N)
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G))
    (hV : HasUnitProOrder A V) (x : X.obj) :
    smoothAverage (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp V.subtype) hV
        (cellSection h hUN ho hc x) =
      cellSection h hVN hVo hVc (Ring.inverse (U.relIndex V : A) • x) := by
  rw [smoothAverage_eq_cellSection h hVN hVo hVc hV (cellSection_apply_one h hUN ho hc x)
    fun n hn hnV ↦ cellSection_apply_of_notMem h hUN ho hc x hn (mt (@hUV n) hnV)]
  congr 1
  set f := cellSection h hUN ho hc x
  have hH : IsOpen ((U.subgroupOf V : Subgroup V) : Set V) :=
    ho.preimage (continuous_inclusion hVN)
  have := (U.subgroupOf V).quotient_finite_of_isOpen hH
  have := Fintype.ofFinite (V ⧸ U.subgroupOf V)
  set ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ
  -- The value at `w` of the translate of `f` by `v` is `x` if `v ∈ U`, and `0` otherwise.
  have hev (v : V) : evalAt X w (ρ v f) = f.val.val (w * v) := rfl
  have hstab : U.subgroupOf V ≤ stabilizer (ρ.comp V.subtype) f := fun u hu ↦
    mem_stabilizer.2 <| by
      have hu : (u : G) ∈ U := hu
      refine indFunctor_obj_ext_of_isBigCell h ?_ fun n hn ↦ ?_
      · exact (cellFun_apply_eq_zero h hUN x (P.mul_mem P.one_mem (h.le (hUN hu)))).trans
          (cellSection_apply_one h hUN ho hc x).symm
      · refine (congrArg f.val.val (mul_assoc w n u)).trans ?_
        by_cases hnU : n ∈ U
        · exact (cellSection_apply_of_mem h _ _ _ _ (U.mul_mem hnU hu)).trans
            (cellSection_apply_of_mem h _ _ _ _ hnU).symm
        · exact (cellSection_apply_of_notMem h _ _ _ _ (N.mul_mem hn (hUN hu))
            (mt (U.mul_mem_cancel_right hu).1 hnU)).trans
              (cellSection_apply_of_notMem h _ _ _ _ hn hnU).symm
  have key : evalAt X w (smoothAverage (ρ.comp V.subtype) hV f) =
      Ring.inverse (U.relIndex V : A) • x := by
    rw [smoothAverage_apply_of_le (ρ.comp V.subtype) hV hH hstab, map_smul,
      finsum_eq_sum_of_fintype, map_sum, Finset.sum_eq_single ((1 : V) : V ⧸ U.subgroupOf V)]
    · refine congrArg _ ((hev _).trans (cellSection_apply_of_mem h _ _ _ _ ?_))
      have h1 := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : V) : V ⧸ U.subgroupOf V)).symm
      rwa [inv_one, one_mul, Subgroup.mem_subgroupOf] at h1
    · intro q _ hq
      refine (hev _).trans
        (cellSection_apply_of_notMem h _ _ _ _ (hVN q.out.property) fun hqU ↦ hq ?_)
      rw [← QuotientGroup.out_eq' q, eq_comm, QuotientGroup.eq, inv_one, one_mul]
      exact hqU
    · simp
  exact key

end Average

/-! ### Classes in the coinvariants -/

section Coinvariants

variable (h : P.IsBigCell N w) [CompactSpace (G ⧸ P)]

/-- If `f 1 = 0`, then the function `n ↦ f (w * n)` on `N` has compact support. -/
private theorem isCompact_setOf_apply_ne_zero (h : P.IsBigCell N w)
    (f : ((indFunctor.{u, v, w'} A P).obj X).obj)
    (hf : f.val.val 1 = 0) : IsCompact {n : N | f.val.val (w * n) ≠ 0} := by
  have hc : IsCompact (coindSupport f.val) :=
    (isClosed_coindSupport_of_mem_smoothVectors f.property).isCompact
  convert h.isOpenEmbedding_mk.isInducing.isCompact_preimage' hc fun q hq ↦ ?_ using 1
  · ext n
    exact coindSupport_mk_inv_mem_iff.symm
  · obtain ⟨g, rfl⟩ := (QuotientGroup.isOpenQuotientMap_mk_inv (K := P)).surjective q
    have hgP : g ∉ P := fun hgP ↦ coindSupport_mk_inv_mem_iff.1 hq <| by
      simpa [hf] using f.val.property ⟨g, hgP⟩ 1
    obtain ⟨p, n, rfl⟩ := h.exists_eq_of_notMem hgP
    exact ⟨n, QuotientGroup.mk_inv_eq_mk_inv_iff.2 (by simp [mul_assoc])⟩

omit [CompactSpace (G ⧸ P)] in
/-- Averaging over a compact subgroup of `N` does not change the class in the coinvariants of
`N`. -/
private theorem mk_smoothAverage {E : Type*} [AddCommGroup E] [Module A E]
    (ρ : Representation A G E)
    [IsSmooth ρ] [CompactSpace U] (hU : HasUnitProOrder A U) (hUN : U ≤ N) (v : E) :
    Coinvariants.mk (ρ.comp N.subtype) (smoothAverage (ρ.comp U.subtype) hU v) =
      Coinvariants.mk (ρ.comp N.subtype) v :=
  (Coinvariants.mk_eq_iff _).2 <| coinvariantsKer_comp_le (ρ.comp N.subtype)
    (Subgroup.inclusion hUN) (smoothAverage_apply_sub_mem_ker (ρ.comp U.subtype) hU v)

/-- For `U ≤ V`, the class of `f_{V,x}` is `[V : U]` times the class of `f_{U,x}`. -/
theorem mk_cellSection_eq_relIndex_smul (hUV : U ≤ V) (hVN : V ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G))
    (hV : HasUnitProOrder A V) (x : X.obj) :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
        (cellSection h hVN hVo hVc x) =
      (U.relIndex V : A) • Coinvariants.mk
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
          (cellSection h (hUV.trans hVN) ho hc x) := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc
  have hu : IsUnit (U.relIndex V : A) :=
    hV.isUnit_index (H := U.subgroupOf V) (ho.preimage (continuous_inclusion hVN))
  rw [← mk_smoothAverage _ hV hVN (cellSection h (hUV.trans hVN) ho hc x),
    smoothAverage_cellSection h (hUV.trans hVN) ho hc hUV hVN hVo hVc hV x, map_smul, map_smul,
    smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]

omit [IsTopologicalGroup G] in
/-- A compact subgroup of `G` contained in `N` is compact as a subgroup of `N`. -/
private theorem isCompact_subgroupOf (hUN : U ≤ N) (hc : IsCompact (U : Set G)) :
    IsCompact (U.subgroupOf N : Set N) := by
  rw [IsInducing.subtypeVal.isCompact_iff]
  convert hc using 1
  exact congrArg SetLike.coe (Subgroup.map_subgroupOf_eq_of_le hUN)

/-- **The class of a cell section depends on `U` only through its volume**:
`[U : U ∩ V] • [f_{V,x}] = [V : U ∩ V] • [f_{U,x}]` for compact open subgroups `U` and `V` of `N` of
invertible pro-order. -/
theorem relIndex_smul_mk_cellSection (hUN : U ≤ N) (hVN : V ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G))
    (hU : HasUnitProOrder A U)
    (hVo : IsOpen (V.subgroupOf N : Set N)) (hVc : IsCompact (V : Set G))
    (hV : HasUnitProOrder A V) (x : X.obj) :
    (V.relIndex U : A) • Coinvariants.mk
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) (cellSection h hVN hVo hVc x) =
      (U.relIndex V : A) • Coinvariants.mk
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) (cellSection h hUN ho hc x) := by
  have hDo : IsOpen ((U ⊓ V).subgroupOf N : Set N) := by
    rw [Subgroup.subgroupOf, Subgroup.comap_inf]
    exact ho.inter hVo
  have hDc : IsCompact ((U ⊓ V : Subgroup G) : Set G) := by
    rw [← Subgroup.map_subgroupOf_eq_of_le (inf_le_left.trans hUN), Subgroup.coe_map]
    refine IsCompact.image ?_ continuous_subtypeVal
    exact (isCompact_subgroupOf hUN hc).inter_right ((V.subgroupOf N).isClosed_of_isOpen hVo)
  rw [mk_cellSection_eq_relIndex_smul h inf_le_right hVN hDo hDc hVo hVc hV,
    mk_cellSection_eq_relIndex_smul h inf_le_left hUN hDo hDc ho hc hU, Subgroup.inf_relIndex_left,
    Subgroup.inf_relIndex_right, smul_smul, smul_smul, mul_comm]

omit [IsTopologicalGroup G] in
/-- An index ratio that is a power `q ^ k` in `ℚ≥0` is the power `u ^ k` in a ring where `q` is the
unit `u`. -/
private theorem natCast_eq_zpow_mul {a b q : ℕ} (hb : b ≠ 0) (hq : q ≠ 0) {u : Aˣ}
    (hu : (u : A) = q) {k : ℤ} (h : (a / b : ℚ≥0) = (q : ℚ≥0) ^ k) :
    (a : A) = ((u ^ k : Aˣ) : A) * b := by
  have hb' : (b : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hq' : (q : ℚ≥0) ≠ 0 := Nat.cast_ne_zero.2 hq
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast, div_eq_iff hb'] at h
    have h' : a = q ^ n * b := by exact_mod_cast h
    simp [h', hu]
  · rw [zpow_neg, zpow_natCast, div_eq_iff hb', eq_inv_mul_iff_mul_eq₀ (pow_ne_zero n hq')] at h
    have h' : q ^ n * a = b := by exact_mod_cast h
    rw [← h', Nat.cast_mul, Nat.cast_pow, ← hu, zpow_neg, zpow_natCast, ← mul_assoc,
      ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul]

/-- **The action on the classes of cell sections.** Let `m ∈ P` normalize `N`, with `w m = m' w` for
`m' ∈ P`, and suppose that conjugation by `m` on `N` has modulus `q ^ k`. If `a` is a unit of `A`
with `a = q`, then `m [f_{U,x}] = a ^ k [f_{U, m' x}]`. -/
theorem mk_ρ_cellSection [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N] (hUN : U ≤ N)
    (ho : IsOpen (U.subgroupOf N : Set N)) (hc : IsCompact (U : Set G)) (hU : HasUnitProOrder A U)
    {m : G} (hm : m ∈ P) (hmN : m ∈ Subgroup.normalizer (N : Set G)) {m' : P}
    (hm' : w * m = m' * w) {q : ℕ} (hq : q ≠ 0) {a : Aˣ} (ha : (a : A) = q) {k : ℤ}
    (hk : N.conjModulus ⟨m, hmN⟩ = (q : ℚ≥0) ^ k) (x : X.obj) :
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
  have hV : HasUnitProOrder A V :=
    hU.of_equiv ((ContinuousAut.conj m).ofSubgroups U V (by ext; simp [V, Subgroup.mem_map]))
  have hb : IsUnit (V.relIndex U : A) := by
    have : CompactSpace U := isCompact_iff_compactSpace.1 hc
    exact hU.isUnit_index (H := V.subgroupOf U) (hVo.preimage (continuous_inclusion hUN))
  have hb' : V.relIndex U ≠ 0 := by
    have : CompactSpace U := isCompact_iff_compactSpace.1 hc
    have := (V.subgroupOf U).quotient_finite_of_isOpen (hVo.preimage (continuous_inclusion hUN))
    exact Subgroup.index_ne_zero_of_finite (H := V.subgroupOf U)
  rw [Subgroup.conjModulus_apply_eq_indexRatio _ hUN ho hc, Subgroup.indexRatio_def] at hk
  rw [ρ_cellSection h hUN ho hc x hm hmN hm' rfl hVN hVo hVc]
  refine hb.smul_left_cancel.1 ?_
  rw [relIndex_smul_mk_cellSection h hUN hVN ho hc hU hVo hVc hV, natCast_eq_zpow_mul hb' hq ha hk,
    mul_comm, mul_smul, Units.smul_def]

section Exhaustion

variable {κ : Type*} {K : κ → Subgroup G} (hK : Directed (· ≤ ·) K) (hN : N = ⨆ i, K i)
  (hKo : ∀ i, IsOpen ((K i).subgroupOf N : Set N)) (hKc : ∀ i, IsCompact (K i : Set G))
  (hKA : ∀ i, HasUnitProOrder A (K i)) [Nonempty κ]

include hK hN hKo in
omit [IsTopologicalGroup G] [CompactSpace (G ⧸ P)] in
/-- A compact subset of `N` is contained in some `K i`. -/
private theorem exists_subset_of_isCompact {S : Set N} (hS : IsCompact S) :
    ∃ i, ∀ n ∈ S, (n : G) ∈ K i := by
  refine hS.elim_directed_cover (fun i ↦ ((K i).subgroupOf N : Set N)) hKo (fun n _ ↦ ?_)
    (hK.mono_comp (· ≤ ·) (g := fun H : Subgroup G ↦ (H.subgroupOf N : Set N))
      fun _ _ hij _ hn ↦ hij hn)
  simpa [Subgroup.mem_subgroupOf] using (Subgroup.mem_iSup_of_directed hK).1 (hN ▸ n.property)

include hK hN hKo hKc hKA in
/-- **The class of a cell section determines the vector**: if `N` is a directed union of compact
open subgroups of invertible pro-order, then `[f_{U,x}] = 0` only for `x = 0`. -/
theorem mk_cellSection_eq_zero_iff (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N))
    (hc : IsCompact (U : Set G)) {x : X.obj} :
    Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
      (cellSection h hUN ho hc x) = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, map_zero, map_zero]⟩
  have (i : κ) : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hKc i)
  set ρ := ((indFunctor.{u, v, w'} A P).obj X).obj.ρ
  obtain ⟨i, hi⟩ := (ρ.mem_coinvariantsKer_comp_subtype_iff_exists_smoothAverage_eq_zero hK hN
    hKA).1 ((Coinvariants.mk_eq_zero _).1 hx)
  -- Enlarge `K i` so that it contains `U`.
  obtain ⟨j, hj⟩ := exists_subset_of_isCompact hK hN hKo
    (isCompact_subgroupOf hUN hc)
  obtain ⟨l, hil, hjl⟩ := hK i j
  have hUl : U ≤ K l := fun g hg ↦ hjl (hj ⟨g, hUN hg⟩ hg)
  have hl : smoothAverage (ρ.comp (K l).subtype) (hKA l) (cellSection h hUN ho hc x) = 0 := by
    rw [← LinearMap.mem_ker, ker_smoothAverage] at hi ⊢
    exact coinvariantsKer_comp_le (ρ.comp (K l).subtype) (Subgroup.inclusion hil) hi
  have hlN : K l ≤ N := hN ▸ le_iSup K l
  rw [smoothAverage_cellSection h hUN ho hc hUl hlN (hKo l) (hKc l) (hKA l)] at hl
  have hw := congrArg (fun f ↦ f.val.val (w * 1)) hl
  rw [cellSection_apply_of_mem h _ _ _ _ (K l).one_mem] at hw
  have hu : IsUnit (U.relIndex (K l) : A) :=
    (hKA l).isUnit_index (H := U.subgroupOf (K l)) (ho.preimage (continuous_inclusion hlN))
  exact hu.ringInverse.smul_eq_zero.1 hw

include hK hN hKo hKc hKA in
/-- **The classes of cell sections exhaust the big cell**: if `N` is a directed union of compact
open subgroups of invertible pro-order, then the class of every vector `f` with `f 1 = 0` is the
class of a cell section `f_{U,x}`, for each fixed `U`. -/
theorem exists_mk_cellSection_eq (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N))
    (hc : IsCompact (U : Set G)) {f : ((indFunctor.{u, v, w'} A P).obj X).obj}
    (hf : f.val.val 1 = 0) : ∃ x : X.obj,
      Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype)
        (cellSection h hUN ho hc x) =
      Coinvariants.mk (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp N.subtype) f := by
  have (i : κ) : CompactSpace (K i) := isCompact_iff_compactSpace.1 (hKc i)
  -- Some `K l` contains `U` and the support of `n ↦ f (w * n)`.
  obtain ⟨l, hl⟩ := exists_subset_of_isCompact hK hN hKo (S := U.subgroupOf N ∪
    {n : N | f.val.val (w * n) ≠ 0})
    ((isCompact_subgroupOf hUN hc).union (isCompact_setOf_apply_ne_zero h f hf))
  have hUl : U ≤ K l := fun g hg ↦ hl ⟨g, hUN hg⟩ (.inl hg)
  have hlN : K l ≤ N := hN ▸ le_iSup K l
  have hav := smoothAverage_eq_cellSection h hlN (hKo l) (hKc l) (hKA l) hf fun n hn hnl ↦
    of_not_not fun hne ↦ hnl (hl ⟨n, hn⟩ (.inr hne))
  refine ⟨(U.relIndex (K l) : A) • ((smoothAverage (((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp
    (K l).subtype) (hKA l) f).val.val w), ?_⟩
  rw [map_smul, map_smul, ← mk_cellSection_eq_relIndex_smul h hUl hlN ho hc (hKo l) (hKc l) (hKA l),
    ← hav, mk_smoothAverage _ (hKA l) hlN]

end Exhaustion

end Coinvariants

end TauCeti.SmoothRep
