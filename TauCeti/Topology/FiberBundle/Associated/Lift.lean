/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Associated.Basic

/-!
# Associated bundles over the quotient of a principal space

Let `P` be a principal `G`-bundle over `B`, let `G` act continuously on the left on a space `F`,
and let `q : F → B'` be a continuous map invariant under `G`. The total space of the associated
bundle `P ×_G F` then maps to `B'` by `[p, v] ↦ q v` (`TauCeti.AssociatedBundle.totalSpaceLift`).

Now let `q` be a principal `G`-bundle given by its total space: suppose that `e` is a
trivialization of `q` over an open set `U ⊆ B'` which intertwines the action on `F` with left
multiplication on `G`, `(e (g • v)).2 = g * (e v).2` over `U`. Then every `v` over `U` is the image
of the point `e⁻¹(q v, 1)` under its coordinate `(e v).2`
(`Bundle.Trivialization.snd_smul_symm_one`), and the map `[p, v] ↦ q v` is trivial over `U`
with fibre the total space of `P`: the map

`[p, v] ↦ (q v, p · (e v).2)`

is a well-defined trivialization over `U` (`TauCeti.AssociatedBundle.totalSpaceLiftTrivialization`),
with inverse `(b', p) ↦ [p, e⁻¹(b', 1)]`. It is well defined because `[p · g, v] = [p, g • v]` and
`(e (g • v)).2 = g * (e v).2`. So `P ×_G F → B'` is locally trivial with fibre `P` as soon as `B'`
is covered by the base sets of such trivializations
(`TauCeti.AssociatedBundle.exists_trivialization_totalSpaceLift`). A typical use is a Borel
construction `EG ×_G M` of a space `M` on which `G` acts freely with quotient `B'`.

## Main definitions

* `TauCeti.AssociatedBundle.totalSpaceLift G P q hq`: the map `[p, v] ↦ q v` from `P ×_G F` to
  `B'`.
* `TauCeti.AssociatedBundle.totalSpaceLiftTrivialization P hq e he`: its trivialization with fibre
  the total space of `P` over the base set of an equivariant trivialization `e` of `q`.

## Main results

* `Bundle.Trivialization.snd_smul_symm_one`: over the base set of an equivariant
  trivialization `e` of `q`, every `v` is `(e v).2 • e⁻¹(q v, 1)`.
* `TauCeti.AssociatedBundle.totalSpaceLift_mk`: the map sends `[p, v]` to `q v`.
* `TauCeti.AssociatedBundle.totalSpaceLiftTrivialization_mk`,
  `TauCeti.AssociatedBundle.totalSpaceLiftTrivialization_symm_apply`: the trivialization sends
  `[p, v]` to `(q v, p · (e v).2)`, and its inverse sends `(b', p)` to `[p, e⁻¹(b', 1)]`.
* `TauCeti.AssociatedBundle.exists_trivialization_totalSpaceLift`: if every point of `B'` lies in
  the base set of an equivariant trivialization of `q`, then so it does for `[p, v] ↦ q v`.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5 (the bundle `P ×_G F` associated with a principal bundle).
-/

public section

noncomputable section

open Bundle MulOpposite Set Topology

namespace Bundle.Trivialization

variable {G F B' : Type*} [Group G] [TopologicalSpace G] [MulAction G F] [TopologicalSpace F]
  [TopologicalSpace B'] {q : F → B'}

/-- Over the base set of a trivialization `e` of a `G`-invariant map `q` whose fibre coordinate
intertwines the action with left multiplication on `G`, every point `v` is recovered by acting on
the unit section `e⁻¹(q v, 1)` by its fibre coordinate `(e v).2`. This is the counterpart for left
actions of `Bundle.Trivialization.op_snd_smul_symm_one`. -/
theorem snd_smul_symm_one (e : Trivialization G q) (hq : ∀ (g : G) (v : F), q (g • v) = q v)
    (he : ∀ (g : G) (v : F), q v ∈ e.baseSet → (e (g • v)).2 = g * (e v).2) {v : F}
    (hv : q v ∈ e.baseSet) :
    (e v).2 • e.toOpenPartialHomeomorph.symm (q v, 1) = v := by
  have hw : q (e.toOpenPartialHomeomorph.symm (q v, 1)) = q v := e.proj_symm_apply' hv
  have hgw : q ((e v).2 • e.toOpenPartialHomeomorph.symm (q v, 1)) = q v := (hq _ _).trans hw
  have hs : (e v).2 • e.toOpenPartialHomeomorph.symm (q v, 1) ∈ e.source := by
    rw [e.mem_source, hgw]
    exact hv
  have hw' : q (e.toOpenPartialHomeomorph.symm (q v, 1)) ∈ e.baseSet := by
    rw [hw]
    exact hv
  rw [← e.symm_apply_mk_proj hs, hgw, he _ _ hw', e.apply_symm_apply' hv, mul_one,
    e.symm_apply_mk_proj (e.mem_source.2 hv)]

end Bundle.Trivialization

namespace TauCeti.AssociatedBundle

variable {G B : Type*} [TopologicalSpace B] [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {F : Type*} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
  {B' : Type*} [TopologicalSpace B'] {q : C(F, B')}

/-! ### The map induced by an invariant map -/

/-- A map `q` invariant under `G` is constant on the classes `[p, v]`. -/
private theorem factorsThrough_totalSpaceMk_mk (hq : ∀ (g : G) (v : F), q (g • v) = q v) :
    Function.FactorsThrough (q.comp ContinuousMap.snd) fun x : TotalSpace G P × F ↦
      (⟨x.1.proj, mk G x.1.snd x.2⟩ : TotalSpace F (AssociatedBundle G P F)) := fun _ _ h ↦ by
  obtain ⟨g, rfl⟩ := totalSpaceMk_mk_eq_iff.1 h
  simp [hq]

variable (G P) in
/-- The map `P ×_G F → B'`, `[p, v] ↦ q v`, induced by a continuous map `q : F → B'` invariant
under `G`. -/
def totalSpaceLift (q : C(F, B')) (hq : ∀ (g : G) (v : F), q (g • v) = q v) :
    C(TotalSpace F (AssociatedBundle G P F), B') :=
  Topology.IsQuotientMap.lift (f := ⟨_, continuous_totalSpaceMk_mk G P F⟩)
    (isOpenQuotientMap_totalSpaceMk_mk G P F).isQuotientMap (q.comp ContinuousMap.snd)
    (factorsThrough_totalSpaceMk_mk hq)

/-- The map induced by an invariant map `q` sends the class `[p, v]` to `q v`. -/
@[simp]
theorem totalSpaceLift_mk (hq : ∀ (g : G) (v : F), q (g • v) = q v) {b : B} (p : P b) (v : F) :
    totalSpaceLift G P q hq ⟨b, mk G p v⟩ = q v :=
  DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := ⟨_, continuous_totalSpaceMk_mk G P F⟩)
    (isOpenQuotientMap_totalSpaceMk_mk G P F).isQuotientMap (q.comp ContinuousMap.snd)
    (factorsThrough_totalSpaceMk_mk hq)) ((⟨b, p⟩ : TotalSpace G P), v)

/-! ### Trivializations over equivariant charts -/

section Trivialization

variable (hq : ∀ (g : G) (v : F), q (g • v) = q v) (e : Trivialization G q)
  (he : ∀ v, q v ∈ e.baseSet → ∀ g : G, (e (g • v)).2 = g * (e v).2)

/-- Every point of the total space of the associated bundle is a class `[p, v]`. -/
private theorem exists_totalSpaceMk_mk (z : TotalSpace F (AssociatedBundle G P F)) :
    ∃ x : TotalSpace G P × F, (⟨x.1.proj, mk G x.1.snd x.2⟩ : TotalSpace F _) = z :=
  (isOpenQuotientMap_totalSpaceMk_mk G P F).surjective z

/-- The fibre coordinate of `totalSpaceLiftTrivialization`: the class `[p, v]` goes to
`p · (e v).2`, computed on a chosen representative. It is independent of the representative over
the base set of `e` (`TauCeti.AssociatedBundle.liftCoord_mk`). -/
private def liftCoord (z : TotalSpace F (AssociatedBundle G P F)) : TotalSpace G P :=
  op (e (exists_totalSpaceMk_mk z).choose.2).2 • (exists_totalSpaceMk_mk z).choose.1

include he in
/-- Two representatives `x` and `y` of one class over the base set of `e` have the same fibre
coordinate `x.1 · (e x.2).2 = y.1 · (e y.2).2`. -/
private theorem op_smul_eq_of_totalSpaceMk_mk_eq {x y : TotalSpace G P × F}
    (h : (⟨x.1.proj, mk G x.1.snd x.2⟩ : TotalSpace F (AssociatedBundle G P F)) =
      ⟨y.1.proj, mk G y.1.snd y.2⟩) (hx : q x.2 ∈ e.baseSet) :
    op (e x.2).2 • x.1 = op (e y.2).2 • y.1 := by
  obtain ⟨g, rfl⟩ := totalSpaceMk_mk_eq_iff.1 h
  change _ = op (e (g⁻¹ • x.2)).2 • op g • x.1
  rw [he _ hx, smul_smul, ← op_mul, mul_inv_cancel_left]

include he in
private theorem liftCoord_mk {b : B} (p : P b) {v : F} (hv : q v ∈ e.baseSet) :
    liftCoord e (⟨b, mk G p v⟩ : TotalSpace F (AssociatedBundle G P F)) = op (e v).2 • ⟨b, p⟩ :=
  (op_smul_eq_of_totalSpaceMk_mk_eq e he (x := (⟨b, p⟩, v))
    (exists_totalSpaceMk_mk _).choose_spec.symm hv).symm

variable [ContinuousMul G]

include hq he in
/-- Over the base set of `e`, the fibre coordinate is continuous, as read on representatives. -/
private theorem continuousOn_liftCoord :
    ContinuousOn (liftCoord (P := P) e) (totalSpaceLift G P q hq ⁻¹' e.baseSet) := by
  refine continuousOn_of_forall_continuousAt fun z hz ↦ ?_
  obtain ⟨⟨⟨b, p⟩, v⟩, rfl⟩ := exists_totalSpaceMk_mk z
  replace hz : q v ∈ e.baseSet := by rwa [mem_preimage, totalSpaceLift_mk] at hz
  refine ((isOpenQuotientMap_totalSpaceMk_mk G P F).continuousAt_comp_iff
    (x := (⟨b, p⟩, v))).1 ?_
  -- Near `(p, v)`, the coordinate read on pairs is `(p', w) ↦ p' · (e w).2`.
  have he₁ : ContinuousAt (fun x : TotalSpace G P × F ↦ (e x.2).2) (⟨b, p⟩, v) :=
    ContinuousAt.comp (g := fun w : F ↦ (e w).2) (f := Prod.snd)
      (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 hz)).snd continuousAt_snd
  have he₂ : ContinuousAt (fun x : TotalSpace G P × F ↦ op (e x.2).2) (⟨b, p⟩, v) :=
    continuous_op.continuousAt.comp he₁
  have hc : ContinuousAt (fun x : TotalSpace G P × F ↦ op (e x.2).2 • x.1) (⟨b, p⟩, v) :=
    he₂.smul continuousAt_fst
  refine hc.congr (Filter.eventually_of_mem ((e.open_baseSet.preimage
    (q.continuous.comp continuous_snd)).mem_nhds hz) fun x hx ↦ ?_)
  exact (liftCoord_mk e he x.1.snd hx).symm

variable (P) in
/-- **An associated bundle is locally trivial over the quotient of a principal space.** Over the
base set of a trivialization `e` of `q` intertwining the action on `F` with left multiplication on
`G`, the map `P ×_G F → B'`, `[p, v] ↦ q v`, is trivial with fibre the total space of `P`: the
trivialization sends `[p, v]` to `(q v, p · (e v).2)`, and its inverse sends `(b', p)` to
`[p, e⁻¹(b', 1)]`. -/
def totalSpaceLiftTrivialization : Trivialization (TotalSpace G P) (totalSpaceLift G P q hq) where
  toFun z := (totalSpaceLift G P q hq z, liftCoord e z)
  invFun y := ⟨y.2.proj, mk G y.2.snd (e.toOpenPartialHomeomorph.symm (y.1, 1))⟩
  source := totalSpaceLift G P q hq ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' y hy := by
    rw [mem_preimage, totalSpaceLift_mk, e.proj_symm_apply' hy.1]
    exact hy.1
  left_inv' z hz := by
    obtain ⟨⟨⟨b, p⟩, v⟩, rfl⟩ := exists_totalSpaceMk_mk z
    replace hz : q v ∈ e.baseSet := by rwa [mem_preimage, totalSpaceLift_mk] at hz
    rw [totalSpaceLift_mk, liftCoord_mk e he p hz]
    simp only [TotalSpace.smul_mk, mk_smul, e.snd_smul_symm_one hq (fun g v hv ↦ he v hv g) hz]
  right_inv' y hy := by
    have hw : q (e.toOpenPartialHomeomorph.symm (y.1, 1)) ∈ e.baseSet := by
      rw [e.proj_symm_apply' hy.1]
      exact hy.1
    simp only [totalSpaceLift_mk, e.proj_symm_apply' hy.1, liftCoord_mk e he y.2.snd hw,
      e.apply_symm_apply' hy.1, op_one, one_smul]
  open_source := e.open_baseSet.preimage (totalSpaceLift G P q hq).continuous
  open_target := e.open_baseSet.prod isOpen_univ
  continuousOn_toFun := (totalSpaceLift G P q hq).continuous.continuousOn.prodMk
    (continuousOn_liftCoord hq e he)
  continuousOn_invFun := (continuous_totalSpaceMk_mk G P F).comp_continuousOn <|
    continuousOn_snd.prodMk <|
    e.toOpenPartialHomeomorph.continuousOn_symm.comp (continuousOn_fst.prodMk continuousOn_const)
      fun y (hy : y ∈ e.baseSet ×ˢ univ) ↦ e.mem_target.2 hy.1
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The base set of `totalSpaceLiftTrivialization` is that of `e`. -/
@[simp]
theorem totalSpaceLiftTrivialization_baseSet :
    (totalSpaceLiftTrivialization P hq e he).baseSet = e.baseSet :=
  (rfl)

/-- Over the base set of `e`, the trivialization sends `[p, v]` to `(q v, p · (e v).2)`. -/
@[simp]
theorem totalSpaceLiftTrivialization_mk {b : B} (p : P b) {v : F} (hv : q v ∈ e.baseSet) :
    totalSpaceLiftTrivialization P hq e he ⟨b, mk G p v⟩ = (q v, op (e v).2 • ⟨b, p⟩) :=
  Prod.ext (totalSpaceLift_mk hq p v) (liftCoord_mk e he p hv)

/-- The inverse of the trivialization sends `(b', p)` to `[p, e⁻¹(b', 1)]`. -/
@[simp]
theorem totalSpaceLiftTrivialization_symm_apply (y : B' × TotalSpace G P) :
    (totalSpaceLiftTrivialization P hq e he).toOpenPartialHomeomorph.symm y =
      ⟨y.2.proj, mk G y.2.snd (e.toOpenPartialHomeomorph.symm (y.1, 1))⟩ :=
  (rfl)

end Trivialization

variable (P) in
/-- **An associated bundle is locally trivial over the quotient of a principal space.** If every
point of `B'` lies in the base set of a trivialization of `q` intertwining the action on `F` with
left multiplication on `G`, then every point of `B'` lies in the base set of a trivialization of
`P ×_G F → B'`, `[p, v] ↦ q v`, with fibre the total space of `P`. -/
theorem exists_trivialization_totalSpaceLift [ContinuousMul G]
    (hq : ∀ (g : G) (v : F), q (g • v) = q v)
    (htriv : ∀ b', ∃ e : Trivialization G q, b' ∈ e.baseSet ∧
      ∀ v, q v ∈ e.baseSet → ∀ g : G, (e (g • v)).2 = g * (e v).2) (b' : B') :
    ∃ e : Trivialization (TotalSpace G P) (totalSpaceLift G P q hq), b' ∈ e.baseSet := by
  obtain ⟨e, hb, he⟩ := htriv b'
  exact ⟨totalSpaceLiftTrivialization P hq e he, hb⟩

end TauCeti.AssociatedBundle
