/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ComplexProjectiveSpace.Hopf.Borel

/-!
# The finite Borel constructions of a principal torus space

Let `T = (S¹)^ι` be the torus of a finite type `ι`, let `M` be a space with a continuous action of
`T`, and let `p : M → B` be a continuous map invariant under the torus. Every finite Borel
construction `ETₙ ×_T M` (`TauCeti.ComplexProjectiveSpace.TorusBorel`) then maps to `B` by
`[x, v] ↦ p v` (`TauCeti.ComplexProjectiveSpace.torusBorelLift`), compatibly with the stage
inclusions (`TauCeti.ComplexProjectiveSpace.torusBorelLift_torusBorelInclusion`).

Now let `p` be a principal `T`-bundle given by its total space: suppose that `e` is a
trivialization of `p` over an open set `U ⊆ B` which intertwines the action on `M` with
multiplication on the torus, `e (t • v) = (p v, (e v).2 * t)` over `U`. This is the condition on
the charts of `TauCeti.MapFiber.Atlas.principalBundle`, for the torus acting on the right through
its commutativity. Then the map `[x, v] ↦ p v` is trivial over `U` with fibre
`ETₙ = (S²ⁿ⁺¹)^ι`: the map

`[x, v] ↦ (p v, x · (e v).2)`

is a well-defined trivialization over `U`
(`TauCeti.ComplexProjectiveSpace.torusBorelTrivialization`), with inverse
`(b, y) ↦ [y, e⁻¹(b, 1)]`. It is well defined because `[x · t, v] = [x, t • v]` and
`(e (t • v)).2 = (e v).2 * t`, the torus being commutative. So `ETₙ ×_T M → B` is locally trivial
with fibre `ETₙ` as soon as `B` is covered by the base sets of such trivializations
(`TauCeti.ComplexProjectiveSpace.exists_trivialization_torusBorelLift`). Since `ETₙ` is
`2n`-connected, the stages of the Borel construction then approximate the quotient `B` in a range
of degrees growing with `n`; this comparison of the equivariant cohomology of a free torus space
with the cohomology of its quotient is drawn in
`TauCeti.AlgebraicTopology.Cohomology.TorusBorel.Free`.

## Main definitions

* `TauCeti.ComplexProjectiveSpace.torusBorelLift n p hp`: the map `[x, v] ↦ p v` from
  `ETₙ ×_T M` to `B`.
* `TauCeti.ComplexProjectiveSpace.torusBorelTrivialization n hp e he`: its trivialization with
  fibre `ETₙ` over the base set of an equivariant trivialization `e` of `p`.

## Main results

* `TauCeti.ComplexProjectiveSpace.torusBorelLift_torusBorelMk`: the map sends `[x, v]` to `p v`.
* `TauCeti.ComplexProjectiveSpace.torusBorelTrivialization_apply`,
  `TauCeti.ComplexProjectiveSpace.torusBorelTrivialization_symm_apply`: the trivialization sends
  `[x, v]` to `(p v, x · (e v).2)`, and its inverse sends `(b, y)` to `[y, e⁻¹(b, 1)]`.
* `TauCeti.ComplexProjectiveSpace.exists_trivialization_torusBorelLift`: if every point of `B` lies
  in the base set of an equivariant trivialization of `p`, then so it does for `[x, v] ↦ p v`.

## References

* A. Borel, *Seminar on Transformation Groups*, Annals of Mathematics Studies 46, Princeton
  University Press, 1960, Chapter IV.
* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4, §5 (the bundle `P ×_G F` associated with a principal bundle).
-/

public section

noncomputable section

open Bundle Metric MulOpposite Set Topology

namespace TauCeti.ComplexProjectiveSpace

/-- The total space `(S²ⁿ⁺¹)^ι` of the finite torus model. -/
local notation "ET" ι:max n:max => ι → sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

variable {ι : Type*} [Finite ι] {n : ℕ} {M : Type*} [TopologicalSpace M]
  [MulAction (ι → sphere (0 : ℂ) 1) M] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M]
  {B : Type*} [TopologicalSpace B] {p : C(M, B)}

/-! ### The map induced by an invariant map -/

/-- A map `p` invariant under the torus is constant on the classes `[x, v]`. -/
private theorem factorsThrough_torusBorelMk
    (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v) :
    Function.FactorsThrough (p.comp ContinuousMap.snd)
      (fun xv : ET ι n × M ↦ torusBorelMk xv.1 xv.2) := fun _ _ h ↦ by
  obtain ⟨t, -, hw⟩ := torusBorelMk_eq_torusBorelMk_iff.1 h
  simp [hw, hp]

variable (n) in
/-- The map `ETₙ ×_T M → B`, `[x, v] ↦ p v`, induced by a continuous map `p : M → B` invariant
under the torus. -/
def torusBorelLift (p : C(M, B)) (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v) :
    C(TotalSpace M (TorusBorel ι n M), B) :=
  Topology.IsQuotientMap.lift (f := ⟨_, continuous_torusBorelMk⟩)
    isOpenQuotientMap_torusBorelMk.isQuotientMap (p.comp ContinuousMap.snd)
    (factorsThrough_torusBorelMk hp)

/-- The map induced by an invariant map `p` sends the class `[x, v]` to `p v`. -/
@[simp]
theorem torusBorelLift_torusBorelMk (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
    (x : ET ι n) (v : M) : torusBorelLift n p hp (torusBorelMk x v) = p v :=
  DFunLike.congr_fun (Topology.IsQuotientMap.lift_comp (f := ⟨_, continuous_torusBorelMk⟩)
    isOpenQuotientMap_torusBorelMk.isQuotientMap (p.comp ContinuousMap.snd)
    (factorsThrough_torusBorelMk hp)) (x, v)

/-- The maps induced by an invariant map commute with the stage inclusions. -/
@[simp]
theorem torusBorelLift_torusBorelInclusion
    (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
    (z : TotalSpace M (TorusBorel ι n M)) :
    torusBorelLift (n + 1) p hp (torusBorelInclusion ι n M z) = torusBorelLift n p hp z := by
  obtain ⟨x, v, rfl⟩ := exists_torusBorelMk z
  simp [torusBorelInclusion_torusBorelMk]

/-! ### Trivializations over equivariant charts -/

section Trivialization

variable (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
  (e : Trivialization (ι → sphere (0 : ℂ) 1) p)
  (he : ∀ v, p v ∈ e.baseSet → ∀ t : ι → sphere (0 : ℂ) 1, (e (t • v)).2 = (e v).2 * t)

omit [Finite ι] [ContinuousSMul (ι → sphere (0 : ℂ) 1) M] in
include hp he in
/-- Over the base set of an equivariant trivialization `e` of `p`, every point `v` is the image of
the point `e⁻¹(p v, 1)` under its torus coordinate `(e v).2`. -/
private theorem smul_symm_apply_one_eq_of_trivialization {v : M} (hv : p v ∈ e.baseSet) :
    (e v).2 • e.toOpenPartialHomeomorph.symm (p v, 1) = v := by
  have hw : p (e.toOpenPartialHomeomorph.symm (p v, 1)) = p v := e.proj_symm_apply' hv
  have hgw : p ((e v).2 • e.toOpenPartialHomeomorph.symm (p v, 1)) = p v := (hp _ _).trans hw
  have hs : (e v).2 • e.toOpenPartialHomeomorph.symm (p v, 1) ∈ e.source := by
    rw [e.mem_source, hgw]
    exact hv
  have hw' : p (e.toOpenPartialHomeomorph.symm (p v, 1)) ∈ e.baseSet := by
    rw [hw]
    exact hv
  rw [← e.symm_apply_mk_proj hs, hgw, he _ hw',
    e.apply_symm_apply' hv, one_mul, e.symm_apply_mk_proj (e.mem_source.2 hv)]

/-- The fibre coordinate of `torusBorelTrivialization`: the class `[x, v]` goes to `x · (e v).2`,
computed on a chosen representative. It is independent of the representative over the base set of
`e` (`TauCeti.ComplexProjectiveSpace.torusBorelCoord_torusBorelMk`). -/
private def torusBorelCoord (z : TotalSpace M (TorusBorel ι n M)) : ET ι n :=
  op (e (exists_torusBorelMk z).choose_spec.choose).2 • (exists_torusBorelMk z).choose

include he in
/-- Two representatives `(x, v)` and `(y, w)` of one class over the base set of `e` have the same
fibre coordinate `x · (e v).2 = y · (e w).2`. -/
private theorem op_smul_eq_of_torusBorelMk_eq {x y : ET ι n} {v w : M}
    (h : torusBorelMk x v = torusBorelMk y w) (hv : p v ∈ e.baseSet) :
    op (e v).2 • x = op (e w).2 • y := by
  obtain ⟨t, rfl, rfl⟩ := torusBorelMk_eq_torusBorelMk_iff.1 h
  rw [he v hv t⁻¹, smul_smul, ← op_mul, mul_left_comm, mul_inv_cancel, mul_one]

include he in
private theorem torusBorelCoord_torusBorelMk {x : ET ι n} {v : M} (hv : p v ∈ e.baseSet) :
    torusBorelCoord e (torusBorelMk x v) = op (e v).2 • x :=
  (op_smul_eq_of_torusBorelMk_eq e he
    (exists_torusBorelMk (torusBorelMk x v)).choose_spec.choose_spec.symm hv).symm

include hp he in
/-- Over the base set of `e`, the fibre coordinate is continuous, as read on representatives. -/
private theorem continuousOn_torusBorelCoord :
    ContinuousOn (torusBorelCoord (n := n) e) (torusBorelLift n p hp ⁻¹' e.baseSet) := by
  refine continuousOn_of_forall_continuousAt fun z hz ↦ ?_
  obtain ⟨x, v, rfl⟩ := exists_torusBorelMk z
  rw [mem_preimage, torusBorelLift_torusBorelMk] at hz
  have hmk := isOpenQuotientMap_torusBorelMk (ι := ι) (n := n) (M := M)
  refine (hmk.continuousAt_comp_iff (x := (x, v))).1 ?_
  -- Near `(x, v)`, the coordinate read on pairs is `(y, w) ↦ y · (e w).2`.
  have he₁ : ContinuousAt (fun w : M ↦ (e w).2) v :=
    (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 hz)).snd
  have he₂ : ContinuousAt (fun yw : ET ι n × M ↦ (e yw.2).2) (x, v) :=
    ContinuousAt.comp (g := fun w : M ↦ (e w).2) (f := Prod.snd) he₁ continuousAt_snd
  have hev₁ : ContinuousAt (fun yw : ET ι n × M ↦ op (e yw.2).2) (x, v) :=
    continuous_op.continuousAt.comp he₂
  have hev : ContinuousAt (fun yw : ET ι n × M ↦ op (e yw.2).2 • yw.1) (x, v) :=
    hev₁.smul continuousAt_fst
  refine hev.congr (Filter.eventually_of_mem ((e.open_baseSet.preimage
    (p.continuous.comp continuous_snd)).mem_nhds hz) fun yw hyw ↦ ?_)
  exact (torusBorelCoord_torusBorelMk e he hyw).symm

variable (n) in
/-- **The Borel construction of a principal torus space is locally trivial over its quotient.**
Over the base set of a trivialization `e` of `p` intertwining the action with multiplication on the
torus, the map `ETₙ ×_T M → B`, `[x, v] ↦ p v`, is trivial with fibre `ETₙ = (S²ⁿ⁺¹)^ι`: the
trivialization sends `[x, v]` to `(p v, x · (e v).2)`, and its inverse sends `(b, y)` to
`[y, e⁻¹(b, 1)]`. -/
def torusBorelTrivialization : Trivialization (ET ι n) (torusBorelLift n p hp) where
  toFun z := (torusBorelLift n p hp z, torusBorelCoord e z)
  invFun q := torusBorelMk q.2 (e.toOpenPartialHomeomorph.symm (q.1, 1))
  source := torusBorelLift n p hp ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' q hq := by
    rw [mem_preimage, torusBorelLift_torusBorelMk, e.proj_symm_apply' hq.1]
    exact hq.1
  left_inv' z hz := by
    obtain ⟨x, v, rfl⟩ := exists_torusBorelMk z
    rw [mem_preimage, torusBorelLift_torusBorelMk] at hz
    simp only [torusBorelLift_torusBorelMk, torusBorelCoord_torusBorelMk e he hz,
      torusBorelMk_op_smul, smul_symm_apply_one_eq_of_trivialization hp e he hz]
  right_inv' q hq := by
    have hw : p (e.toOpenPartialHomeomorph.symm (q.1, 1)) ∈ e.baseSet := by
      rw [e.proj_symm_apply' hq.1]
      exact hq.1
    simp only [torusBorelLift_torusBorelMk, e.proj_symm_apply' hq.1,
      torusBorelCoord_torusBorelMk e he hw, e.apply_symm_apply' hq.1, op_one, one_smul]
  open_source := e.open_baseSet.preimage (torusBorelLift n p hp).continuous
  open_target := e.open_baseSet.prod isOpen_univ
  continuousOn_toFun := (torusBorelLift n p hp).continuous.continuousOn.prodMk
    (continuousOn_torusBorelCoord hp e he)
  continuousOn_invFun := continuous_torusBorelMk.comp_continuousOn <| continuousOn_snd.prodMk <|
    e.toOpenPartialHomeomorph.continuousOn_symm.comp (continuousOn_fst.prodMk continuousOn_const)
      fun q (hq : q ∈ e.baseSet ×ˢ univ) ↦ e.mem_target.2 hq.1
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

/-- The base set of `torusBorelTrivialization` is that of `e`. -/
@[simp]
theorem torusBorelTrivialization_baseSet :
    (torusBorelTrivialization n hp e he).baseSet = e.baseSet :=
  (rfl)

/-- Over the base set of `e`, the trivialization sends `[x, v]` to `(p v, x · (e v).2)`. -/
theorem torusBorelTrivialization_apply {x : ET ι n} {v : M} (hv : p v ∈ e.baseSet) :
    torusBorelTrivialization n hp e he (torusBorelMk x v) = (p v, op (e v).2 • x) :=
  Prod.ext (torusBorelLift_torusBorelMk hp x v) (torusBorelCoord_torusBorelMk e he hv)

/-- The inverse of the trivialization sends `(b, y)` to `[y, e⁻¹(b, 1)]`. -/
@[simp]
theorem torusBorelTrivialization_symm_apply (q : B × ET ι n) :
    (torusBorelTrivialization n hp e he).toOpenPartialHomeomorph.symm q =
      torusBorelMk q.2 (e.toOpenPartialHomeomorph.symm (q.1, 1)) :=
  (rfl)

end Trivialization

variable (n) in
/-- **The Borel construction of a principal torus space is locally trivial over its quotient.** If
every point of `B` lies in the base set of a trivialization of `p` intertwining the action with
multiplication on the torus, then every point of `B` lies in the base set of a trivialization of
`ETₙ ×_T M → B`, `[x, v] ↦ p v`, with fibre `ETₙ = (S²ⁿ⁺¹)^ι`. -/
theorem exists_trivialization_torusBorelLift
    (hp : ∀ (t : ι → sphere (0 : ℂ) 1) (v : M), p (t • v) = p v)
    (htriv : ∀ b, ∃ e : Trivialization (ι → sphere (0 : ℂ) 1) p, b ∈ e.baseSet ∧
      ∀ v, p v ∈ e.baseSet → ∀ t : ι → sphere (0 : ℂ) 1, (e (t • v)).2 = (e v).2 * t) (b : B) :
    ∃ e : Trivialization (ET ι n) (torusBorelLift n p hp), b ∈ e.baseSet := by
  obtain ⟨e, hb, he⟩ := htriv b
  exact ⟨torusBorelTrivialization n hp e he, hb⟩

end TauCeti.ComplexProjectiveSpace
