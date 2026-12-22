/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.MulAction
public import TauCeti.Topology.FiberBundle.Core
public import TauCeti.Topology.FiberBundle.Principal.Basic
import TauCeti.Topology.FiberBundle.Trivialization

/-!
# Fiber bundles from group-valued transition functions

A continuous action of a left-cancellative monoid (in particular, a group) on an arbitrary
topological fiber turns a continuous cocycle on an open cover into native `FiberBundleCore` data.
The composition convention is `c j k b * c i j b = c i k b`: the transition from chart `i` to chart
`j` acts on the left. Normalization (`c i i b = 1`) and, in a division monoid or group, the inverse
identity (`c j i b = (c i j b)⁻¹`) follow from this cocycle equation.

`TauCeti.fiberBundleCoreOfGroupCocycle` delegates the bundle topology, local trivializations,
and joint coordinate changes to Mathlib's `FiberBundleCore` construction. Its transition
functions and inverses act jointly continuously on the base and fiber; no topology on the
homeomorphism group of the fiber, and no point in the fiber, is needed. The resulting core's
native `localTriv` and `fiberBundle` provide the actual bundle and its charts.

For a group `G` with continuous inversion, if two cocycles `c` and `c'`, both continuous on
overlaps, are cohomologous via a continuous `0`-cochain `h`
(`c' i j b = (h j b)⁻¹ * c i j b * h i b` on `U i ∩ U j`), then they glue to homeomorphic bundles:
`TauCeti.homeomorphOfCohomologous` is a homeomorphism between the two glued total spaces which
covers the identity of the base and acts by `(h i b)⁻¹` on the fibre coordinates of chart `i`.

The glued fibres inherit any scalar action of a type `M` on `F` commuting with the action of `G`
(`[SMulCommClass G M F]`). In this case the action agrees in every chart
(`TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_smul`), and
`TauCeti.homeomorphOfCohomologous` is `M`-equivariant
(`TauCeti.homeomorphOfCohomologous_smul`). In particular, when the fibre is a group `H` whose left
`G`-action commutes with right multiplication on `H` (for instance `H = G` acted on by left
multiplication), right multiplication by `H` on each fibre makes the glued bundle a principal
`H`-bundle (`TauCeti.principalBundle_fiberBundleCoreOfGroupCocycle`). For `H = G`, the local
section `s j` of chart `j`, the point with fibre coordinate `1` there, has fibre coordinate
`c j i b` in chart `i` (`TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_symm_apply`); by
equivariance of the charts, the local sections of the charts thus satisfy `s j = s i • c j i`. In
terms of the cocycle `g i j = c j i`, they satisfy `s j = s i • g i j`, the cocycle condition reads
`g i j * g j k = g i k`, and the cohomologous cocycle is `h i⁻¹ * g i j * h j`, the cocycle of the
sections `s i • h i`.

## Main definitions

* `TauCeti.fiberBundleCoreOfGroupCocycle`: the bundle glued from a cocycle.
* `TauCeti.homeomorphOfCohomologous`: the bundles glued from cohomologous cocycles are
  homeomorphic over the base.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  §10.2 and Corollary 10.8 (principal bundles from cocycles, and the change of cocycle under a
  change of local sections).
* N. Steenrod, *The Topology of Fibre Bundles*, Princeton University Press, 1951, §2–§3
  (construction of a bundle from coordinate transformations, and equivalent coordinate bundles).
-/

public section

universe u v w t

open Bundle MulOpposite Set Topology

namespace TauCeti

/-! ### Algebraic cocycle identities -/

/-- Transitions that are identity on overlaps satisfy the cocycle identity. -/
lemma cocycle_comp_of_eqOn_one {ι B M : Type*} [MulOneClass M]
    {U : ι → Set B} {c : ι → ι → B → M}
    (hOne : ∀ i j, EqOn (c i j) (fun _ ↦ 1) (U i ∩ U j))
    (i j k : ι) (b : B) (hb : b ∈ U i ∩ U j ∩ U k) :
    c j k b * c i j b = c i k b := by
  rw [hOne j k ⟨hb.1.2, hb.2⟩, hOne i j hb.1, hOne i k ⟨hb.1.1, hb.2⟩, mul_one]

/-- A transition cocycle in a left-cancellative unital magma is the identity on each diagonal
chart. -/
lemma groupCocycle_self {ι : Type u} {B : Type v} {G : Type w} [MulOneClass G] [IsLeftCancelMul G]
    (U : ι → Set B) (c : ι → ι → B → G)
    (hc : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b)
    (i : ι) {b : B} (hb : b ∈ U i) : c i i b = 1 :=
  mul_left_cancel ((hc i i i b ⟨⟨hb, hb⟩, hb⟩).trans (mul_one _).symm)

/-- Reversing an overlap transition inverts the cocycle value. -/
lemma groupCocycle_symm {ι : Type u} {B : Type v} {G : Type w} [DivisionMonoid G]
    [IsLeftCancelMul G] (U : ι → Set B) (c : ι → ι → B → G)
    (hc : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b)
    (i j : ι) {b : B} (hb : b ∈ U i ∩ U j) :
    c j i b = (c i j b)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| (hc i j i b ⟨hb, hb.1⟩).trans (groupCocycle_self U c hc i hb.1)

/-! ### Gluing a fibre bundle core from a cocycle -/

section Core

variable {ι : Type u} {B : Type v} {G : Type w} [Monoid G] [IsLeftCancelMul G]
    (U : ι → Set B) (c : ι → ι → B → G)
    (hc : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b)
    [TopologicalSpace B] [TopologicalSpace G]
    (F : Type t) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (hcontinuous : ∀ i j, ContinuousOn (c i j) (U i ∩ U j))

/-- The native fiber bundle core whose transition from chart `i` to chart `j` acts by `c i j`.
The supplied index chooses a cover member at every base point. Only continuity of the action
is required; the fiber may be empty or have no separation properties. -/
def fiberBundleCoreOfGroupCocycle : FiberBundleCore ι B F where
  baseSet := U
  isOpen_baseSet := hU
  indexAt := indexAt
  mem_baseSet_at := hindex
  coordChange i j b v := c i j b • v
  coordChange_self i b hb v := by rw [groupCocycle_self U c hc i hb, one_smul]
  continuousOn_coordChange i j :=
    continuous_smul.comp_continuousOn ((hcontinuous i j).prodMap continuousOn_id)
  coordChange_comp i j k b hb v := by rw [← mul_smul, hc i j k b hb]

/-- The base sets of the bundle core are the supplied cover members. Not a simp lemma: Mathlib's
`FiberBundleCore.baseSet_at` rewrites the left side to the base set of the local trivialization,
which `TauCeti.fiberBundleCoreOfGroupCocycle_localTriv_baseSet` simplifies. -/
lemma fiberBundleCoreOfGroupCocycle_baseSet (i : ι) :
    (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).baseSet i = U i :=
  (rfl)

/-- Each native local trivialization has the supplied cover member as its base. -/
@[simp]
lemma fiberBundleCoreOfGroupCocycle_localTriv_baseSet (i : ι) :
    ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i).baseSet =
      U i := (rfl)

/-- The bundle core retains the supplied choice of chart. -/
@[simp]
lemma fiberBundleCoreOfGroupCocycle_indexAt :
    (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).indexAt =
      indexAt := (rfl)

/-- The trivialization of the glued bundle at a base point is the chart chosen there. -/
@[simp]
lemma trivializationAt_fiberBundleCoreOfGroupCocycle (b : B) :
    trivializationAt F (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber
        b =
      (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv
        (indexAt b) := (rfl)

/-- The core's coordinate change is the given action. -/
@[simp]
lemma fiberBundleCoreOfGroupCocycle_coordChange (i j : ι) (b : B) (v : F) :
    (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).coordChange i j b v =
      c i j b • v := (rfl)

/-- A chart reads the stored fibre coordinate after applying the overlap cocycle. -/
lemma fiberBundleCoreOfGroupCocycle_localTriv_apply (i : ι) (b : B) (v : F) :
    (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i
      ⟨b, v⟩ = (b, c (indexAt b) i b • v) := (rfl)

/-- The joint forward coordinate change fixes the base and acts by the overlap cocycle. -/
@[simp]
lemma fiberBundleCoreOfGroupCocycle_trivChange_apply (i j : ι) (p : B × F) :
    (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).trivChange i j p =
      (p.1, c i j p.1 • p.2) := (rfl)

/-- The inverse joint coordinate change fixes the base and acts by the reversed transition. -/
@[simp]
lemma fiberBundleCoreOfGroupCocycle_trivChange_symm_apply (i j : ι) (p : B × F) :
    ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).trivChange i j).symm
        p = (p.1, c j i p.1 • p.2) := (rfl)

/-- The actual native bundle charts have the prescribed transition function. -/
lemma fiberBundleCoreOfGroupCocycle_localTriv_coordChange (i j : ι) {b : B}
    (hb : b ∈ U i ∩ U j) (v : F) :
    ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i).coordChange
      ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv j) b v =
        c i j b • v := by
  rw [FiberBundleCore.localTriv_coordChange _ hb, fiberBundleCoreOfGroupCocycle_coordChange]

/-- The point with fibre coordinate `v` in chart `j` has fibre coordinate `c j i b • v` in chart
`i`. -/
lemma fiberBundleCoreOfGroupCocycle_localTriv_symm_apply (i j : ι) {b : B} (hb : b ∈ U i ∩ U j)
    (v : F) :
    ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv
        j).toOpenPartialHomeomorph.symm (b, v) =
      ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv
        i).toOpenPartialHomeomorph.symm (b, c j i b • v) := by
  simp only [FiberBundleCore.localTriv_symm_apply, fiberBundleCoreOfGroupCocycle_coordChange,
    fiberBundleCoreOfGroupCocycle_indexAt, smul_smul, hc j i (indexAt b) b ⟨⟨hb.2, hb.1⟩, hindex b⟩]

-- In both instances `_comm` restricts inference to actions independent of the chosen chart.
-- Acting on the stored coordinate alone never needs this proof.
/-- A scalar action commuting with the transition group acts on the glued fibres. -/
instance instSMulFiberBundleCoreOfGroupCocycleFiber {M : Type*} [SMul M F]
    [_comm : SMulCommClass G M F] (b : B) :
    SMul M ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber b) :=
  (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).smulFiber M b

/-- A monoid action commuting with the transition group acts on the glued fibres. -/
instance instMulActionFiberBundleCoreOfGroupCocycleFiber {M : Type*} [Monoid M] [MulAction M F]
    [_comm : SMulCommClass G M F] (b : B) :
    MulAction M ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber b) :=
  (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).mulActionFiber M b

/-- Each chart of the glued bundle intertwines any scalar action commuting with `G`.
This holds even outside the chart domain, since the formula for the chart is global. -/
-- Rewrite before `FiberBundleCore.localTriv_apply` expands the chart in coordinates.
@[simp↓]
lemma fiberBundleCoreOfGroupCocycle_localTriv_smul {M : Type*} [SMul M F] [SMulCommClass G M F]
    (i : ι) (m : M) (p : TotalSpace F
      (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber) :
    (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i (m • p) =
      Prod.map id (m • ·)
        ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i p) := by
  obtain ⟨b, v⟩ := p
  simp only [TotalSpace.smul_mk, FiberBundleCore.fiber_smul,
    fiberBundleCoreOfGroupCocycle_localTriv_apply]
  exact congrArg (Prod.mk b) (smul_comm (α := F) (c (indexAt b) i b) m v)

/-- In a chart the fibre coordinate of `m • v` is `m` acting on the coordinate of `v`.
This form applies after `TotalSpace.smul_mk` has pushed the action into the constructor. -/
@[simp↓]
lemma fiberBundleCoreOfGroupCocycle_localTriv_mk_smul {M : Type*} [SMul M F] [SMulCommClass G M F]
    (i : ι) (b : B) (m : M)
    (v : (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber b) :
    ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i
      ⟨b, m • v⟩).2 =
      m • ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i
        ⟨b, v⟩).2 := by
  rw [← TotalSpace.smul_mk, fiberBundleCoreOfGroupCocycle_localTriv_smul]
  rfl

end Core

/-- On an overlap, the inverse joint coordinate change acts by the inverse cocycle value. -/
lemma fiberBundleCoreOfGroupCocycle_trivChange_symm_apply_of_mem {ι : Type u} {B : Type v}
    {G : Type w} [DivisionMonoid G] [IsLeftCancelMul G] (U : ι → Set B) (c : ι → ι → B → G)
    (hc : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b)
    [TopologicalSpace B] [TopologicalSpace G]
    (F : Type t) [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (hcontinuous : ∀ i j, ContinuousOn (c i j) (U i ∩ U j))
    (i j : ι) (p : B × F) (hp : p.1 ∈ U i ∩ U j) :
    ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).trivChange i j).symm
        p = (p.1, (c i j p.1)⁻¹ • p.2) := by
  rw [fiberBundleCoreOfGroupCocycle_trivChange_symm_apply, groupCocycle_symm U c hc i j hp]

/-! ### Cohomologous cocycles -/

section Cohomologous

/-- A fibrewise map between bundles glued from `c` and `c'`, which acts by `k i b` on the fibre
coordinates of chart `i`, is continuous when the `k i` are continuous on the charts. -/
private lemma continuous_of_localTriv_snd {ι : Type u} {B : Type v} {G : Type w} [Monoid G]
    [IsLeftCancelMul G] (U : ι → Set B) (c : ι → ι → B → G)
    (hc : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b)
    [TopologicalSpace B] [TopologicalSpace G]
    {F : Type t} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (hcontinuous : ∀ i j, ContinuousOn (c i j) (U i ∩ U j))
    (c' : ι → ι → B → G)
    (hc' : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c' j k b * c' i j b = c' i k b)
    (hcontinuous' : ∀ i j, ContinuousOn (c' i j) (U i ∩ U j))
    (f : TotalSpace F (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber →
      TotalSpace F (fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').Fiber)
    (k : ι → B → G) (hk : ∀ i, ContinuousOn (k i) (U i)) (hproj : ∀ p, (f p).proj = p.proj)
    (hf : ∀ i b (v : F), b ∈ U i →
      ((fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').localTriv i
          (f ⟨b, v⟩)).2 =
        k i b •
          ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i
            ⟨b, v⟩).2) :
    Continuous f :=
  FiberBundle.continuous_of_forall_trivialization f hproj fun p₀ ↦
    -- Both local trivializations have base set `U i` by definition, so `hindex` works for both.
    let i := indexAt p₀.proj
    ⟨(fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i,
      (fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').localTriv i,
      fun b v ↦ k i b • v, hindex p₀.proj, hindex p₀.proj,
      (((hk i).continuousAt ((hU i).mem_nhds (hindex _))).comp
        (FiberBundle.continuous_proj F _).continuousAt).smul
        (continuous_snd.continuousAt.comp
          (((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv
            i).continuousAt ((Trivialization.mem_source _).2 (hindex _)))),
      fun q hq _ ↦ hf i q.proj q.snd hq⟩

variable {ι : Type u} {B : Type v} {G : Type w} [Group G]
    (U : ι → Set B) (c : ι → ι → B → G)
    (hc : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b)
    [TopologicalSpace B] [TopologicalSpace G]
    {F : Type t} [TopologicalSpace F] [MulAction G F] [ContinuousSMul G F]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (hcontinuous : ∀ i j, ContinuousOn (c i j) (U i ∩ U j))
    (c' : ι → ι → B → G)
    (hc' : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c' j k b * c' i j b = c' i k b)
    (hcontinuous' : ∀ i j, ContinuousOn (c' i j) (U i ∩ U j))
    [ContinuousInv G] (h : ι → B → G) (hh : ∀ i, ContinuousOn (h i) (U i))
    (hcc' : ∀ i j b, b ∈ U i ∩ U j → c' i j b = (h j b)⁻¹ * c i j b * h i b)

/-- **Cohomologous cocycles glue to homeomorphic bundles.** If `c' i j = (h j)⁻¹ * c i j * h i` on
the overlaps for a continuous `0`-cochain `h`, then the bundles glued from `c` and `c'` are
homeomorphic over the base, by the map acting by `(h i b)⁻¹` on the fibre coordinates of chart
`i`. -/
def homeomorphOfCohomologous :
    TotalSpace F (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber ≃ₜ
      TotalSpace F (fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').Fiber
    where
  -- The fibres are type synonyms of `F`, so the action of `G` on `F` is supplied explicitly.
  toFun p := ⟨p.proj, @HSMul.hSMul G F F _ (h (indexAt p.proj) p.proj)⁻¹ p.snd⟩
  invFun p := ⟨p.proj, @HSMul.hSMul G F F _ (h (indexAt p.proj) p.proj) p.snd⟩
  left_inv := fun ⟨b, v⟩ ↦ congrArg (TotalSpace.mk b) (smul_inv_smul (α := F) _ v)
  right_inv := fun ⟨b, v⟩ ↦ congrArg (TotalSpace.mk b) (inv_smul_smul (α := F) _ v)
  continuous_toFun := by
    refine continuous_of_localTriv_snd U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' _
      (fun i b ↦ (h i b)⁻¹) (fun i ↦ (hh i).inv) (fun _ ↦ rfl) fun i b v hb ↦ ?_
    simp only [fiberBundleCoreOfGroupCocycle_localTriv_apply, smul_smul,
      hcc' _ i b ⟨hindex b, hb⟩, mul_inv_cancel_right]
  continuous_invFun := by
    refine continuous_of_localTriv_snd U c' hc' hU indexAt hindex hcontinuous' c hc hcontinuous _
      h hh (fun _ ↦ rfl) fun i b v hb ↦ ?_
    simp only [fiberBundleCoreOfGroupCocycle_localTriv_apply, smul_smul,
      hcc' _ i b ⟨hindex b, hb⟩, mul_assoc, mul_inv_cancel_left]

@[simp]
lemma homeomorphOfCohomologous_apply (b : B) (v : F) :
    homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh hcc'
        ⟨b, v⟩ = ⟨b, (h (indexAt b) b)⁻¹ • v⟩ :=
  (rfl)

@[simp]
lemma homeomorphOfCohomologous_symm_apply (b : B) (v : F) :
    (homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh
        hcc').symm ⟨b, v⟩ = ⟨b, h (indexAt b) b • v⟩ :=
  (rfl)

/-- The homeomorphism between the bundles glued from cohomologous cocycles covers the identity of
the base. -/
@[simp]
lemma proj_homeomorphOfCohomologous (p : TotalSpace F
      (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber) :
    (homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh hcc'
      p).proj = p.proj :=
  (rfl)

/-- The inverse of the homeomorphism between the bundles glued from cohomologous cocycles covers
the identity of the base. -/
@[simp]
lemma proj_homeomorphOfCohomologous_symm (p : TotalSpace F
      (fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').Fiber) :
    ((homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh
      hcc').symm p).proj = p.proj :=
  (rfl)

/-- Over the chart `i`, the homeomorphism between the bundles glued from cohomologous cocycles acts
by `(h i b)⁻¹` on the fibre coordinates of chart `i`. -/
lemma localTriv_homeomorphOfCohomologous (i : ι) {b : B} (hb : b ∈ U i) (v : F) :
    (fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').localTriv i
        (homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh
          hcc' ⟨b, v⟩) =
      (b, (h i b)⁻¹ •
        ((fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i
          ⟨b, v⟩).2) := by
  simp only [homeomorphOfCohomologous_apply, fiberBundleCoreOfGroupCocycle_localTriv_apply,
    smul_smul, hcc' _ i b ⟨hindex b, hb⟩, mul_inv_cancel_right]

/-- Over the chart `i`, the inverse homeomorphism acts by `h i b` on the fibre coordinates of chart
`i`. -/
lemma localTriv_homeomorphOfCohomologous_symm (i : ι) {b : B} (hb : b ∈ U i) (v : F) :
    (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).localTriv i
        ((homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh
          hcc').symm ⟨b, v⟩) =
      (b, h i b •
        ((fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').localTriv i
          ⟨b, v⟩).2) := by
  simp only [homeomorphOfCohomologous_symm_apply, fiberBundleCoreOfGroupCocycle_localTriv_apply,
    smul_smul, hcc' _ i b ⟨hindex b, hb⟩, mul_assoc, mul_inv_cancel_left]

/-- The homeomorphism between the bundles glued from cohomologous cocycles is equivariant for any
scalar action on `F` that commutes with the action of `G`. -/
@[simp]
lemma homeomorphOfCohomologous_smul {M : Type*} [SMul M F] [SMulCommClass G M F]
    (p : TotalSpace F (fiberBundleCoreOfGroupCocycle U c hc F hU indexAt hindex hcontinuous).Fiber)
    (m : M) :
    homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh hcc'
        (m • p) =
      m • homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh
        hcc' p := by
  obtain ⟨b, v⟩ := p
  let e := (fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').localTriv
    (indexAt b)
  -- The chart has base set `U (indexAt b)` by definition. Both the cochain map and the
  -- scalar action preserve the projection definitionally, so both points lie over `b`.
  have he : b ∈ e.baseSet := hindex b
  refine e.toOpenPartialHomeomorph.injOn (e.mem_source.2 he) (e.mem_source.2 he) ?_
  rw [Trivialization.coe_coe]
  dsimp only [e]
  have hchart := localTriv_homeomorphOfCohomologous (F := F) U c hc hU indexAt hindex hcontinuous
    c' hc' hcontinuous' h hh hcc' (indexAt b) (hindex b)
  rw [fiberBundleCoreOfGroupCocycle_localTriv_smul, TotalSpace.smul_mk, hchart (m • v), hchart v,
    fiberBundleCoreOfGroupCocycle_localTriv_mk_smul]
  exact congrArg (Prod.mk b) (smul_comm _ m _)

/-- The inverse homeomorphism between the bundles glued from cohomologous cocycles is equivariant
for any scalar action on `F` that commutes with the action of `G`. -/
@[simp]
lemma homeomorphOfCohomologous_symm_smul {M : Type*} [SMul M F] [SMulCommClass G M F]
    (p : TotalSpace F
      (fiberBundleCoreOfGroupCocycle U c' hc' F hU indexAt hindex hcontinuous').Fiber)
    (m : M) :
    (homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh
        hcc').symm (m • p) =
      m • (homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous' h hh
        hcc').symm p := by
  apply (homeomorphOfCohomologous U c hc hU indexAt hindex hcontinuous c' hc' hcontinuous'
    h hh hcc').injective
  rw [Homeomorph.apply_symm_apply, homeomorphOfCohomologous_smul, Homeomorph.apply_symm_apply]

end Cohomologous

/-! ### Principal bundles from cocycles -/

section Principal

variable {ι : Type u} {B : Type v} {G : Type w} [Monoid G] [IsLeftCancelMul G]
    (U : ι → Set B) (c : ι → ι → B → G)
    (hc : ∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b)
    [TopologicalSpace B] [TopologicalSpace G]
    (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι) (hindex : ∀ b, b ∈ U (indexAt b))
    (hcontinuous : ∀ i j, ContinuousOn (c i j) (U i ∩ U j))

/-- The bundle glued from a cocycle, with a group `H` as fibre whose left `G`-action commutes with
right multiplication on `H` (in particular `H = G` acted on by left multiplication), is a principal
`H`-bundle for right multiplication on its fibres. -/
instance principalBundle_fiberBundleCoreOfGroupCocycle {H : Type t} [Group H] [TopologicalSpace H]
    [MulAction G H] [ContinuousSMul G H] [SMulCommClass G Hᵐᵒᵖ H] :
    PrincipalBundle H (fiberBundleCoreOfGroupCocycle U c hc H hU indexAt hindex hcontinuous).Fiber
    where
  isEquivariant_trivialization' e he := by
    obtain ⟨i, rfl⟩ := he.out
    refine ⟨fun b _ v g ↦ ?_⟩
    rw [fiberBundleCoreOfGroupCocycle_localTriv_mk_smul, op_smul_eq_mul]

end Principal

end TauCeti
