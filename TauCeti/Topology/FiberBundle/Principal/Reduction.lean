/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.FiberBundle.Reduction

/-!
# Local triviality of reductions of principal bundles

Let `P → B` be a principal `G`-bundle, `H` a subgroup of `G`, and `S` a set of points of the total
space of `P` that the right action carries into itself by exactly the elements of `H`: for `p ∈ S`,
`p • g ∈ S` if and only if `g ∈ H`. Such a set is a candidate reduction of the structure group of
`P` to `H`. Over an open set `U` on which `S` has a continuous local section `τ`, it is trivial with
fibre `H`: a point `p` of `S` over `y ∈ U` goes to `(y, τ y⁻¹ p)`, where `τ y⁻¹ p` is the element of
`G` carrying `τ y` to `p` (`TauCeti.PrincipalBundle.division`), which lies in `H`. The
trivialization is equivariant for the right action of `H`
(`TauCeti.PrincipalBundle.exists_trivialization_of_continuousOn_section_mem`).

This is the local step of a reduction of structure group
(`Bundle.Trivialization.exists_trivialization_of_continuousOn_symm_mem`) applied to the
trivialization of the principal bundle given by the section `τ`
(`TauCeti.PrincipalBundle.trivializationOfSection`): for instance for the points of a `Spinᶜ`
structure whose frames are adapted to a unit section.

When `S` has a continuous local section near every point of the base, it is a locally trivial
reduction (`TauCeti.PrincipalBundle.isLocallyTrivialReduction_of_forall_exists_section`), so its
fibres form a principal `H`-bundle (`TauCeti.IsLocallyTrivialReduction.principalBundle`).

Those fibres are fibres of a map out of `S`, so they lie in the universe of the total space of `P`,
which also contains the base. The points of `S` over `b`, as points of the fibre `P b`, form the
fibres `TauCeti.PrincipalBundle.ReductionFiber S b`, which lie in the universe of `P`, as a
principal bundle with fibres in a prescribed universe (such as the principal bundle of a lift of an
orthonormal frame bundle, `TauCeti.OrthonormalFrameLift`) must. Their total space is
homeomorphic to `S` (`TauCeti.PrincipalBundle.reductionTotalSpaceHomeomorph`), and for a locally
trivial reduction they form a principal `H`-bundle (`TauCeti.PrincipalBundle.reductionFiberBundle`,
`TauCeti.PrincipalBundle.principalBundle_reductionFiber`). This parallels
`TauCeti.OrthonormalFrameBundle.ReductionFiber` for sets of orthonormal frames, whose fibres are
subtypes of `TauCeti.OrthonormalFrameBundle.Fiber` rather than of the fibres of a principal bundle,
and whose action of `H` is an instance given by precomposition of frames rather than restricted
from the action of `G`.

## Main definitions

* `TauCeti.PrincipalBundle.ReductionFiber S b`: the points of `S` over `b`, as points of `P b`.
* `TauCeti.PrincipalBundle.reductionFiberBundle`,
  `TauCeti.PrincipalBundle.principalBundle_reductionFiber`: a locally trivial reduction is a
  principal `H`-bundle with these fibres.

## Main results

* `TauCeti.PrincipalBundle.exists_trivialization_of_continuousOn_section_mem`: a set of points of
  a principal `G`-bundle stable under exactly a subgroup `H` is trivial with fibre `H`,
  equivariantly, over every open set on which it has a continuous section.
* `TauCeti.PrincipalBundle.isLocallyTrivialReduction_of_forall_exists_section`: such a set with
  continuous local sections near every point is a locally trivial reduction to `H`.
* `TauCeti.PrincipalBundle.map_division`: a map between fibres of principal bundles, equivariant
  along a map of the structure groups, carries the division map to the division map.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry I*, Interscience, 1963,
  Chapter I, §5 (reduction of the structure group).
-/

public section

open Bundle MulOpposite

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] {P : B → Type*} [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace (TotalSpace G P)]
  [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [PrincipalBundle G P] [IsTopologicalGroup G]

/-- **Local triviality of a reduction of a principal bundle.** A set `S` of points of a principal
`G`-bundle, carried into itself by exactly the elements of a subgroup `H`, is trivial with fibre `H`
over every nonempty open set `U` on which it has a continuous section `τ`, by a trivialization
equivariant for the right action of `H`. -/
theorem exists_trivialization_of_continuousOn_section_mem {H : Subgroup G}
    {S : Set (TotalSpace G P)} (hS : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H) {τ : ∀ b, P b}
    {U : Set B} (hτS : ∀ b ∈ U, (⟨b, τ b⟩ : TotalSpace G P) ∈ S) (hU : IsOpen U)
    (hτ : ContinuousOn (fun b ↦ TotalSpace.mk' G b (τ b)) U) {b : B} (hb : b ∈ U) :
    ∃ t : Trivialization H (fun p : S ↦ (p : TotalSpace G P).proj),
      t.baseSet = U ∧ ∀ (g : H) (p : S) (hgp : op (g : G) • (p : TotalSpace G P) ∈ S),
        (p : TotalSpace G P).proj ∈ U → t ⟨_, hgp⟩ = ((t p).1, (t p).2 * g) :=
  (trivializationOfSection τ hU hτ).exists_trivialization_of_continuousOn_symm_mem (c := 1)
    (fun _ _ ↦ rfl)
    (fun g p _ ↦ by
      rw [trivializationOfSection_apply, trivializationOfSection_apply]
      exact division_smul_right _ _ _)
    hS (baseSet_trivializationOfSection τ hU hτ).ge
    (fun y hy ↦ by
      rw [trivializationOfSection_symm_apply, Pi.one_apply, op_one, one_smul]
      exact hτS y hy)
    hU continuousOn_const hb

/-- **A set with continuous local sections is a locally trivial reduction.** If `S` is carried
into itself by exactly the elements of `H` and has a continuous section over an open
neighbourhood of every point of the base, it is a locally trivial reduction to `H`. -/
theorem isLocallyTrivialReduction_of_forall_exists_section {H : Subgroup G}
    {S : Set (TotalSpace G P)} (hS : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H)
    (hsec : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ τ : ∀ b, P b,
      (∀ y ∈ U, (⟨y, τ y⟩ : TotalSpace G P) ∈ S) ∧
        ContinuousOn (fun y ↦ TotalSpace.mk' G y (τ y)) U) :
    IsLocallyTrivialReduction (TotalSpace.proj : TotalSpace G P → B) H S :=
  isLocallyTrivialReduction_iff.mpr fun b ↦ by
  obtain ⟨U, hU, hbU, τ, hτS, hτ⟩ := hsec b
  obtain ⟨t, ht, hteq⟩ := exists_trivialization_of_continuousOn_section_mem hS hτS hU hτ hbU
  exact ⟨t, ht ▸ hbU, fun g p hgp hp ↦ hteq g p hgp (ht ▸ hp)⟩

/-! ### Division and equivariant maps -/

/-- **Equivariant maps preserve division.** If a map `φ` from a fibre of a principal `H`-bundle to a
fibre of a principal `G`-bundle is equivariant along `ψ : H → G`, then `ψ` sends the element of `H`
carrying `p` to `q` to the element of `G` carrying `φ p` to `φ q`. -/
theorem map_division {B B' G H : Type*} [TopologicalSpace B] [TopologicalSpace B']
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
    [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
    {Q : B' → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
    [FiberBundle H Q] [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q]
    {b : B} {b' : B'} {φ : Q b' → P b} {ψ : H → G}
    (hφ : ∀ (q : Q b') (h : H), φ (op h • q) = op (ψ h) • φ q) (p q : Q b') :
    ψ (division H p q) = division G (φ p) (φ q) :=
  (division_eq_iff.2 <| (hφ _ _).symm.trans <| congrArg φ (smul_division p q)).symm

/-! ### The fibres of a reduction -/

section ReductionFiber

variable {B G : Type*} [Group G] {P : B → Type*} {H : Subgroup G} (S : Set (TotalSpace G P))

/-- The points of `S` over `b`, as points of the fibre `P b`: the fibre over `b` of the reduction of
`P` given by `S`. Unlike the fibre `TauCeti.MapFiber` of the projection `S → B`, it lies in the
universe of `P`. -/
abbrev ReductionFiber (b : B) : Type _ :=
  {p : P b // (⟨b, p⟩ : TotalSpace G P) ∈ S}

variable {S}

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] in
/-- The right action of `H` on the points of `S` over `b`, restricted from the action of `G` on
`P b`, for a subgroup `H` carrying `S` into itself. -/
@[expose, instance_reducible]
def reductionFiberMulAction (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) (b : B) :
    MulAction Hᵐᵒᵖ (ReductionFiber S b) where
  smul g p := ⟨op (g.unop : G) • p.val, by
    simpa only [TotalSpace.smul_mk] using hSH _ p.property _ g.unop.property⟩
  one_smul p := Subtype.ext (one_smul Gᵐᵒᵖ p.val)
  mul_smul g h p := Subtype.ext (mul_smul (op (g.unop : G)) (op (h.unop : G)) p.val)

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] in
/-- The action of `g ∈ H` on a point of `S` over `b` is that of `g` on `P b`. -/
@[simp]
theorem coe_reductionFiberMulAction_smul (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) {b : B}
    (g : Hᵐᵒᵖ) (p : ReductionFiber S b) :
    letI := reductionFiberMulAction hSH b
    ((g • p : ReductionFiber S b) : P b) = op (g.unop : G) • (p : P b) :=
  (rfl)

variable (H S) in
/-- The total space of the fibres of the reduction is the set `S`. -/
def reductionTotalSpaceEquiv : TotalSpace H (ReductionFiber S) ≃ S where
  toFun p := ⟨⟨p.proj, p.snd.val⟩, p.snd.property⟩
  invFun p := ⟨(p : TotalSpace G P).proj, ⟨(p : TotalSpace G P).snd, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_reductionTotalSpaceEquiv_apply (p : TotalSpace H (ReductionFiber S)) :
    (reductionTotalSpaceEquiv H S p : TotalSpace G P) = ⟨p.proj, p.snd.val⟩ :=
  (rfl)

@[simp]
theorem reductionTotalSpaceEquiv_symm_apply (p : S) :
    (reductionTotalSpaceEquiv H S).symm p =
      ⟨(p : TotalSpace G P).proj, ⟨(p : TotalSpace G P).snd, p.property⟩⟩ :=
  (rfl)

variable [∀ b, MulAction Gᵐᵒᵖ (P b)] in
/-- The identification of the total space of the fibres of the reduction with `S` intertwines the
right actions of `H`. -/
@[simp]
theorem reductionTotalSpaceEquiv_smul (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) (g : Hᵐᵒᵖ)
    (p : TotalSpace H (ReductionFiber S)) :
    letI := reductionFiberMulAction hSH
    letI := reductionMulAction hSH
    reductionTotalSpaceEquiv H S (g • p) = g • reductionTotalSpaceEquiv H S p :=
  Subtype.ext ((coe_reductionMulAction_smul hSH g _).trans
    (TotalSpace.smul_mk (op (g.unop : G)) p.proj p.snd.val)).symm

variable [TopologicalSpace (TotalSpace G P)]

/-- The topology on the total space of the fibres of the reduction induced from the total space of
`P`. -/
instance instTopologicalSpaceReductionTotalSpace :
    TopologicalSpace (TotalSpace H (ReductionFiber S)) :=
  .induced (fun p ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace G P)) inferInstance

variable (H S) in
/-- The total space of the fibres of the reduction is homeomorphic to `S`. -/
def reductionTotalSpaceHomeomorph : TotalSpace H (ReductionFiber S) ≃ₜ S :=
  (reductionTotalSpaceEquiv H S).toHomeomorphOfIsInducing <|
    Topology.IsInducing.subtypeVal.of_comp_iff.1 (Topology.IsInducing.induced _)

@[simp]
theorem coe_reductionTotalSpaceHomeomorph :
    ⇑(reductionTotalSpaceHomeomorph H S) = reductionTotalSpaceEquiv H S :=
  (rfl)

@[simp]
theorem coe_reductionTotalSpaceHomeomorph_symm :
    ⇑(reductionTotalSpaceHomeomorph H S).symm = (reductionTotalSpaceEquiv H S).symm :=
  (rfl)

variable (H S) in
/-- **The total space of the fibres of the reduction carries the topology induced from `P`**, so
continuity of a map into it can be tested on the underlying points of `P`. -/
theorem isInducing_totalSpaceMk_reductionFiber_val :
    Topology.IsInducing
      fun p : TotalSpace H (ReductionFiber S) ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace G P) :=
  Topology.IsInducing.induced _

variable (H) in
/-- **The inclusion of the fibres of the reduction into `P` is continuous** on total spaces. -/
theorem continuous_totalSpaceMk_reductionFiber_val :
    Continuous fun p : TotalSpace H (ReductionFiber S) ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace G P) :=
  (isInducing_totalSpaceMk_reductionFiber_val H S).continuous

variable [TopologicalSpace B] [TopologicalSpace G] [∀ b, TopologicalSpace (P b)] [FiberBundle G P]

variable (H S) in
/-- Each fibre of the reduction is embedded in the total space, since each fibre of `P` is. -/
theorem ReductionFiber.isInducing_totalSpaceMk (b : B) :
    Topology.IsInducing (TotalSpace.mk b : ReductionFiber S b → TotalSpace H (ReductionFiber S)) :=
  (isInducing_totalSpaceMk_reductionFiber_val H S).of_comp_iff.1
    ((FiberBundle.totalSpaceMk_isInducing G P b).comp Topology.IsEmbedding.subtypeVal.isInducing :
      Topology.IsInducing fun p : ReductionFiber S b ↦ (⟨b, p.val⟩ : TotalSpace G P))

variable [∀ b, MulAction Gᵐᵒᵖ (P b)]

variable (hS : IsLocallyTrivialReduction (TotalSpace.proj : TotalSpace G P → B) H S)

/-- **A locally trivial reduction of a principal bundle is a fibre bundle** with fibre `H`, with
the chosen trivializations as its atlas. -/
@[instance_reducible]
noncomputable def reductionFiberBundle : FiberBundle H (ReductionFiber S) :=
  hS.atlas.fiberBundleOfHomeomorph (reductionTotalSpaceHomeomorph H S) (fun _ ↦ rfl)
    (ReductionFiber.isInducing_totalSpaceMk H S)

/-- The trivialization at `b` of the fibres of the reduction is the chosen equivariant
trivialization of `S` at `b`, transported along `reductionTotalSpaceHomeomorph`. -/
theorem trivializationAt_reductionFiberBundle (b : B) :
    letI := reductionFiberBundle hS
    trivializationAt H (ReductionFiber S) b =
      (hS.atlas.trivAt b).compHomeomorphOfEq (reductionTotalSpaceHomeomorph H S)
        (fun _ ↦ by simp) :=
  hS.atlas.trivializationAt_fiberBundleOfHomeomorph _ _ _ b

/-- **A locally trivial reduction of a principal bundle is a principal `H`-bundle** with fibres
`ReductionFiber S`. -/
theorem principalBundle_reductionFiber (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) :
    letI := reductionFiberBundle hS
    letI := reductionFiberMulAction hSH
    PrincipalBundle H (ReductionFiber S) :=
  letI := reductionMulAction hSH
  letI := reductionFiberMulAction hSH
  hS.atlas.principalBundle_of_homeomorph _ _ _
    (fun b q g ↦ reductionTotalSpaceEquiv_smul hSH g ⟨b, q⟩)
    fun t ht p hp g ↦ by
    rw [hS.atlas_charts] at ht
    obtain ⟨b, rfl⟩ := ht
    rw [reductionMulAction_smul_eq_mk hSH g p (hSH p p.property g g.property),
      hS.atlas_trivAt_mk_smul b g p _ hp]

/-- The division map of a principal `H`-bundle with fibres `ReductionFiber S`, whatever its atlas,
is that of `P`. -/
@[simp]
theorem coe_division_reductionFiber [PrincipalBundle G P]
    (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) [FiberBundle H (ReductionFiber S)] :
    letI := reductionFiberMulAction hSH
    ∀ [PrincipalBundle H (ReductionFiber S)] {b : B} (p q : ReductionFiber S b),
      (division H p q : G) = division G p.val q.val := by
  intro _ b p q
  let _ := reductionFiberMulAction hSH
  exact map_division (Q := ReductionFiber S) (φ := Subtype.val) (ψ := Subtype.val)
    (fun p h ↦ coe_reductionFiberMulAction_smul hSH (op h) p) p q

end ReductionFiber

end TauCeti.PrincipalBundle
