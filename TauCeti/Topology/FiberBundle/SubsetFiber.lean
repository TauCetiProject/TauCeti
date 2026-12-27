/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Algebra.Group.Action.TotalSpace
public import TauCeti.Topology.FiberBundle.Reduction

/-!
# The fibres of a subset of a total space

Let `S` be a set of points of the total space of a bundle `P` over `B`. Its points over `b` form
the subtype `TauCeti.SubsetFiber S b` of the fibre `P b`. For any model fibre `H`, the total space
`TotalSpace H (SubsetFiber S)` carries the topology induced from the total space of `P`, for which
it is homeomorphic to `S` (`TauCeti.SubsetFiber.totalSpaceHomeomorph`), and each of its fibres is
embedded in it when `P` is a fibre bundle (`TauCeti.SubsetFiber.isInducing_totalSpaceMk`).

These are the data that `TauCeti.MapFiber.Atlas.fiberBundleOfHomeomorph` needs to turn a locally
trivial reduction `S` of `P` to a subgroup `H` of `G`, for a right action of `G` on the fibres of
`P`, into a fibre bundle whose fibres are subtypes of those of `P` rather than `TauCeti.MapFiber`
fibres. A monoid `K` acts on the fibres of `S` through any homomorphism `K →* H`
(`TauCeti.SubsetFiber.mulAction`). For an isomorphism `e : K ≃ₜ* H`, the fibres of `S` form a fibre
bundle with fibre `K` (`TauCeti.IsLocallyTrivialReduction.subsetFiberBundle`), which is a principal
`K`-bundle for the action through `e` when `K` is a group
(`TauCeti.IsLocallyTrivialReduction.principalBundle_subsetFiber`).

## Main definitions

* `TauCeti.SubsetFiber S b`: the points of `S` over `b`.
* `TauCeti.SubsetFiber.totalSpaceHomeomorph`: the total space of the fibres of `S` is
  homeomorphic to `S`.
* `TauCeti.SubsetFiber.mulAction`: the right action of `K` on the fibres of `S` through a
  homomorphism `K →* H`.
* `TauCeti.IsLocallyTrivialReduction.subsetFiberBundle`: the fibres of a locally trivial reduction
  as a fibre bundle with fibre `K ≃ₜ* H`.

## Main results

* `TauCeti.SubsetFiber.isInducing_totalSpaceMk`: each fibre of `S` is embedded in the total space.
* `TauCeti.IsLocallyTrivialReduction.principalBundle_subsetFiber`: the fibres of a locally trivial
  reduction form a principal `K`-bundle.
-/

public section

open Bundle MulOpposite Set Topology

namespace TauCeti

variable {B F : Type*} {P : B → Type*} (S : Set (TotalSpace F P))

/-- The points of `S` over `b`, as a subtype of the fibre `P b`. -/
abbrev SubsetFiber (b : B) : Type _ :=
  {p : P b // (⟨b, p⟩ : TotalSpace F P) ∈ S}

namespace SubsetFiber

variable (H : Type*)

/-- The total space of the fibres of `S`, with any model fibre, is `S`. -/
@[expose] def totalSpaceEquiv : TotalSpace H (SubsetFiber S) ≃ S where
  toFun p := ⟨⟨p.proj, p.snd.val⟩, p.snd.property⟩
  invFun p := ⟨p.val.proj, ⟨p.val.snd, p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {S H}

@[simp]
theorem coe_totalSpaceEquiv_apply (p : TotalSpace H (SubsetFiber S)) :
    (totalSpaceEquiv S H p : TotalSpace F P) = ⟨p.proj, p.snd.val⟩ :=
  (rfl)

@[simp]
theorem totalSpaceEquiv_symm_apply (p : S) :
    (totalSpaceEquiv S H).symm p =
      ⟨(p : TotalSpace F P).proj, ⟨(p : TotalSpace F P).snd, p.property⟩⟩ :=
  (rfl)

variable [TopologicalSpace (TotalSpace F P)]

/-- The topology on the total space of the fibres of `S` induced from the total space of `P`. -/
instance instTopologicalSpaceTotalSpace : TopologicalSpace (TotalSpace H (SubsetFiber S)) :=
  .induced (fun p ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace F P)) inferInstance

/-- The inclusion of the total space of the fibres of `S` into the total space of `P` is
continuous. -/
theorem continuous_totalSpaceMk_val :
    Continuous fun p : TotalSpace H (SubsetFiber S) ↦ (⟨p.proj, p.snd.val⟩ : TotalSpace F P) :=
  continuous_induced_dom

variable (S H) in
/-- **The total space of the fibres of `S` is homeomorphic to `S`.** -/
@[expose] def totalSpaceHomeomorph : TotalSpace H (SubsetFiber S) ≃ₜ S :=
  (totalSpaceEquiv S H).toHomeomorphOfIsInducing
    (IsInducing.subtypeVal.of_comp_iff.1 (IsInducing.induced _))

@[simp]
theorem coe_totalSpaceHomeomorph : ⇑(totalSpaceHomeomorph S H) = totalSpaceEquiv S H :=
  (rfl)

@[simp]
theorem coe_totalSpaceHomeomorph_symm :
    ⇑(totalSpaceHomeomorph S H).symm = (totalSpaceEquiv S H).symm :=
  (rfl)

/-- **Each fibre of `S` is embedded in the total space of the fibres of `S`**, since each fibre of
`P` is embedded in its total space. -/
theorem isInducing_totalSpaceMk [TopologicalSpace B] [TopologicalSpace F]
    [∀ b, TopologicalSpace (P b)] [FiberBundle F P] (b : B) :
    IsInducing (TotalSpace.mk b : SubsetFiber S b → TotalSpace H (SubsetFiber S)) :=
  (IsInducing.induced _).of_comp_iff.1
    ((FiberBundle.totalSpaceMk_isInducing F P b).comp IsEmbedding.subtypeVal.isInducing)

end SubsetFiber

/-! ### The fibres of a locally trivial reduction as a principal bundle -/

section Principal

variable {B F G K : Type*} {P : B → Type*} {S : Set (TotalSpace F P)} [Group G]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] {H : Subgroup G}

namespace SubsetFiber

variable [Monoid K]

/-- The right action of `K` on the fibres of a set `S` that a subgroup `H` carries into itself,
through a homomorphism `φ : K →* H`: `k` acts as `φ k` does on the fibres of `P`. -/
@[instance_reducible]
def mulAction (φ : K →* H) (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) (b : B) :
    MulAction Kᵐᵒᵖ (SubsetFiber S b) where
  smul k p := ⟨op ((φ k.unop : H) : G) • p.val, hSH _ p.property _ (φ k.unop).property⟩
  one_smul p := Subtype.ext <| show op ((φ (unop 1) : H) : G) • p.val = p.val by simp
  mul_smul k k' p := Subtype.ext <| show op ((φ (unop (k * k')) : H) : G) • p.val =
      op ((φ k.unop : H) : G) • op ((φ k'.unop : H) : G) • p.val by simp [mul_smul]

/-- `k ∈ K` acts on a point of a fibre of `S` as `φ k` acts on the fibre of `P`. -/
@[simp]
theorem val_smul (φ : K →* H) (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) {b : B} (k : Kᵐᵒᵖ)
    (p : SubsetFiber S b) :
    letI := mulAction φ hSH b
    (k • p).val = op ((φ k.unop : H) : G) • p.val :=
  (rfl)

end SubsetFiber

namespace IsLocallyTrivialReduction

variable [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace (TotalSpace F P)]
  [TopologicalSpace K] (hS : IsLocallyTrivialReduction (TotalSpace.proj : TotalSpace F P → B) H S)

section FiberBundle

variable [Mul K] (e : K ≃ₜ* H)

/-- The atlas of `S` with fibre `K`: the chosen equivariant trivializations of the reduction,
followed by `e.symm`. -/
private noncomputable def subsetFiberAtlas :
    MapFiber.Atlas K (fun p : S ↦ (p : TotalSpace F P).proj) :=
  MapFiber.Atlas.ofTrivAt
    (fun b ↦ (hS.atlas.trivAt b).transFiberHomeomorph e.symm.toHomeomorph)
    hS.atlas.mem_baseSet_trivAt

private theorem subsetFiberAtlas_charts :
    (subsetFiberAtlas hS e).charts =
      range fun b ↦ (hS.atlas.trivAt b).transFiberHomeomorph e.symm.toHomeomorph :=
  MapFiber.Atlas.charts_ofTrivAt _ _

variable [TopologicalSpace F] [∀ b, TopologicalSpace (P b)] [FiberBundle F P]

/-- **The fibres of a locally trivial reduction form a fibre bundle** with fibre `K`, for an
continuous multiplicative isomorphism `e : K ≃ₜ* H`: its trivializations are the chosen equivariant
trivializations of the reduction, followed by `e.symm`. -/
@[instance_reducible]
noncomputable def subsetFiberBundle : FiberBundle K (SubsetFiber S) :=
  (subsetFiberAtlas hS e).fiberBundleOfHomeomorph (SubsetFiber.totalSpaceHomeomorph S K)
    (fun _ ↦ rfl) SubsetFiber.isInducing_totalSpaceMk

end FiberBundle

variable [TopologicalSpace F] [∀ b, TopologicalSpace (P b)] [FiberBundle F P] [Group K]
  (e : K ≃ₜ* H)

/-- **The fibres of a locally trivial reduction form a principal `K`-bundle**, for an isomorphism
`e : K ≃ₜ* H` of topological groups and the action of `K` through `e`: the trivializations of the
reduction turn the action of `H` into right multiplication, and `e` is a group isomorphism. -/
theorem principalBundle_subsetFiber (hSH : ∀ p ∈ S, ∀ g ∈ H, op g • p ∈ S) :
    letI := hS.subsetFiberBundle e
    letI := fun b ↦ SubsetFiber.mulAction (e : K →* H) hSH b
    PrincipalBundle K (SubsetFiber S) := by
  let := hS.subsetFiberBundle e
  let (b : B) : MulAction Kᵐᵒᵖ (SubsetFiber S b) := SubsetFiber.mulAction (e : K →* H) hSH b
  let : MulAction Kᵐᵒᵖ S :=
    letI := reductionMulAction hSH
    MulAction.compHom _ (MonoidHom.op (e : K →* H))
  refine (subsetFiberAtlas hS e).principalBundle_of_homeomorph _ _ _
    (fun _ q k ↦ Subtype.ext ?_) fun t ht p hp k ↦ ?_
  · let := reductionMulAction hSH
    rw [MulAction.compHom_smul_def, coe_reductionMulAction_smul]
    exact congrArg (TotalSpace.mk _) (SubsetFiber.val_smul (e : K →* H) hSH k q)
  rw [subsetFiberAtlas_charts] at ht
  obtain ⟨b, rfl⟩ := ht
  have hkp : op ((e k : H) : G) • (p : TotalSpace F P) ∈ S := hSH _ p.property _ (e k).property
  have hsmul : op k • p = ⟨_, hkp⟩ := by
    let := reductionMulAction hSH
    exact reductionMulAction_smul_eq_mk hSH (e k) p hkp
  simp only [Bundle.Trivialization.transFiberHomeomorph_apply, hsmul,
    hS.atlas_trivAt_mk_smul b (e k) p hkp hp]
  exact (map_mul e.symm _ _).trans (congrArg (_ * ·) (e.symm_apply_apply k))

end IsLocallyTrivialReduction

end Principal

end TauCeti
