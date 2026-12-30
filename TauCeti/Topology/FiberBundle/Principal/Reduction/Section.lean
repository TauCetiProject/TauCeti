/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Topology.FiberBundle.Associated.Section

/-!
# Reductions of a principal bundle and sections of its homogeneous-space bundle

Let `P → B` be a principal `G`-bundle and `H` a subgroup of `G`. A section `s` of the associated
bundle `P ×_G (G ⧸ H)` singles out the points `p` of `P` with `s(b) = [p, H]`, for `b` the base
point of `p` (`TauCeti.PrincipalBundle.reductionOfSection`). In each fibre of `P` they form one
orbit of `H`. This gives a bijection between the sections of `P ×_G (G ⧸ H)` and the sets of points
of `P` meeting every fibre in one orbit of `H`
(`TauCeti.PrincipalBundle.reductionEquivSection`). The section of such a set `S` is
`b ↦ [p, H]`, for any point `p` of `S` over `b`.

When `H` is closed, the set of a continuous section is closed in the total space of `P`
(`TauCeti.PrincipalBundle.isClosed_reductionOfSection`). A set with continuous local sections has a
continuous section, so it is closed
(`TauCeti.PrincipalBundle.isClosed_of_forall_exists_section`). The sets with `C^n` local sections,
which are the `C^n` reductions of the structure group of `P` to `H`, correspond to the `C^n`
sections; see `TauCeti.Geometry.Manifold.FiberBundle.Principal.Reduction.Section`.

## Main definitions

* `TauCeti.PrincipalBundle.reductionOfSection s`: the points `p` of `P` with `s(b) = [p, H]`.
* `TauCeti.PrincipalBundle.sectionOfReduction`: the section `b ↦ [p, H]` of a set `S`, for `p` a
  point of `S` over `b`.
* `TauCeti.PrincipalBundle.reductionEquivSection`: the bijection between sets meeting every fibre in
  one `H`-orbit and sections of `P ×_G (G ⧸ H)`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer, 1993,
  Theorem 10.13 (reductions of the structure group and sections of the associated bundle).
-/

public section

open Bundle MulOpposite TauCeti.AssociatedBundle

namespace TauCeti


variable {B G : Type*} [Group G] [TopologicalSpace B] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {H : Subgroup G}

/-! ### Classes of the coset `H` -/

namespace AssociatedBundle

variable [ContinuousMul G]

/-- The class of `(p • g, H)` in `P ×_G (G ⧸ H)` is that of `(p, gH)`. -/
theorem mk_op_smul_coe_one {b : B} (p : P b) (g : G) :
    AssociatedBundle.mk G (op g • p) ((1 : G) : G ⧸ H) = AssociatedBundle.mk G p (g : G ⧸ H) := by
  rw [mk_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]

/-- The classes of `(p, H)` and `(q, H)` in `P ×_G (G ⧸ H)` agree exactly when the element of `G`
carrying `p` to `q` lies in `H`. -/
@[simp]
theorem mk_coe_one_eq_mk_coe_one_iff {b : B} {p q : P b} :
    AssociatedBundle.mk G p ((1 : G) : G ⧸ H) = AssociatedBundle.mk G q ((1 : G) : G ⧸ H) ↔
      PrincipalBundle.division G p q ∈ H := by
  rw [mk_eq_mk_iff, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, inv_one,
    one_mul]

end AssociatedBundle

namespace PrincipalBundle

section ContinuousMul

variable [ContinuousMul G]

/-- The points `p` of `P` in whose frame the section `s` of `P ×_G (G ⧸ H)` is the coset `H`, that
is, the points with `s(b) = [p, H]` for `b` the base point of `p`. -/
def reductionOfSection (s : ∀ b, AssociatedBundle G P (G ⧸ H) b) : Set (TotalSpace G P) :=
  {p | sectionFunction s p = ((1 : G) : G ⧸ H)}

/-- The points of `TauCeti.PrincipalBundle.reductionOfSection s` are those at which the function
representing `s` is the coset `H`. -/
theorem mem_reductionOfSection_iff_sectionFunction {s : ∀ b, AssociatedBundle G P (G ⧸ H) b}
    {p : TotalSpace G P} :
    p ∈ reductionOfSection s ↔ sectionFunction s p = ((1 : G) : G ⧸ H) :=
  Iff.rfl

/-- The points of `TauCeti.PrincipalBundle.reductionOfSection s` over `b` are the points `p` with
`[p, H] = s(b)`. -/
@[simp]
theorem mk_mem_reductionOfSection {s : ∀ b, AssociatedBundle G P (G ⧸ H) b} {b : B} {p : P b} :
    (⟨b, p⟩ : TotalSpace G P) ∈ reductionOfSection s ↔
      AssociatedBundle.mk G p ((1 : G) : G ⧸ H) = s b :=
  sectionFunction_eq_iff s p _

/-- The elements of `G` carrying a point of `TauCeti.PrincipalBundle.reductionOfSection s` to
another one are the elements of `H`. -/
theorem op_smul_mem_reductionOfSection_iff {s : ∀ b, AssociatedBundle G P (G ⧸ H) b}
    {p : TotalSpace G P} (hp : p ∈ reductionOfSection s) (g : G) :
    op g • p ∈ reductionOfSection s ↔ g ∈ H := by
  obtain ⟨b, p⟩ := p
  rw [mem_reductionOfSection_iff_sectionFunction] at hp
  rw [TotalSpace.smul_mk, mem_reductionOfSection_iff_sectionFunction, sectionFunction_smul, hp,
    MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, inv_inv, mul_one]

/-- The set `TauCeti.PrincipalBundle.reductionOfSection s` meets every fibre of `P`. -/
theorem exists_mk_mem_reductionOfSection (s : ∀ b, AssociatedBundle G P (G ⧸ H) b) (b : B) :
    ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ reductionOfSection s := by
  obtain ⟨p, x, hx⟩ := AssociatedBundle.exists_mk (s b)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ⟨op g • p, mk_mem_reductionOfSection.2 <| (mk_op_smul_coe_one p g).trans hx⟩

/-- The section `b ↦ [p, H]` of `P ×_G (G ⧸ H)` of a set `S` of points of `P` meeting every fibre,
for a point `p` of `S` over `b`. It does not depend on `p` when `S` meets the fibre in one orbit of
`H` (`TauCeti.PrincipalBundle.sectionOfReduction_eq_mk`). -/
noncomputable def sectionOfReduction (H : Subgroup G) {S : Set (TotalSpace G P)}
    (hS : ∀ b, ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S) (b : B) :
    AssociatedBundle G P (G ⧸ H) b :=
  AssociatedBundle.mk G (hS b).choose ((1 : G) : G ⧸ H)

/-- The section of a set `S` meeting every fibre in one orbit of `H` is `[p, H]` at `b`, for every
point `p` of `S` over `b`. -/
theorem sectionOfReduction_eq_mk {S : Set (TotalSpace G P)}
    (hSH : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H)
    (hS : ∀ b, ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S) {b : B} {p : P b}
    (hp : (⟨b, p⟩ : TotalSpace G P) ∈ S) :
    sectionOfReduction H hS b = AssociatedBundle.mk G p ((1 : G) : G ⧸ H) := by
  rw [sectionOfReduction, mk_coe_one_eq_mk_coe_one_iff, ← hSH _ (hS b).choose_spec,
    smul_division_mk]
  exact hp

/-- The set of the section of a set `S` meeting every fibre in one orbit of `H` is `S`. -/
theorem reductionOfSection_sectionOfReduction {S : Set (TotalSpace G P)}
    (hSH : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H)
    (hS : ∀ b, ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S) :
    reductionOfSection (sectionOfReduction H hS) = S := by
  ext ⟨b, p⟩
  rw [mk_mem_reductionOfSection]
  refine ⟨fun h ↦ ?_, fun h ↦ (sectionOfReduction_eq_mk hSH hS h).symm⟩
  obtain ⟨q, hq⟩ := hS b
  -- `[q, H] = [p, H]` for a point `q` of `S`, so `H` contains the element carrying `q` to `p`.
  rw [sectionOfReduction_eq_mk hSH hS hq, eq_comm, mk_coe_one_eq_mk_coe_one_iff, ← hSH _ hq,
    smul_division_mk] at h
  exact h

/-- A section of `P ×_G (G ⧸ H)` is the section of its set of points. -/
@[simp]
theorem sectionOfReduction_reductionOfSection (s : ∀ b, AssociatedBundle G P (G ⧸ H) b) :
    sectionOfReduction H (exists_mk_mem_reductionOfSection s) = s := by
  funext b
  obtain ⟨p, hp⟩ := exists_mk_mem_reductionOfSection s b
  rw [sectionOfReduction_eq_mk (fun _ hp ↦ op_smul_mem_reductionOfSection_iff hp) _ hp,
    mk_mem_reductionOfSection.1 hp]

/-- **Reductions and sections of the homogeneous-space bundle.** The sets of points of a principal
`G`-bundle `P` which meet every fibre in one orbit of a subgroup `H` correspond to the sections of
the associated bundle `P ×_G (G ⧸ H)`: the set `S` corresponds to the section `b ↦ [p, H]`, for `p`
a point of `S` over `b`. -/
noncomputable def reductionEquivSection :
    {S : Set (TotalSpace G P) // (∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H) ∧
      ∀ b, ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S} ≃ ∀ b, AssociatedBundle G P (G ⧸ H) b where
  toFun S := sectionOfReduction H S.property.2
  invFun s := ⟨reductionOfSection s, fun _ hp ↦ op_smul_mem_reductionOfSection_iff hp,
    exists_mk_mem_reductionOfSection s⟩
  left_inv S := Subtype.ext <|
    reductionOfSection_sectionOfReduction S.property.1 S.property.2
  right_inv := sectionOfReduction_reductionOfSection

@[simp]
theorem reductionEquivSection_apply
    (S : {S : Set (TotalSpace G P) // (∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H) ∧
      ∀ b, ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S}) :
    reductionEquivSection S = sectionOfReduction H S.property.2 :=
  (rfl)

@[simp]
theorem coe_reductionEquivSection_symm_apply (s : ∀ b, AssociatedBundle G P (G ⧸ H) b) :
    (reductionEquivSection.symm s : Set (TotalSpace G P)) = reductionOfSection s :=
  (rfl)

end ContinuousMul

/-- **A reduction to a closed subgroup is closed.** For a closed subgroup `H`, the points `p` of
`P` with `s(b) = [p, H]`, for a continuous section `s` of `P ×_G (G ⧸ H)`, form a closed set. -/
theorem isClosed_reductionOfSection [IsTopologicalGroup G] [IsClosed (H : Set G)]
    {s : ∀ b, AssociatedBundle G P (G ⧸ H) b}
    (hs : Continuous fun b ↦ (⟨b, s b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G P (G ⧸ H)))) :
    IsClosed (reductionOfSection s) :=
  isClosed_singleton.preimage (continuous_sectionFunction s hs)

section LocalSections

variable [IsTopologicalGroup G] {S : Set (TotalSpace G P)}
  (hSH : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H)
  (hsec : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∃ τ : ∀ b, P b,
    (∀ y ∈ U, (⟨y, τ y⟩ : TotalSpace G P) ∈ S) ∧
      ContinuousOn (fun y ↦ TotalSpace.mk' G y (τ y)) U)

include hSH hsec

/-- **The section of a set with continuous local sections is continuous**, for a set `S` which the
right action carries into itself by exactly the elements of `H`. -/
theorem continuous_sectionOfReduction (hS : ∀ b, ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S) :
    Continuous fun b ↦
      (⟨b, sectionOfReduction H hS b⟩ : TotalSpace (G ⧸ H) (AssociatedBundle G P (G ⧸ H))) := by
  refine continuous_iff_continuousAt.2 fun b₀ ↦ ?_
  obtain ⟨U, hU, hb₀, τ, hτS, hτ⟩ := hsec b₀
  -- Over `U` the section is `b ↦ [τ b, H]`.
  refine ((hτ.totalSpaceMk_associatedBundleMk (continuousOn_const
    (c := ((1 : G) : G ⧸ H)))).congr fun b hb ↦ ?_).continuousAt (hU.mem_nhds hb₀)
  rw [sectionOfReduction_eq_mk hSH hS (hτS b hb)]

/-- **A set with continuous local sections, carried into itself by exactly the elements of a closed
subgroup, is closed** in the total space of `P`. -/
theorem isClosed_of_forall_exists_section (hH : IsClosed (H : Set G)) : IsClosed S := by
  have hS (b : B) : ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S :=
    let ⟨_, _, hb, τ, hτS, _⟩ := hsec b
    ⟨τ b, hτS b hb⟩
  rw [← reductionOfSection_sectionOfReduction hSH hS]
  exact isClosed_reductionOfSection (continuous_sectionOfReduction hSH hsec hS)

end LocalSections

end PrincipalBundle

end TauCeti
