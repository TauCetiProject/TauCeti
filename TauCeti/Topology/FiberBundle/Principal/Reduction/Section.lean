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
(`TauCeti.PrincipalBundle.isClosed_reductionOfSection`). The sets with `C^n` local sections, which
are the `C^n` reductions of the structure group of `P` to `H`, correspond to the `C^n` sections;
see `TauCeti.Geometry.Manifold.FiberBundle.Principal.Reduction.Section`.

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

namespace TauCeti.PrincipalBundle

variable {B G : Type*} [Group G] [TopologicalSpace B] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {H : Subgroup G}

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
  refine ⟨op g • p, mk_mem_reductionOfSection.2 ?_⟩
  rw [AssociatedBundle.mk_smul, MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, hx]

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
  have hg : division G p (hS b).choose ∈ H := (hSH ⟨b, p⟩ hp _).1 <| by
    rw [TotalSpace.smul_mk, smul_division]
    exact (hS b).choose_spec
  rw [sectionOfReduction, ← smul_division (G := G) p (hS b).choose, AssociatedBundle.mk_smul,
    MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
  exact congrArg (AssociatedBundle.mk G p) (QuotientGroup.eq.2 <| by rwa [mul_one, inv_mem_iff])

/-- The set of the section of a set `S` meeting every fibre in one orbit of `H` is `S`. -/
theorem reductionOfSection_sectionOfReduction {S : Set (TotalSpace G P)}
    (hSH : ∀ p ∈ S, ∀ g : G, op g • p ∈ S ↔ g ∈ H)
    (hS : ∀ b, ∃ p : P b, (⟨b, p⟩ : TotalSpace G P) ∈ S) :
    reductionOfSection (sectionOfReduction H hS) = S := by
  ext ⟨b, p⟩
  rw [mk_mem_reductionOfSection]
  refine ⟨fun h ↦ ?_, fun h ↦ (sectionOfReduction_eq_mk hSH hS h).symm⟩
  obtain ⟨q, hq⟩ := hS b
  -- `[p, H] = [q, H]` for a point `q` of `S`, so `H` contains the element carrying `q` to `p`.
  rw [sectionOfReduction_eq_mk hSH hS hq, ← smul_division (G := G) q p,
    AssociatedBundle.mk_smul, (AssociatedBundle.mk_bijective q).1.eq_iff,
    MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.eq, mul_one, inv_mem_iff] at h
  simpa only [TotalSpace.smul_mk, smul_division] using (hSH _ hq _).2 h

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

end TauCeti.PrincipalBundle
