/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Module.ZMod.Dual
import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree

/-!
# Invariant homomorphisms into a cyclic module

Let a group `G` act on additive groups `M` and `N`. The invariants of the internal hom
`InternalHom G M N` under the conjugation action are the `G`-equivariant homomorphisms
`M → N` (`TauCeti.InternalHom.mem_fixedPoints_iff`). This file bounds and compares their number.

* **A bound by one element.** If `γ ∈ G` acts trivially on `N`, an equivariant `f : M → N`
  satisfies `f (γ m - m) = γ f(m) - f(m) = 0`, so it factors through the coinvariants
  `M ⧸ (γ - 1)M` of `γ`. When `N` is cyclic and `M` is finite, the homomorphisms
  `M ⧸ (γ - 1)M → N` are at most as many as the elements of `M ⧸ (γ - 1)M`
  (`TauCeti.natCard_addMonoidHom_zmod_le`), which are as many as the vectors of `M` fixed by `γ`.
  So there are at most `#ker(γ - 1)` invariant homomorphisms
  (`TauCeti.InternalHom.natCard_fixedPoints_le_natCard_ker`). For `N = μₙ` and `γ` in an inertia
  group, which fixes the roots of unity of order prime to the residue characteristic, this bounds
  the order of `H²` of a local field by local duality.
* **Change of group.** Along a surjection `φ : H → G` and an `H`-equivariant identification of
  the targets, the invariant homomorphisms for `G` and for `H` correspond
  (`TauCeti.InternalHom.natCard_fixedPoints_eq_of_surjective`). This is how the invariants are
  read for two models of one profinite group, such as the absolute Galois group of a completion and
  a decomposition group in the absolute Galois group of a number field.
-/

public section

namespace TauCeti

namespace InternalHom

variable {G : Type*} [Group G] {M : Type*} [AddCommGroup M] [DistribMulAction G M]
  {N : Type*} [AddCommGroup N] [DistribMulAction G N]

/-- **An invariant homomorphism into a module fixed by `γ` kills `(γ - 1)M`.** If `γ` acts
trivially on `N` and `f : M → N` is `G`-equivariant, then `f (γ m - m) = 0`. -/
theorem range_smulSubId_le_ker {γ : G} (hγ : ∀ y : N, γ • y = y)
    {f : InternalHom G M N} (hf : f ∈ FixedPoints.addSubgroup G (InternalHom G M N)) :
    (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).range ≤ f.toAddMonoidHom.ker := by
  rintro _ ⟨m, rfl⟩
  have h := (mem_fixedPoints_iff.mp hf) γ m
  rw [hγ] at h
  simp [h]

/-- **Invariant homomorphisms into a cyclic module are bounded by one fixed space.** Let `N` be
cyclic (given as `e : N ≃+ ZMod n`) and `M` finite. If `γ ∈ G` acts trivially on `N`, the
`G`-equivariant homomorphisms `M → N` are at most as many as the vectors of `M` fixed by `γ`. -/
theorem natCard_fixedPoints_le_natCard_ker [Finite M] {n : ℕ} (e : N ≃+ ZMod n) {γ : G}
    (hγ : ∀ y : N, γ • y = y) :
    Nat.card (FixedPoints.addSubgroup G (InternalHom G M N)) ≤
      Nat.card (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).ker := by
  set R := (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).range
  -- An invariant homomorphism factors through the coinvariants `M ⧸ (γ - 1)M`.
  let lift : FixedPoints.addSubgroup G (InternalHom G M N) → (M ⧸ R →+ N) := fun f ↦
    QuotientAddGroup.lift R f.val.toAddMonoidHom (range_smulSubId_le_ker hγ f.property)
  have hlift : Function.Injective lift := by
    intro f g hfg
    refine Subtype.ext (InternalHom.ext ?_)
    ext m
    simpa [lift] using DFunLike.congr_fun hfg (QuotientAddGroup.mk m)
  have : Finite (M ⧸ R →+ N) :=
    .of_equiv _ (AddEquiv.addMonoidHomCongrRight (M := M ⧸ R) e).toEquiv.symm
  calc Nat.card (FixedPoints.addSubgroup G (InternalHom G M N))
      ≤ Nat.card (M ⧸ R →+ N) := Nat.card_le_card_of_injective lift hlift
    _ = Nat.card (M ⧸ R →+ ZMod n) :=
      Nat.card_congr (AddEquiv.addMonoidHomCongrRight (M := M ⧸ R) e).toEquiv
    _ ≤ Nat.card (M ⧸ R) := natCard_addMonoidHom_zmod_le
    _ = Nat.card (DistribSMul.toAddMonoidHom M γ - AddMonoidHom.id M).ker :=
      (AddSubgroup.index_eq_card R).symm.trans AddSubgroup.index_range

/-- **Invariant homomorphisms along a surjection of groups.** Let `φ : H →* G` be surjective, let
`H` act on `M` through `φ`, and let `e : N' ≃+ N` intertwine an action of `H` on `N'` with the
action of `G` on `N` through `φ`. Then the `G`-equivariant homomorphisms `M → N` and the
`H`-equivariant homomorphisms `M → N'` are equally many. -/
theorem natCard_fixedPoints_eq_of_surjective {H : Type*} [Group H] [DistribMulAction H M]
    {N' : Type*} [AddCommGroup N'] [DistribMulAction H N'] {φ : H →* G}
    (hφ : Function.Surjective φ) (hM : ∀ (h : H) (m : M), φ h • m = h • m) (e : N' ≃+ N)
    (he : ∀ (h : H) (y : N'), e (h • y) = φ h • e y) :
    Nat.card (FixedPoints.addSubgroup G (InternalHom G M N)) =
      Nat.card (FixedPoints.addSubgroup H (InternalHom H M N')) := by
  -- Composing with `e⁻¹` is a bijective coefficient map compatible with `φ`, so the degree-zero
  -- pullback along it is a bijection of invariants.
  let f : InternalHom G M N →+ InternalHom H M N' :=
    { toFun := fun F ↦ of H ((e.symm : N →+ N').comp F.toAddMonoidHom)
      map_zero' := InternalHom.ext (AddMonoidHom.ext fun m ↦ by simp)
      map_add' := fun F F' ↦ InternalHom.ext (AddMonoidHom.ext fun m ↦ by simp) }
  have hf : Function.Bijective f := by
    refine ⟨fun F F' hFF' ↦ InternalHom.ext (AddMonoidHom.ext fun m ↦ e.symm.injective ?_),
      fun F ↦ ⟨of G ((e : N' →+ N).comp F.toAddMonoidHom),
        InternalHom.ext (AddMonoidHom.ext fun m ↦ by simp [f])⟩⟩
    simpa [f] using DFunLike.congr_fun (congrArg InternalHom.toAddMonoidHom hFF') m
  have hequiv (h : H) (F : InternalHom G M N) : f (φ h • F) = h • f F := by
    refine InternalHom.ext (AddMonoidHom.ext fun m ↦ ?_)
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toAddMonoidHom_smul, homAction_apply,
      AddMonoidHom.coe_comp, AddMonoidHom.coe_ofClass, Function.comp_apply, ← map_inv, hM]
    rw [e.symm_apply_eq, he, e.apply_symm_apply]
  exact Nat.card_congr (Equiv.ofBijective _
    (ContCohomology.explicitMap0_bijective _ _ φ hφ f hf hequiv))

end InternalHom

end TauCeti
