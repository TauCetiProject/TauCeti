/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.InternalHom.Basic
import Mathlib.GroupTheory.Index
import TauCeti.Algebra.Module.ZMod.Dual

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
  -- Composing with `e⁻¹` turns `G`-equivariant maps into `H`-equivariant ones, and back.
  have hequiv (f : M →+ N) :
      (∀ (g : G) (m : M), f (g • m) = g • f m) ↔
        ∀ (h : H) (m : M), e.symm (f (h • m)) = h • e.symm (f m) := by
    refine ⟨fun hf h m ↦ ?_, fun hf g m ↦ ?_⟩
    · rw [← hM, hf, e.symm_apply_eq, he, e.apply_symm_apply]
    · obtain ⟨h, rfl⟩ := hφ g
      rw [hM, ← e.apply_symm_apply (f (h • m)), hf, he, e.apply_symm_apply]
  refine Nat.card_congr
    { toFun := fun f ↦ ⟨of H ((e.symm : N →+ N').comp f.val.toAddMonoidHom), ?_⟩
      invFun := fun f ↦ ⟨of G ((e : N' →+ N).comp f.val.toAddMonoidHom), ?_⟩
      left_inv := fun f ↦ Subtype.ext (InternalHom.ext (AddMonoidHom.ext fun m ↦ by simp))
      right_inv := fun f ↦ Subtype.ext (InternalHom.ext (AddMonoidHom.ext fun m ↦ by simp)) }
  · rw [FixedPoints.mem_addSubgroup, ← MulAction.mem_fixedPoints, mem_fixedPoints_iff]
    exact (hequiv _).mp (mem_fixedPoints_iff.mp f.property)
  · rw [FixedPoints.mem_addSubgroup, ← MulAction.mem_fixedPoints, mem_fixedPoints_iff]
    refine (hequiv _).mpr fun h m ↦ ?_
    simpa using (mem_fixedPoints_iff.mp f.property) h m

end InternalHom

end TauCeti
