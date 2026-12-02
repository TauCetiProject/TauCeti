/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Homomorphisms with open kernel and compact `ℚ/ℤ`-character evaluation

For a group `G` with separately continuous multiplication and a commutative group `A`, the
homomorphisms `χ : G →* A` whose kernel is open form a subgroup `TauCeti.openKerHom G A`.
When `G` is compact, every finitely generated subgroup of `openKerHom G A` is finite
(`TauCeti.finite_closure_openKerHom`), and every homomorphism from the open-kernel
`ℚ/ℤ`-characters `openKerHom G (Multiplicative (AddCircle (1 : ℚ)))` to `ℚ/ℤ` is evaluation at a
point of `G` (`TauCeti.exists_forall_mem_openKerHom_apply_eq_of_finset`,
`TauCeti.exists_forall_openKerHom_apply_eq`). Over a nonarchimedean group `G`, open-kernel
`ℚ/ℤ`-characters separate points from closed kernels of homomorphisms into commutative groups
(`MonoidHom.exists_isOpen_ker_apply_ne_one_of_notMem_ker`).

## Main definitions and results

* `TauCeti.openKerHom` and `TauCeti.mem_openKerHom`: the subgroup of homomorphisms `G →* A` with
  open kernel.
* `TauCeti.finite_closure_openKerHom`: any finitely generated subgroup of `openKerHom G A` for a
  compact group `G` is finite.
* `TauCeti.exists_forall_mem_openKerHom_apply_eq_of_finset` and
  `TauCeti.exists_forall_openKerHom_apply_eq`: for a compact group `G`, every homomorphism from
  the open-kernel `ℚ/ℤ`-characters of `G` to `ℚ/ℤ` is evaluation at a point of `G`.
* `MonoidHom.exists_isOpen_ker_apply_ne_one_of_notMem_ker`: in a nonarchimedean group `G`,
  open-kernel `ℚ/ℤ`-characters separate points from closed kernels of homomorphisms into
  commutative groups.

## Provenance

Adapted from `New.QZChar.exists_apply_ne_zero_of_notMem_ker`,
`New.QZChar.exists_eval_eq_on_finset`, and `New.QZChar.exists_eval_eq` in
`src/Lib/General/Groups/ProfiniteCharacters.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Springer, 2010, §2.9.
-/

public section

open Subgroup QuotientGroup MonoidHom

namespace MonoidHom

/-- In a nonarchimedean group `G`, if `f : G →* C` is a homomorphism into a commutative group with
closed kernel and `σ ∉ f.ker`, then some open-kernel `ℚ/ℤ`-character vanishes on `f.ker` and is
nontrivial at `σ`. -/
theorem exists_isOpen_ker_apply_ne_one_of_notMem_ker {G C : Type*} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [CommGroup C] (f : G →* C) (σ : G) (hf : IsClosed (f.ker : Set G))
    (hσ : σ ∉ f.ker) :
    ∃ χ : G →* Multiplicative (AddCircle (1 : ℚ)),
      IsOpen (χ.ker : Set G) ∧ f.ker ≤ χ.ker ∧ χ σ ≠ 1 := by
  obtain ⟨V, hV⟩ : ∃ V : OpenSubgroup G, (V : Set G) ⊆ (fun g ↦ σ * g) ⁻¹' (f.ker : Set G)ᶜ :=
    NonarchimedeanGroup.is_nonarchimedean _ ((map_mul_left_nhds_one σ).le (hf.compl_mem_nhds hσ))
  let π : C →* C ⧸ V.map f := QuotientGroup.mk' (V.map f)
  have hne : Additive.ofMul (π (f σ)) ≠ 0 := by
    intro h0
    obtain ⟨g, hg, hfg⟩ : ∃ g ∈ V, f g = f σ := (QuotientGroup.eq_one_iff (f σ)).1 h0
    exact hV (V.inv_mem hg) (by simp [hfg] : σ * g⁻¹ ∈ f.ker)
  obtain ⟨u, hu⟩ : ∃ u : CharacterModule (Additive (C ⧸ V.map f)), u (.ofMul (π (f σ))) ≠ 0 := by
    by_contra h
    push Not at h
    refine hne (TauCeti.CharacterModule.eval_injective _ (AddMonoidHom.ext fun u ↦ ?_))
    exact (h u).trans (map_zero u).symm
  let ψ : G →* Multiplicative (AddCircle (1 : ℚ)) := (u.toMultiplicativeRight.comp π).comp f
  have hV_le : V.toSubgroup ≤ ψ.ker := fun g hg ↦ by
    have h1 : π (f g) = 1 := (QuotientGroup.eq_one_iff (f g)).2 (mem_map_of_mem f hg)
    simp [ψ, h1]
  refine ⟨ψ, Subgroup.isOpen_mono hV_le V.isOpen, fun g hg ↦ ?_, ?_⟩
  · simp [ψ, mem_ker.1 hg]
  · exact fun h ↦ hu (congrArg Multiplicative.toAdd h)

end MonoidHom

namespace TauCeti

section OpenKerHom

variable (G A : Type*) [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CommGroup A]

/-- The subgroup of homomorphisms `G →* A` whose kernel is open in `G`. -/
def openKerHom : Subgroup (G →* A) where
  carrier := {χ : G →* A | IsOpen (χ.ker : Set G)}
  mul_mem' {χ ψ} hχ hψ :=
    Subgroup.isOpen_mono (MonoidHom.ker_inf_ker_le_ker_mul χ ψ) (hχ.inter hψ)
  one_mem' := by simp [MonoidHom.ker_one]
  inv_mem' {χ} hχ := by rwa [Set.mem_ofPred_eq, MonoidHom.ker_inv]

variable {G A}

/-- Membership in `openKerHom G A` is openness of the kernel. -/
@[simp]
theorem mem_openKerHom {χ : G →* A} : χ ∈ openKerHom G A ↔ IsOpen (χ.ker : Set G) := by
  exact Iff.rfl

/-- The subgroup of `openKerHom G A` generated by any finite set of homomorphisms with open kernel
out of a compact group `G` is finite. -/
theorem finite_closure_openKerHom [CompactSpace G] (S : Finset (openKerHom G A)) :
    Finite (Subgroup.closure (S : Set (openKerHom G A))) := by
  have htors : IsMulTorsion (openKerHom G A) := fun χ ↦
    Submonoid.isOfFinOrder_coe.1 (χ.val.isOfFinOrder_of_isOpen_ker (mem_openKerHom.1 χ.property))
  exact CommGroup.finite_of_fg_isMulTorsion _ (htors.subgroup _)

end OpenKerHom

section CompactEval

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]

/-- On any finite set `S` of open-kernel `ℚ/ℤ`-characters of a compact group `G`, every
homomorphism `t` from the character group to `ℚ/ℤ` agrees with evaluation at some point of `G`. -/
theorem exists_forall_mem_openKerHom_apply_eq_of_finset
    (t : openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →* Multiplicative (AddCircle (1 : ℚ)))
    (S : Finset (openKerHom G (Multiplicative (AddCircle (1 : ℚ))))) :
    ∃ g : G, ∀ χ ∈ S, χ.val g = t χ := by
  let T : Subgroup (openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) :=
    Subgroup.closure (S : Set _)
  have : Finite T := finite_closure_openKerHom S
  have hT_fin : Finite (Additive T) := Finite.of_equiv T Additive.ofMul
  let ev : Additive G →+ CharacterModule (Additive T) :=
    AddMonoidHom.mk'
      (fun g ↦ AddMonoidHom.mk' (fun χ ↦ (χ.toMul.val.val g.toMul).toAdd) fun χ₁ χ₂ ↦ by
        simp [MonoidHom.mul_apply])
      fun g₁ g₂ ↦ AddMonoidHom.ext fun χ ↦
        -- `CharacterModule` addition is pointwise on underlying `AddMonoidHom`s.
        congrArg Multiplicative.toAdd (map_mul χ.toMul.val.val g₁.toMul g₂.toMul)
  let E : AddSubgroup (CharacterModule (Additive T)) := ev.range
  have h_inj : Function.Injective (E.subtype.flip : Additive T →+ CharacterModule E) := by
    intro χ ψ h_eq
    refine Additive.toMul.injective (Subtype.ext (Subtype.ext (MonoidHom.ext fun g ↦ ?_)))
    exact Multiplicative.toAdd.injective (DFunLike.congr_fun h_eq (ev.rangeRestrict (.ofMul g)))
  have h_card : Nat.card (CharacterModule (Additive T)) ≤ Nat.card E :=
    calc Nat.card (CharacterModule (Additive T))
        = Nat.card (Additive T) := natCard_characterModule (Additive T)
      _ ≤ Nat.card (CharacterModule E) := Nat.card_le_card_of_injective _ h_inj
      _ = Nat.card E := natCard_characterModule E
  let tT : CharacterModule (Additive T) :=
    { toFun := fun χ ↦ (t χ.toMul.val).toAdd
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp }
  obtain ⟨g, hg⟩ : ∃ g : Additive G, ev g = tT :=
    AddMonoidHom.range_eq_top.1 (E.eq_top_of_le_card h_card) tT
  refine ⟨g.toMul, fun χ hχ ↦ ?_⟩
  exact Multiplicative.toAdd.injective
    (DFunLike.congr_fun hg (Additive.ofMul ⟨χ, Subgroup.subset_closure hχ⟩))

/-- For a compact group `G`, every homomorphism from the open-kernel `ℚ/ℤ`-characters of `G` to
`ℚ/ℤ` agrees with evaluation at some point of `G`. -/
theorem exists_forall_openKerHom_apply_eq
    (t : openKerHom G (Multiplicative (AddCircle (1 : ℚ))) →* Multiplicative (AddCircle (1 : ℚ))) :
    ∃ g : G, ∀ χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ))), χ.val g = t χ := by
  let _ : TopologicalSpace (Multiplicative (AddCircle (1 : ℚ))) := ⊥
  have _ : DiscreteTopology (Multiplicative (AddCircle (1 : ℚ))) := ⟨rfl⟩
  have hclosed (χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ)))) :
      IsClosed {g : G | χ.val g = t χ} :=
    isClosed_eq (χ.val.continuous_of_isOpen_ker (mem_openKerHom.1 χ.property)) continuous_const
  have hne : (⋂ χ : openKerHom G (Multiplicative (AddCircle (1 : ℚ))),
      {g : G | χ.val g = t χ}).Nonempty :=
    CompactSpace.iInter_nonempty hclosed fun S ↦ by
      simpa [Set.Nonempty] using exists_forall_mem_openKerHom_apply_eq_of_finset t S
  simpa [Set.Nonempty] using hne

end CompactEval

end TauCeti
