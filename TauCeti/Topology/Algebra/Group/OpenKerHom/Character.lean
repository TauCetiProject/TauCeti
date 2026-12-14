/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.OpenKerHom.Basic
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic

import TauCeti.Algebra.Module.CharacterModule
import TauCeti.Algebra.Module.CharacterModule.Range
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic

/-!
# Homomorphisms with open kernel and compact `ℚ/ℤ`-character evaluation

For a group `G` with separately continuous multiplication and a commutative group `A`, the
homomorphisms `χ : G →* A` whose kernel is open form a subgroup `TauCeti.openKerHom G A`.
When `G` is compact, every finitely generated subgroup of `openKerHom G A` is finite
(via `TauCeti.Group.IsLocallyFinite`), and every homomorphism from the open-kernel
`ℚ/ℤ`-characters `openKerHom G (Multiplicative (AddCircle (1 : ℚ)))` to `ℚ/ℤ` is evaluation at a
point of `G` (`TauCeti.exists_forall_openKerHom_apply_eq`).
Over a nonarchimedean group `G`, open-kernel
`ℚ/ℤ`-characters separate points from closed kernels of homomorphisms into commutative groups
(`MonoidHom.exists_isOpen_ker_apply_ne_one_of_notMem_ker`).

## Main definitions and results

* `TauCeti.openKerHom` and `TauCeti.mem_openKerHom`: the subgroup of homomorphisms `G →* A` with
  open kernel.
* The `TauCeti.Group.IsLocallyFinite` instance makes finitely generated subgroups finite.
* `TauCeti.exists_forall_openKerHom_apply_eq`: for a compact group `G`, every homomorphism from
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
  let i := (V.map f).subtype.toAdditive
  have hnot : Additive.ofMul (f σ) ∉ i.range := by
    rintro ⟨g, hg⟩
    have hmem : f σ ∈ V.map f := by
      have hfg : (g.toMul : C) = f σ := Additive.ofMul.injective hg
      exact hfg ▸ g.toMul.property
    obtain ⟨g, hg, hfg⟩ := Subgroup.mem_map.1 hmem
    exact hV (V.inv_mem hg) (by simp [hfg] : σ * g⁻¹ ∈ f.ker)
  have hsep := mt (i.mem_range_iff_forall_characterModule (Additive.ofMul (f σ))).2 hnot
  push Not at hsep
  obtain ⟨u, hu, hne⟩ := hsep
  let ψ : G →* Multiplicative (AddCircle (1 : ℚ)) := u.toMultiplicativeRight.comp f
  have ψ_apply (g : G) : ψ g = Multiplicative.ofAdd (u (Additive.ofMul (f g))) :=
    congrFun (AddMonoidHom.coe_toMultiplicativeRight u) (f g)
  have hV_le : V.toSubgroup ≤ ψ.ker := fun g hg ↦ by
    rw [MonoidHom.mem_ker, ψ_apply, ofAdd_eq_one]
    exact hu (Additive.ofMul ⟨f g, mem_map_of_mem f hg⟩)
  refine ⟨ψ, Subgroup.isOpen_mono hV_le V.isOpen, fun g hg ↦ ?_, ?_⟩
  · simp [ψ, mem_ker.1 hg]
  · intro h
    apply hne
    simpa only [ψ_apply, toAdd_ofAdd, toAdd_one] using congrArg Multiplicative.toAdd h

end MonoidHom

namespace TauCeti

section CompactEval

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G] [CompactSpace G]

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
      let T := Subgroup.closure (S : Set (openKerHom G (Multiplicative (AddCircle (1 : ℚ)))))
      have : Finite T := inferInstance
      obtain ⟨g, hg⟩ := MonoidHom.exists_forall_apply_eq_of_finite
        ((openKerHom G _).subtype.comp T.subtype)
        ((Subtype.val_injective).comp (Subtype.val_injective)) (t.comp T.subtype)
      exact ⟨g, Set.mem_iInter.2 fun χ ↦
        Set.mem_iInter.2 fun hχ ↦ hg ⟨χ, Subgroup.subset_closure hχ⟩⟩
  simpa [Set.Nonempty] using hne

end CompactEval

end TauCeti
