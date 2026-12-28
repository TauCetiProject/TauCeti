/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Invariant vectors of the image of a semisimple representation

An intertwining map `f : ρ → σ` of representations of a group `G` sends invariant vectors to
invariant vectors (`Representation.IntertwiningMap.map_invariants_le`), so the image of the
invariants of `ρ` lies in the invariant part `range f ⊓ σ^G` of the range of `f`. When `ρ` is
semisimple the two are equal
(`Representation.IntertwiningMap.map_invariants_eq_range_inf_invariants`): every invariant vector
in the range of `f` is the image of an invariant vector. Indeed, the kernel of `f` has a
complementary subrepresentation `C`, on which `f` is injective; if `f v = w` with `w` invariant and
`v ∈ C`, then `f (ρ g v - v) = σ g w - w = 0` with `ρ g v - v ∈ C`, so `v` is invariant.

Without semisimplicity the equality fails: for the additive group `ℤ` acting on `k²` by unipotent
matrices, the projection onto the quotient by the invariant line is an intertwining map onto the
trivial representation, whose invariants are everything, while the invariants of `k²` map to zero.

Applied to the quotient map by a subrepresentation `W`, this lifts invariants modulo `W`: if every
`g` moves `v` by an element of `W`, then `v` is congruent modulo `W` to an invariant vector
(`Subrepresentation.exists_mem_invariants_sub_mem`).

For the representation of a compact stabilizer on a tangent space, which is semisimple, this
computes the image of the fixed tangent vectors under an equivariant differential, such as the
differential of a coadjoint-equivariant moment map.

## Main results

* `Representation.IntertwiningMap.map_invariants_eq_range_inf_invariants`: out of a semisimple
  representation, the image of the invariants is the invariant part of the range.
* `Subrepresentation.exists_mem_invariants_sub_mem`: in a semisimple representation, a vector that
  is invariant modulo a subrepresentation is congruent to an invariant vector.
-/

public section

namespace Representation.IntertwiningMap

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] {ρ : Representation k G V} {σ : Representation k G W}

/-- **The invariants of the image of a semisimple representation.** An intertwining map out of a
semisimple representation maps the invariant vectors onto the invariant vectors of its range. -/
theorem map_invariants_eq_range_inf_invariants [ρ.IsSemisimpleRepresentation]
    (f : IntertwiningMap ρ σ) :
    ρ.invariants.map f.toLinearMap = LinearMap.range f.toLinearMap ⊓ σ.invariants := by
  refine le_antisymm (le_inf LinearMap.map_le_range f.map_invariants_le) ?_
  rintro w ⟨⟨v, rfl⟩, hw⟩
  -- Replace `v` by its component in a subrepresentation complementary to the kernel of `f`.
  obtain ⟨C, hC⟩ := exists_isCompl f.ker
  obtain ⟨u, hu, c, hc, rfl⟩ :=
    Submodule.mem_sup.1 ((Subrepresentation.isCompl_toSubmodule.2 hC).sup_eq_top ▸
      Submodule.mem_top (x := v))
  have hfu : f u = 0 := by rwa [Subrepresentation.mem_toSubmodule, mem_ker] at hu
  have hwc : ∀ g, σ g (f c) = f c := fun g ↦ by
    simpa [toLinearMap_apply, hfu] using hw g
  refine ⟨c, fun g ↦ ?_, by simp [toLinearMap_apply, hfu]⟩
  -- `ρ g c - c` lies in `C` and in the kernel of `f`, which meet only in `0`.
  have hk : ρ g c - c ∈ f.ker.toSubmodule := by
    rw [Subrepresentation.mem_toSubmodule, mem_ker, map_sub, f.isIntertwining, hwc, sub_self]
  have hC' : ρ g c - c ∈ C.toSubmodule := sub_mem (C.apply_mem_toSubmodule g hc) hc
  exact sub_eq_zero.1 (Submodule.disjoint_def.1
    (Subrepresentation.isCompl_toSubmodule.2 hC).disjoint _ hk hC')

end Representation.IntertwiningMap

/-- **Lifting invariants modulo a subrepresentation.** Let `W` be a subrepresentation of a
semisimple representation. If every group element moves `v` by an element of `W`, then `v` differs
from an invariant vector by an element of `W`. -/
theorem Subrepresentation.exists_mem_invariants_sub_mem {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] {ρ : Representation k G V} [ρ.IsSemisimpleRepresentation]
    (W : Subrepresentation ρ) {v : V} (hv : ∀ g, ρ g v - v ∈ W) :
    ∃ u ∈ ρ.invariants, v - u ∈ W := by
  have h : W.mkQ v ∈ LinearMap.range W.mkQ.toLinearMap ⊓ W.quotient.invariants := by
    refine ⟨⟨v, rfl⟩, fun g ↦ ?_⟩
    rw [← W.mkQ.isIntertwining, W.coe_mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.eq _).mpr (Subrepresentation.mem_toSubmodule.mpr (hv g))
  rw [← W.mkQ.map_invariants_eq_range_inf_invariants] at h
  obtain ⟨u, hu, huv⟩ := h
  rw [W.toLinearMap_mkQ, W.coe_mkQ] at huv
  exact ⟨u, hu, Subrepresentation.mem_toSubmodule.mp ((Submodule.Quotient.eq _).mp huv.symm)⟩
