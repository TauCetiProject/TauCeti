/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Stabilizer
public import Mathlib.RingTheory.Ideal.Colon

/-!
# Elements acting by scalars

If an element `g` acts in a representation `ρ` on `V` by a scalar `c`, then `ρ g = 1` as soon as
`c - 1` annihilates `V`. On `V = k ⧸ (p)` this says: `ρ g = 1` when `p ∣ c - 1`.

If a group or monoid acts through a character `ω`, that is with `ρ g v = ω g • v`, then the values
and the kernel of `ω` can be read off from the action.

## Main results

* `Representation.eq_one_of_sub_one_mem_annihilator`: an element acting by a scalar `c` with
  `c - 1` in the annihilator of `V` acts trivially.
* `Representation.eq_one_of_dvd_sub_one`: on `k ⧸ (p)`, an element acting by a scalar `c` with
  `p ∣ c - 1` acts trivially.
* `Representation.val_eq_of_forall_apply_eq_smul`,
  `Representation.ker_eq_stabilizer_of_forall_apply_eq_smul`,
  `Representation.mem_ker_iff_of_forall_apply_eq_smul` and
  `Representation.IntertwiningMap.eq_of_forall_apply_eq_smul`: the values and the kernel of a
  character through which a group or monoid acts, and its invariance under nonzero intertwining
  maps.
-/

public section

namespace Representation

open Module

variable {k G V W : Type*}

section Element

variable [CommRing k] [Monoid G] [AddCommGroup V] [Module k V]

/-- An element acting by a scalar `c` with `c - 1` in the annihilator of `V` acts trivially. -/
theorem eq_one_of_sub_one_mem_annihilator {ρ : Representation k G V} {g : G} {c : k}
    (hρ : ∀ v, ρ g v = c • v) (hc : c - 1 ∈ Module.annihilator k V) : ρ g = 1 :=
  LinearMap.ext fun v ↦ by
    have := Module.mem_annihilator.1 hc v
    rwa [sub_smul, one_smul, sub_eq_zero, ← hρ] at this

/-- On `k ⧸ (p)`, an element acting by a scalar `c` with `p ∣ c - 1` acts trivially. -/
theorem eq_one_of_dvd_sub_one {p : k} {ρ : Representation k G (k ⧸ Ideal.span {p})} {g : G}
    {c : k} (hρ : ∀ v, ρ g v = c • v) (hc : p ∣ c - 1) : ρ g = 1 :=
  eq_one_of_sub_one_mem_annihilator hρ <| by
    rw [Ideal.annihilator_quotient]
    exact Ideal.mem_span_singleton.2 hc

end Element

section ActsThroughCharacter

/-- If a group acts on a faithful module through a character `ω`, the kernel of `ω` consists of the
elements that act trivially. -/
theorem mem_ker_iff_of_forall_apply_eq_smul [Group G] [CommSemiring k] [AddCommMonoid V]
    [Module k V] [FaithfulSMul k V] {ρ : Representation k G V} {ω : G →* kˣ}
    (hω : ∀ g v, ρ g v = ω g • v) {g : G} : g ∈ ω.ker ↔ ρ g = 1 := by
  refine ⟨fun hg ↦ LinearMap.ext fun v ↦ by simp [hω, MonoidHom.mem_ker.1 hg], fun hg ↦
    Units.ext (FaithfulSMul.eq_of_smul_eq_smul fun v : V ↦ ?_)⟩
  simpa [hg, Units.smul_def] using (hω g v).symm

variable [CommRing k] [IsCancelMulZero k] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

section Monoid

variable [Monoid G] {ρ : Representation k G V} {σ : Representation k G W} {ω ω' : G →* kˣ}

/-- If a monoid acts on a torsion-free module through a character `ω`, then `ω g` is the scalar by
which `g` acts on any single nonzero vector. -/
theorem val_eq_of_forall_apply_eq_smul [IsTorsionFree k V] (hω : ∀ g v, ρ g v = ω g • v) {g : G}
    {c : k} {v : V} (hv : v ≠ 0) (hc : ρ g v = c • v) : (ω g : k) = c :=
  smul_left_injective k hv <| by simpa [Units.smul_def] using (hω g v).symm.trans hc

/-- If a monoid acts on two modules through characters, the target being torsion-free, and there is
a nonzero intertwining map between them, then the characters agree. -/
theorem IntertwiningMap.eq_of_forall_apply_eq_smul [IsTorsionFree k W]
    (hω : ∀ g v, ρ g v = ω g • v) (hω' : ∀ g w, σ g w = ω' g • w) (f : IntertwiningMap ρ σ)
    (hf : f ≠ 0) : ω = ω' := by
  obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 hf
  refine MonoidHom.ext fun g ↦ Units.ext (val_eq_of_forall_apply_eq_smul hω' hv ?_).symm
  rw [← isIntertwining, hω, Units.smul_def, map_smul]

end Monoid

/-- If a group acts on a torsion-free module through a character `ω`, the kernel of `ω` is the
stabilizer of any nonzero vector. -/
theorem ker_eq_stabilizer_of_forall_apply_eq_smul [Group G] [IsTorsionFree k V]
    {ρ : Representation k G V} {ω : G →* kˣ} (hω : ∀ g v, ρ g v = ω g • v) {v : V} (hv : v ≠ 0) :
    ω.ker = ρ.stabilizer v := by
  ext g
  rw [MonoidHom.mem_ker, mem_stabilizer]
  exact ⟨fun hg ↦ by simp [hω, hg], fun hg ↦
    Units.ext (val_eq_of_forall_apply_eq_smul hω hv (by simpa using hg))⟩

end ActsThroughCharacter

end Representation
