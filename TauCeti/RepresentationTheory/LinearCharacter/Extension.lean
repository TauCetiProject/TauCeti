/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.RepresentationTheory.Basic
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Extending eigenvalue characters of a representation

For a representation `ρ` of a group `G` on a `k`-module `V` over a commutative semiring `k` and
`v : V`, the elements of `G` acting on `v` by a unit scalar form a subgroup
`Representation.eigenSubgroup ρ v`. Over a field `k`, `g ∈ ρ.eigenSubgroup v` iff `∃ c : k,
ρ g v = c • v` (since `ρ g` is invertible for `v ≠ 0`, and `1 • 0 = 0` for `v = 0`).

When `c ↦ c • v` is injective, the unique unit eigenvalue defines a linear character
`Representation.eigenCharacter ρ hv : ρ.eigenSubgroup v →* kˣ`. When `G` is commutative and `kˣ`
is divisible (`RootableBy kˣ ℕ`, e.g. an algebraically closed field via
`TauCeti.IsAlgClosed.unitsRootableByNat`), Baer's criterion extends `eigenCharacter` to a global
character `χ : G →* kˣ` agreeing with every unit eigenvalue (`exists_monoidHom_eq_of_apply_eq_smul`)
and, over a field with `v ≠ 0`, with every scalar eigenvalue
(`exists_monoidHom_coe_eq_of_apply_eq_smul`).

## Main definitions

* `Representation.eigenSubgroup`, `Representation.eigenCharacter`

## Main results

* `Representation.mem_eigenSubgroup_iff`, `Representation.mem_eigenSubgroup_of_apply_eq`,
  `Representation.eigenSubgroup_comp`, `Representation.mem_eigenSubgroup_iff_exists_smul`
* `Representation.eigenCharacter_apply_smul`,
  `Representation.coe_eigenCharacter_eq_of_apply_eq_smul`,
  `Representation.eigenCharacter_eq_one_of_apply_eq`
* `Representation.exists_monoidHom_eq_of_apply_eq_smul`,
  `Representation.exists_monoidHom_coe_eq_of_apply_eq_smul`

## References

* I. Kaplansky, *Infinite Abelian Groups*, revised edition, University of Michigan Press, 1969,
  Theorem 2 (injectivity of divisible abelian groups).

## Provenance

Adapted and generalized from `New.exists_character_of_eigenvalues` in
`src/Lib/GaloisRep/Main/AttachedRepresentations.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) (commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Representation

section EigenSubgroup

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- The subgroup of `G` consisting of elements that act on `v` by a unit scalar. -/
def eigenSubgroup (v : V) : Subgroup G where
  carrier := {g : G | ∃ c : kˣ, ρ g v = (c : k) • v}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [map_mul, mul_apply_eq_comp, hd, map_smul, hc, Units.val_mul, mul_comm, smul_smul]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    calc
      ρ g⁻¹ v = ρ g⁻¹ (((c⁻¹ : kˣ) : k) • ((c : k) • v)) := by
        rw [smul_smul, Units.inv_mul, one_smul]
      _ = ((c⁻¹ : kˣ) : k) • ρ g⁻¹ (ρ g v) := by rw [← hc, map_smul]
      _ = ((c⁻¹ : kˣ) : k) • v := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

/-- An element of `G` lies in `ρ.eigenSubgroup v` iff it acts on `v` by a unit scalar. -/
@[simp]
theorem mem_eigenSubgroup_iff {v : V} {g : G} :
    g ∈ ρ.eigenSubgroup v ↔ ∃ c : kˣ, ρ g v = (c : k) • v :=
  Iff.rfl

/-- Any element fixing `v` lies in `ρ.eigenSubgroup v`. -/
theorem mem_eigenSubgroup_of_apply_eq {v : V} {g : G} (hg : ρ g v = v) : g ∈ ρ.eigenSubgroup v :=
  ⟨1, by simpa using hg⟩

/-- The `eigenSubgroup` of a pulled-back representation is the preimage of `eigenSubgroup`. -/
@[simp]
theorem eigenSubgroup_comp {H : Type*} [Group H] (f : H →* G) (v : V) :
    eigenSubgroup (ρ.comp f) v = (ρ.eigenSubgroup v).comap f :=
  SetLike.ext fun _ ↦ Iff.rfl

/-- The linear character on `ρ.eigenSubgroup v` sending each element to its unique unit eigenvalue
on `v`, assuming `c ↦ c • v` is injective. -/
noncomputable def eigenCharacter {v : V} (hv : Function.Injective (· • v : k → V)) :
    ρ.eigenSubgroup v →* kˣ where
  toFun g := Classical.choose (ρ.mem_eigenSubgroup_iff.mp g.property)
  map_one' := Units.ext <| hv <| by
    simpa using
      (Classical.choose_spec (ρ.mem_eigenSubgroup_iff.mp (ρ.eigenSubgroup v).one_mem)).symm
  map_mul' g h := Units.ext <| hv <| by
    set cgh : kˣ := Classical.choose (ρ.mem_eigenSubgroup_iff.mp (g * h).property)
    set cg : kˣ := Classical.choose (ρ.mem_eigenSubgroup_iff.mp g.property)
    set ch : kˣ := Classical.choose (ρ.mem_eigenSubgroup_iff.mp h.property)
    have hgh : ρ (g * h : G) v = (cgh : k) • v :=
      Classical.choose_spec (ρ.mem_eigenSubgroup_iff.mp (g * h).property)
    have hg : ρ (g : G) v = (cg : k) • v :=
      Classical.choose_spec (ρ.mem_eigenSubgroup_iff.mp g.property)
    have hh : ρ (h : G) v = (ch : k) • v :=
      Classical.choose_spec (ρ.mem_eigenSubgroup_iff.mp h.property)
    calc
      (cgh : k) • v = ρ g (ρ h v) := by rw [← hgh, map_mul, mul_apply_eq_comp]
      _ = ((cg * ch : kˣ) : k) • v := by
        rw [hh, map_smul, hg, Units.val_mul, mul_comm, smul_smul]

/-- Every element of `ρ.eigenSubgroup v` acts on `v` through `ρ.eigenCharacter hv`. -/
theorem eigenCharacter_apply_smul {v : V} (hv : Function.Injective (· • v : k → V))
    (g : ρ.eigenSubgroup v) : (ρ.eigenCharacter hv g : k) • v = ρ g v :=
  (Classical.choose_spec (ρ.mem_eigenSubgroup_iff.mp g.property)).symm

/-- If `g ∈ ρ.eigenSubgroup v` acts on `v` by `c`, then `ρ.eigenCharacter hv g` equals `c`. -/
theorem coe_eigenCharacter_eq_of_apply_eq_smul {v : V} (hv : Function.Injective (· • v : k → V))
    {g : ρ.eigenSubgroup v} {c : k} (hc : ρ g v = c • v) : (ρ.eigenCharacter hv g : k) = c :=
  hv ((ρ.eigenCharacter_apply_smul hv g).trans hc)

/-- Any element fixing `v` lies in the kernel of `ρ.eigenCharacter hv`. -/
theorem eigenCharacter_eq_one_of_apply_eq {v : V} (hv : Function.Injective (· • v : k → V))
    {g : ρ.eigenSubgroup v} (hg : ρ g v = v) : ρ.eigenCharacter hv g = 1 :=
  Units.ext (ρ.coe_eigenCharacter_eq_of_apply_eq_smul hv (by simpa using hg))

end EigenSubgroup

/-- If `G` is commutative, `kˣ` is divisible (`RootableBy kˣ ℕ`), and `c ↦ c • v` is injective,
some linear character `χ : G →* kˣ` agrees with every unit scalar by which `G` acts on `v`. -/
theorem exists_monoidHom_eq_of_apply_eq_smul {k G V : Type*} [CommSemiring k] [CommGroup G]
    [AddCommMonoid V] [Module k V] [RootableBy kˣ ℕ] (ρ : Representation k G V) {v : V}
    (hv : Function.Injective (· • v : k → V)) :
    ∃ χ : G →* kˣ, ∀ (g : G) (c : kˣ), ρ g v = (c : k) • v → χ g = c := by
  obtain ⟨χ, hχ⟩ := ((ρ.eigenSubgroup v).subtype.exists_comp_eq_iff_ker_le_ker_of_rootableBy
    (ρ.eigenCharacter hv)).mpr (by simp)
  exact ⟨χ, fun g c hc ↦ (DFunLike.congr_fun hχ ⟨g, ⟨c, hc⟩⟩).trans
    (Units.ext (ρ.coe_eigenCharacter_eq_of_apply_eq_smul hv hc))⟩

section Field

variable {k G V : Type*} [Field k] [AddCommMonoid V] [Module k V]

/-- Over a field, `g ∈ ρ.eigenSubgroup v` iff `v` is an eigenvector of `ρ g`. -/
theorem mem_eigenSubgroup_iff_exists_smul [Group G] (ρ : Representation k G V) {v : V} {g : G} :
    g ∈ ρ.eigenSubgroup v ↔ ∃ c : k, ρ g v = c • v := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  by_cases hv : v = 0
  · exact ⟨1, by simp [hv]⟩
  · refine ⟨Units.mk0 c ?_, hc⟩
    rintro rfl
    apply hv
    calc
      v = ρ g⁻¹ (ρ g v) := by
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      _ = 0 := by simp [hc]

/-- Over a field `k` with divisible unit group (`RootableBy kˣ ℕ`), for a commutative group `G` and
`v ≠ 0`, some linear character `χ : G →* kˣ` agrees with every scalar eigenvalue of `G` on `v`. -/
theorem exists_monoidHom_coe_eq_of_apply_eq_smul [CommGroup G] [RootableBy kˣ ℕ]
    (ρ : Representation k G V) {v : V} (hv : v ≠ 0) :
    ∃ χ : G →* kˣ, ∀ (g : G) (c : k), ρ g v = c • v → (χ g : k) = c := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  obtain ⟨χ, hχ⟩ := ρ.exists_monoidHom_eq_of_apply_eq_smul (smul_left_injective k hv)
  refine ⟨χ, fun g c hc ↦ ?_⟩
  obtain ⟨u, hu⟩ := ρ.mem_eigenSubgroup_iff_exists_smul.mpr ⟨c, hc⟩
  rw [hχ g u hu, smul_left_injective k hv (hu.symm.trans hc)]

end Field

end Representation
