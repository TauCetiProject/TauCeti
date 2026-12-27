/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.Algebra.Order.Archimedean

/-!
# The joint kernel of the continuous real characters of a topological group

For a topological group `H`, the group `⁰H` (`TauCeti.positiveCharacterKernel H`) consists of the
elements at which every continuous homomorphism `H → (ℝ, +)` vanishes. Through `log`, these
homomorphisms are the continuous homomorphisms `H → (ℝ_{>0}, ·)`, the *positive characters* of `H`,
so `⁰H` is their joint kernel. The homomorphisms are written multiplicatively, as
`H →ₜ* Multiplicative ℝ`.

For a real reductive group `H`, the group `⁰H` is the factor complementary to the split component.
For example, for `H = GL n ℝ` with `n ≥ 1` it is `{g | |det g| = 1}`, for `H = ℝˣ` it is
`{±1}`, and for compact `H` it is all of `H`.

## Main definitions

* `TauCeti.positiveCharacterKernel H`: the subgroup `⁰H`.

## Main results

* `TauCeti.mem_positiveCharacterKernel`: `g ∈ ⁰H` iff `χ g = 1` for every continuous
  `χ : H →ₜ* Multiplicative ℝ`.
* `TauCeti.isClosed_positiveCharacterKernel`, and `⁰H` is normal.
* `TauCeti.commutator_le_positiveCharacterKernel`: `⁰H` contains every commutator.
* `TauCeti.le_positiveCharacterKernel_of_isCompact`: `⁰H` contains every compact subgroup, since a
  compact subgroup of `ℝ` is trivial.

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics 140,
  Birkhäuser, 2002, Ch. VII §2.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988, Ch. 2 §2.2.
-/

public section

namespace TauCeti

variable (H : Type*) [Group H] [TopologicalSpace H]

/-- The **positive character kernel** `⁰H` of a topological group `H`: the elements at which every
continuous homomorphism `H → (ℝ, +)`, written `H →ₜ* Multiplicative ℝ`, vanishes. -/
def positiveCharacterKernel : Subgroup H :=
  ⨅ χ : H →ₜ* Multiplicative ℝ, (χ : H →* Multiplicative ℝ).ker

variable {H}

theorem mem_positiveCharacterKernel {g : H} :
    g ∈ positiveCharacterKernel H ↔ ∀ χ : H →ₜ* Multiplicative ℝ, χ g = 1 := by
  simp [positiveCharacterKernel, Subgroup.mem_iInf]

theorem toAdd_apply_eq_zero_of_mem_positiveCharacterKernel {g : H}
    (hg : g ∈ positiveCharacterKernel H) (χ : H →ₜ* Multiplicative ℝ) :
    Multiplicative.toAdd (χ g) = 0 :=
  toAdd_eq_zero.2 (mem_positiveCharacterKernel.1 hg χ)

instance normal_positiveCharacterKernel : (positiveCharacterKernel H).Normal :=
  Subgroup.normal_iInf_normal fun _ ↦ MonoidHom.normal_ker _

theorem isClosed_positiveCharacterKernel : IsClosed (positiveCharacterKernel H : Set H) := by
  simp only [positiveCharacterKernel, Subgroup.coe_iInf, MonoidHom.coe_ker]
  exact isClosed_iInter fun χ ↦ isClosed_singleton.preimage χ.continuous

/-- Every commutator lies in `⁰H`, as `ℝ` is commutative. -/
theorem commutator_le_positiveCharacterKernel : commutator H ≤ positiveCharacterKernel H :=
  le_iInf fun _ ↦ Group.Abelianization.commutator_le_ker _

/-- Every compact subgroup of `H` lies in `⁰H`: its image under a continuous homomorphism to `ℝ` is
a compact subgroup, hence trivial (`AddSubgroup.eq_bot_of_isCompact`). -/
theorem le_positiveCharacterKernel_of_isCompact {K : Subgroup H} (hK : IsCompact (K : Set H)) :
    K ≤ positiveCharacterKernel H := by
  intro k hk
  refine mem_positiveCharacterKernel.2 fun χ ↦ toAdd_eq_zero.1 ?_
  have hH : IsCompact
      (Subgroup.toAddSubgroup' (K.map (χ : H →* Multiplicative ℝ)) : Set ℝ) := by
    have h : (Subgroup.toAddSubgroup' (K.map (χ : H →* Multiplicative ℝ)) : Set ℝ) =
        Multiplicative.toAdd '' (χ '' K) := by
      ext a
      simp
    rw [h]
    exact (hK.image χ.continuous).image continuous_toAdd
  have hmem := (Subgroup.mem_toAddSubgroup' _ (Multiplicative.toAdd (χ k))).mpr
    (Subgroup.mem_map_of_mem (χ : H →* Multiplicative ℝ) hk)
  rwa [AddSubgroup.eq_bot_of_isCompact hH, AddSubgroup.mem_bot] at hmem

end TauCeti
