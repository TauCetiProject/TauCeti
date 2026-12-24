/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Topology
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# The pro-`p` Iwahori subgroup is pro-`p`

Let `R` be a commutative ring with the `I`-adic topology, for an ideal `I` such that `R ⧸ I` has
prime characteristic `p`. The matrices in `GL_m(R)` which are upper unitriangular modulo `I` form a
pro-`p` group (`TauCeti.isProP_upperUnitriangularCongruenceSubgroup`), because the `pⁿ`-th powers of
each of them tend to `1`.

For a local ring `R` with maximal ideal `𝔪` and residue field of characteristic `p`, such as the
ring of integers of a nonarchimedean local field, the case `I = 𝔪` justifies the name of the pro-`p`
Iwahori subgroup `TauCeti.iwahoriOne m R` (`TauCeti.isProP_iwahoriOne`). When this group is compact,
as it is for the ring of integers of a nonarchimedean local field, every nonzero smooth
representation of it in characteristic `p` therefore has a nonzero invariant vector
(`Representation.invariants_ne_bot_of_isProP`).

## Main results

* `TauCeti.isProP_upperUnitriangularCongruenceSubgroup`: the matrices which are upper unitriangular
  modulo an ideal of definition `I`, with `R ⧸ I` of characteristic `p`, form a pro-`p` group.
* `TauCeti.isProP_iwahoriOne`: the pro-`p` Iwahori subgroup is pro-`p`.

That the pro-`p` Iwahori subgroup is open is `TauCeti.isOpen_iwahoriOne`, in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori`.
-/

public section

open Filter IsLocalRing Matrix Topology

namespace TauCeti

variable {R : Type*} [CommRing R] [TopologicalSpace R] {m : Type*} [Fintype m] [LinearOrder m]

/-- **The matrices which are upper unitriangular modulo `I` form a pro-`p` group**, when `R` has the
`I`-adic topology and `R ⧸ I` has prime characteristic `p`. -/
theorem isProP_upperUnitriangularCongruenceSubgroup {I : Ideal R} (hI : IsAdic I) (p : ℕ)
    [Fact p.Prime] [CharP (R ⧸ I) p] : IsProP p (upperUnitriangularCongruenceSubgroup m I) := by
  have : IsTopologicalRing R := hI ▸ I.nonarchimedean.toIsTopologicalRing
  have hp : (p : R) ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, CharP.cast_eq_zero]
  refine isProP_of_tendsto_pow_pow fun g ↦ ?_
  -- Some `p ^ a`-th power of `g` is congruent to `1` modulo `I`, since the upper unitriangular
  -- matrices over `R ⧸ I` form a `p`-group.
  obtain ⟨a, ha⟩ : ∃ a, (g : GL m R) ^ p ^ a ∈
      (GeneralLinearGroup.map (n := m) (Ideal.Quotient.mk I)).ker := by
    obtain ⟨a, ha⟩ := isPGroup_map_upperUnitriangularCongruenceSubgroup
      (I := I) (p := p) (m := m) ⟨_, Subgroup.mem_map_of_mem _ g.property⟩
    exact ⟨a, by rw [MonoidHom.mem_ker, map_pow]; exact congrArg Subtype.val ha⟩
  rw [tendsto_subtype_rng]
  refine (GeneralLinear.hasBasis_nhds_one_ker_map_quotientMk m
    hI.hasBasis_nhds_zero).tendsto_right_iff.mpr fun n _ ↦ ?_
  -- Its further `p ^ b`-th powers are congruent to `1` modulo `I ^ (b + 1)`.
  filter_upwards [eventually_ge_atTop (a + n)] with N hN
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hN
  rw [Subgroup.coe_pow, add_assoc, pow_add, pow_mul]
  exact GeneralLinearGroup.ker_map_quotientMk_mono (Ideal.pow_le_pow_right (by omega))
    (GeneralLinearGroup.pow_pow_mem_ker_map_quotientMk_pow_succ hp ha (n + b))

/-- **The pro-`p` Iwahori subgroup is pro-`p`.** Let `R` be a local ring with residue field of
characteristic `p`, carrying the topology of its maximal ideal `𝔪`. Then the group of invertible
matrices over `R` which are upper unitriangular modulo `𝔪` is a pro-`p` group. -/
theorem isProP_iwahoriOne [IsLocalRing R] (hR : IsAdic (maximalIdeal R)) (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField R) p] : IsProP p (iwahoriOne m R) :=
  -- `ResidueField R` is `R ⧸ maximalIdeal R` by definition.
  have : CharP (R ⧸ maximalIdeal R) p := inferInstanceAs (CharP (ResidueField R) p)
  isProP_upperUnitriangularCongruenceSubgroup hR p

end TauCeti
