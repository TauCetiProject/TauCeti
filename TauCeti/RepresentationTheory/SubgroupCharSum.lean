/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.Algebra.MonoidAlgebra.SubgroupCharSum
public import TauCeti.RepresentationTheory.AsAlgebraHom

/-!
# Character sums over a subgroup as operators

The character sum `∑_{h ∈ H} χ(h) h` of `TauCeti.subgroupCharSum` lives in the group algebra
`k[G]`, so it acts on any representation of `G` through `Representation.asAlgebraHom`.  This file
records the basic facts about that operator.

Expanding it is immediate from the definition: it acts as the `χ`-weighted sum of the operators
`ρ h` over `h ∈ H` (`TauCeti.asAlgebraHom_subgroupCharSum_apply`).  Its vanishing is the
mechanism behind every antisymmetrizer argument: if some `p ∈ H` has `χ(p⁻¹) = -1`, the sum
absorbs `p` at the cost of a sign, so its value on a vector `p` fixes is its own negative, and
doubling being injective forces that value to be zero
(`TauCeti.asAlgebraHom_subgroupCharSum_apply_eq_zero`).  Injective doubling is the hypothesis of
`Representation.asAlgebraHom_eq_zero_of_mul_single_eq_neg`, taken as an assumption rather than
read off the scalars, so no invertibility of `2` in `k` is needed.  When the element `p` is an
involution, no hypothesis on doubling is needed at all: `h ↦ h * p` pairs off the terms of the sum
with opposite signs (`TauCeti.asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two`).
Over a field, the trace of the
operator is the `χ`-twisted restricted character sum (`TauCeti.trace_asAlgebraHom_subgroupCharSum`),
and in characteristic zero for finite-dimensional `ρ`, the rescaled operator is idempotent, so its
trace vanishes if and only if the operator does
(`TauCeti.asAlgebraHom_subgroupCharSum_eq_zero_iff`).

## Main results

* `TauCeti.asAlgebraHom_subgroupCharSum_apply`: the character sum acts as `∑_{h ∈ H} χ(h) ρ(h)`;
* `TauCeti.asAlgebraHom_subgroupCharSum_apply_eq_zero`: the character sum annihilates every vector
  fixed by an element of `H` whose inverse has character `-1`;
* `TauCeti.asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two`: over any commutative
  ring, the character sum annihilates every vector fixed by an involution of `H` of character `-1`;
* `TauCeti.trace_asAlgebraHom_subgroupCharSum`: the trace of `subgroupCharSum χ H` acting on `ρ` is
  `∑ h : H, χ h * ρ.character h`;
* `TauCeti.asAlgebraHom_subgroupCharSum_eq_zero_iff`: in characteristic zero, for finite-dimensional
  `ρ`, `ρ.asAlgebraHom (subgroupCharSum χ H) = 0` iff `∑ h : H, χ h * ρ.character h = 0`.
-/

public section

namespace TauCeti

section Semiring

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (χ : G →* k) (H : Subgroup G) [Fintype H]

/-- The character sum of `χ` over `H`, acting on a representation, is the `χ`-weighted sum of the
actions of the elements of `H`. -/
theorem asAlgebraHom_subgroupCharSum_apply (ρ : Representation k G V) (v : V) :
    ρ.asAlgebraHom (subgroupCharSum χ H) v = ∑ h : H, χ (h : G) • ρ (h : G) v := by
  rw [subgroupCharSum_def, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun h _ => by
    rw [map_smul, LinearMap.smul_apply, MonoidAlgebra.of_apply,
      Representation.asAlgebraHom_single_one]

end Semiring

section Ring

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (χ : G →* k) (H : Subgroup G) [Fintype H]

/-- **A character sum annihilates whatever an element of character `-1` fixes.**  Right
multiplication by `p ∈ H` rescales the sum by `χ(p⁻¹) = -1`, so the value of the sum on a vector
fixed by `p` is its own negative; with doubling injective it vanishes. -/
theorem asAlgebraHom_subgroupCharSum_apply_eq_zero
    (h2inj : Function.Injective fun w : V => (2 : ℕ) • w) (ρ : Representation k G V) {p : G}
    (hp : p ∈ H) (hχ : χ p⁻¹ = -1) {v : V} (hfix : ρ p v = v) :
    ρ.asAlgebraHom (subgroupCharSum χ H) v = 0 :=
  Representation.asAlgebraHom_eq_zero_of_mul_single_eq_neg h2inj ρ hfix
    (by rw [subgroupCharSum_mul_single χ H ⟨p, hp⟩, hχ, neg_one_smul])

/-- **A character sum annihilates whatever an involution of character `-1` fixes**, over any
commutative ring: if `p ∈ H` has order two, `χ(p) = -1` and `p` fixes `v`, then
`∑_{h ∈ H} χ(h) h` kills `v`.  Unlike `TauCeti.asAlgebraHom_subgroupCharSum_apply_eq_zero`, no
injectivity of doubling on the representation is assumed. -/
theorem asAlgebraHom_subgroupCharSum_apply_eq_zero_of_orderOf_eq_two (ρ : Representation k G V)
    {p : G} (hp : p ∈ H) (hp2 : orderOf p = 2) (hχ : χ p = -1) {v : V} (hfix : ρ p v = v) :
    ρ.asAlgebraHom (subgroupCharSum χ H) v = 0 := by
  have hpp : p * p = 1 := by rw [← sq, ← hp2, pow_orderOf_eq_one]
  have hp1 : p ≠ 1 := fun h => by simp [h] at hp2
  rw [asAlgebraHom_subgroupCharSum_apply]
  refine Finset.sum_ninvolution (fun h => h * ⟨p, hp⟩) (fun h => ?_) (fun h _ hc => ?_)
    (fun _ => Finset.mem_univ _) (fun h => ?_)
  · rw [Subgroup.coe_mul, map_mul, map_mul, mul_apply_eq_comp, hfix, hχ, mul_neg_one,
      neg_smul, add_neg_cancel]
  · exact hp1 (congrArg Subtype.val (mul_eq_left.mp hc))
  · exact Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_assoc, hpp, mul_one])

end Ring

section Field

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (χ : G →* k) (H : Subgroup G) [Fintype H]

/-- The trace of `subgroupCharSum χ H` acting on `ρ` is `∑ h : H, χ h * ρ.character h`. -/
theorem trace_asAlgebraHom_subgroupCharSum (ρ : Representation k G V) :
    LinearMap.trace k V (ρ.asAlgebraHom (subgroupCharSum χ H)) =
      ∑ h : H, χ (h : G) * ρ.character (h : G) := by
  rw [subgroupCharSum_def, map_sum, map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_smul, map_smul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single_one,
    smul_eq_mul, Representation.character]

/-- Over a field of characteristic zero, `subgroupCharSum χ H` acts as zero on a finite-dimensional
representation `ρ` iff `∑ h : H, χ h * ρ.character h = 0`. -/
theorem asAlgebraHom_subgroupCharSum_eq_zero_iff [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) :
    ρ.asAlgebraHom (subgroupCharSum χ H) = 0 ↔
      ∑ h : H, χ (h : G) * ρ.character (h : G) = 0 := by
  have hH : (Nat.card H : k) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨fun h ↦ by rw [← trace_asAlgebraHom_subgroupCharSum, h, map_zero], fun hsum ↦ ?_⟩
  set P : Module.End k V := (Nat.card H : k)⁻¹ • ρ.asAlgebraHom (subgroupCharSum χ H)
  have hP : IsIdempotentElem P := by
    simpa only [P, map_smul] using
      (isIdempotentElem_inv_natCard_smul_subgroupCharSum χ H).map ρ.asAlgebraHom
  have htr : LinearMap.trace k V P = 0 := by
    rw [map_smul, trace_asAlgebraHom_subgroupCharSum, hsum, smul_zero]
  have hP0 : P = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hP htr
  exact (smul_eq_zero.mp hP0).resolve_left (inv_ne_zero hH)

end Field

end TauCeti
