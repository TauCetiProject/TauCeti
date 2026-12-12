/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Dual

/-!
# Virtual characters of a cyclic group that are signs off a subgroup

Let `G` be a finite cyclic group, `H` a subgroup and `φ` a virtual character of `G` over an
algebraically closed field of characteristic zero, with `φ(g⁻¹) = φ(g)` for all `g` and
`φ(g) = ±1` for every `g ∉ H`. Then there are a sign `ε` and a linear character `θ` of `G` with
`θ² = 1` such that `φ(g) = ε θ(g)` for all `g ∉ H`. This is the arithmetic step in Glauberman's
restriction formula for a cyclic acting group.

The proof takes a character `ξ` of `G` with kernel `H`
(`IsCyclic.exists_monoidHom_ker_eq`). The virtual character `D = φ (1 - ξ)` vanishes on `H`, and
at `g ∉ H` its norm contributions are those of `1 - ξ`, so `D` has norm `2`
(`TauCeti.inv_natCard_mul_sum_one_sub_mul_one_sub_inv_eq_two`) and degree `0`. Hence `D = α₁ - α₂`
for distinct linear characters `α₁, α₂`
(`TauCeti.exists_ne_and_eq_irreducibleCharacter_sub_irreducibleCharacter`). Comparing the values
at `g` and `g⁻¹` gives `α₁ α₂ = ξ` off `H`, and at a generator `a` either `α₁(a) = φ(a)` or
`α₂(a) = -φ(a)`; in the first case `θ = α₁` and `ε = 1`, in the second `θ = α₂` and `ε = -1`.

## Main results

* `TauCeti.inv_natCard_mul_sum_one_sub_mul_one_sub_inv_eq_two`: the virtual character `1 - ξ` of a
  nontrivial linear character `ξ` has norm `2`.
* `TauCeti.exists_sign_mul_monoidHom_of_forall_notMem`: a virtual character of a cyclic group that
  is a sign off a subgroup `H`, with `φ(g⁻¹) = φ(g)`, is `ε θ` off `H` for a sign `ε` and a linear
  character `θ` with `θ² = 1`.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, proof of Corollary 5, p. 1474.
-/

public section

namespace TauCeti

variable {k G : Type*} [Field k] [Group G]

/-- **The norm of `1 - ξ`.** For a nontrivial linear character `ξ` of a finite group,
`|G|⁻¹ ∑_g (1 - ξ(g)) (1 - ξ(g⁻¹)) = 2`: the two terms `ξ` and `ξ⁻¹` sum to zero over `G`. -/
theorem inv_natCard_mul_sum_one_sub_mul_one_sub_inv_eq_two [Fintype G] [CharZero k] {ξ : G →* kˣ}
    (hξ : ξ ≠ 1) :
    (Nat.card G : k)⁻¹ * ∑ g, (1 - (ξ g : k)) * (1 - (ξ g⁻¹ : k)) = 2 := by
  have hne : (Units.coeHom k).comp ξ ≠ 1 := fun h => hξ <| MonoidHom.ext fun g => Units.ext <| by
    simpa using DFunLike.congr_fun h g
  have hsum : ∑ g, (ξ g : k) = 0 := sum_hom_units_eq_zero _ hne
  have hsum' : ∑ g, (ξ g⁻¹ : k) = 0 := by
    rw [← hsum]
    exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => rfl
  have hprod (g : G) : (ξ g : k) * (ξ g⁻¹ : k) = 1 := by
    rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
  have hG : (Nat.card G : k) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hexp (g : G) : (1 - (ξ g : k)) * (1 - (ξ g⁻¹ : k)) = 2 - ξ g - ξ g⁻¹ := by
    linear_combination hprod g
  simp_rw [hexp, Finset.sum_sub_distrib, hsum, hsum', Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, sub_zero]
  field_simp

/-- At a point where `ε = ±1`, `x ≠ 1` and the linear-character values `u, v` satisfy
`ε (1 - x) = u - v` and `ε (1 - x⁻¹) = u⁻¹ - v⁻¹`, we have `u v = x`. -/
private theorem mul_eq_of_sub_eq {e x u v : k} (he : e * e = 1) (hx : x ≠ 1) (hx0 : x ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0) (h₁ : e * (1 - x) = u - v) (h₂ : e * (1 - x⁻¹) = u⁻¹ - v⁻¹) :
    u * v = x := by
  have he0 : e ≠ 0 := left_ne_zero_of_mul_eq_one he
  field_simp at h₂
  have key : e * (x - 1) * (u * v - x) = 0 := by linear_combination h₂ + x * h₁
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h (mul_ne_zero he0 (sub_ne_zero.2 hx))
  · exact sub_eq_zero.1 h

/-- A linear character of a cyclic group whose square is trivial at a generator squares to the
trivial character. -/
private theorem sq_eq_one_of_apply_mul_self {θ : G →* kˣ} {a : G}
    (ha : ∀ g, g ∈ Subgroup.zpowers a) (hθ : (θ a : k) * θ a = 1) : θ ^ 2 = 1 := by
  have hθ' : θ a ^ 2 = 1 := Units.ext (by simpa [sq] using hθ)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (ha g)
  rw [MonoidHom.pow_apply, map_zpow, MonoidHom.one_apply, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, zpow_natCast, hθ', one_zpow]

variable [IsAlgClosed k] [CharZero k]

/-- **The norm-`2` step.** If `ξ` is a nontrivial linear character with kernel `H` and `φ` is a
virtual character with `φ(g⁻¹) = φ(g)` and `φ(g)² = 1` off `H`, then `φ (1 - ξ)` vanishes on `H`
and has the norm `2` of `1 - ξ`, so it is a difference `α - β` of linear characters. -/
private theorem exists_monoidHom_sub_eq_mul_one_sub [Finite G] [IsMulCommutative G]
    {H : Subgroup G} {φ : G → k} (hφ : φ ∈ virtualCharacters k G)
    (hinv : ∀ g, φ g⁻¹ = φ g) {ξ : G →* kˣ} (hξ1 : ∀ g, (ξ g : k) = 1 ↔ g ∈ H) (hξne : ξ ≠ 1)
    (hsq : ∀ g ∉ H, φ g * φ g = 1) :
    ∃ α β : G →* kˣ, ∀ g, φ g * (1 - ξ g) = α g - β g := by
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Invertible (Nat.card G : k) := invertibleOfNonzero (Nat.cast_ne_zero.2 Nat.card_pos.ne')
  have hD : φ * (1 - fun g => (ξ g : k)) ∈ virtualCharacters k G :=
    mul_mem_virtualCharacters hφ (sub_mem one_mem_virtualCharacters
      (irreducibleCharacters_subset_virtualCharacters ξ.coe_mem_irreducibleCharacters))
  let D : ClassFunction k G := ⟨_, virtualCharacters_le_classFunction hD⟩
  have hterm (g : G) : φ g * (1 - ξ g) * (φ g⁻¹ * (1 - ξ g⁻¹)) = (1 - ξ g) * (1 - ξ g⁻¹) := by
    by_cases hg : g ∈ H
    · rw [(hξ1 g).2 hg]
      ring
    · rw [hinv]
      linear_combination (1 - (ξ g : k)) * (1 - (ξ g⁻¹ : k)) * hsq g hg
  have hnorm : ClassFunction.characterPairing D D = 2 := by
    rw [ClassFunction.characterPairing_apply, ← inv_natCard_mul_sum_one_sub_mul_one_sub_inv_eq_two
      hξne]
    simp only [D, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, hterm]
  obtain ⟨p, q, -, hpq⟩ := exists_ne_and_eq_irreducibleCharacter_sub_irreducibleCharacter hD hnorm
    (by simp [D])
  obtain ⟨α, hα⟩ := exists_monoidHom_eq_of_mem_irreducibleCharacters_of_isMulCommutative
    (irreducibleCharacter_mem k p)
  obtain ⟨β, hβ⟩ := exists_monoidHom_eq_of_mem_irreducibleCharacters_of_isMulCommutative
    (irreducibleCharacter_mem k q)
  exact ⟨α, β, fun g => by simpa [D, hα, hβ] using congrFun hpq g⟩

/-- **A virtual character of a cyclic group that is a sign off a subgroup** (Glauberman 1968,
proof of Corollary 5, p. 1474). Let `G` be finite cyclic, `H` a subgroup and `φ` a virtual
character with `φ(g⁻¹) = φ(g)` for all `g` and `φ(g) = ±1` for `g ∉ H`. Then there are a sign `ε`
and a linear character `θ` with `θ² = 1` such that `φ(g) = ε θ(g)` for every `g ∉ H`. -/
theorem exists_sign_mul_monoidHom_of_forall_notMem [Finite G] [IsCyclic G] (H : Subgroup G)
    {φ : G → k}
    (hφ : φ ∈ virtualCharacters k G) (hinv : ∀ g, φ g⁻¹ = φ g)
    (hsign : ∀ g ∉ H, φ g = 1 ∨ φ g = -1) :
    ∃ (ε : ℤˣ) (θ : G →* kˣ), θ ^ 2 = 1 ∧ ∀ g ∉ H, φ g = ((ε : ℤ) : k) * θ g := by
  by_cases hH : H = ⊤
  · exact ⟨1, 1, one_pow (M := G →* kˣ) 2, fun g hg => absurd (hH ▸ Subgroup.mem_top g) hg⟩
  have hsq (g) (hg : g ∉ H) : φ g * φ g = 1 := by
    rcases hsign g hg with h | h <;> simp [h]
  -- A character `ξ` with kernel `H`.
  have : NeZero (H.index : k) := ⟨Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨ξ, hξ⟩ := IsCyclic.exists_monoidHom_ker_eq (M := k) H
  have hξ1 (g : G) : (ξ g : k) = 1 ↔ g ∈ H := by
    rw [← hξ, MonoidHom.mem_ker, Units.val_eq_one]
  have hξne : ξ ≠ 1 := fun h => hH <| eq_top_iff.2 fun g _ => (hξ1 g).1 (by simp [h])
  obtain ⟨α, β, hval⟩ := exists_monoidHom_sub_eq_mul_one_sub hφ hinv hξ1 hξne hsq
  -- Off `H`, comparing `g` and `g⁻¹` gives `α(g) β(g) = ξ(g)`.
  have hαβ (g) (hg : g ∉ H) : (α g : k) * β g = ξ g := by
    refine mul_eq_of_sub_eq (hsq g hg) (fun h => hg ((hξ1 g).1 h)) (Units.ne_zero _)
      (Units.ne_zero _) (Units.ne_zero _) (hval g) ?_
    simpa [hinv, map_inv] using hval g⁻¹
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := G)
  have haH : a ∉ H := fun h => hH (eq_top_iff.2 fun g _ => (Subgroup.zpowers_le.2 h) (ha g))
  -- At the generator, `(α(a) - φ(a)) (α(a) + φ(a) ξ(a)) = 0`.
  have hfac : ((α a : k) - φ a) * (α a + φ a * ξ a) = 0 := by
    linear_combination (-(α a : k)) * hval a + hαβ a haH - (ξ a : k) * hsq a haH
  have hx (g) (hg : g ∉ H) : (1 : k) - ξ g ≠ 0 := sub_ne_zero.2 (Ne.symm fun h => hg ((hξ1 g).1 h))
  rcases mul_eq_zero.1 hfac with h | h
  · -- `θ = α`, `ε = 1`.
    have hθ := sq_eq_one_of_apply_mul_self ha (by rw [sub_eq_zero.1 h, hsq a haH])
    refine ⟨1, α, hθ, fun g hg => ?_⟩
    have hαg : (α g : k) * α g = 1 := by simpa [sq] using congrArg (fun θ => (θ g : k)) hθ
    rw [Units.val_one, Int.cast_one, one_mul]
    refine mul_right_cancel₀ (hx g hg) ?_
    linear_combination hval g - (α g : k) * hαβ g hg + (β g : k) * hαg
  · -- `θ = β`, `ε = -1`.
    have h₁ : (ξ a : k) * (1 + φ a * β a) = 0 := by
      linear_combination -hαβ a haH + (β a : k) * h
    have h₂ : (β a : k) = -φ a := by
      linear_combination φ a * (mul_eq_zero.1 h₁).resolve_left (Units.ne_zero _) -
        (β a : k) * hsq a haH
    have hθ := sq_eq_one_of_apply_mul_self ha (by rw [h₂, neg_mul_neg, hsq a haH])
    refine ⟨-1, β, hθ, fun g hg => ?_⟩
    have hβg : (β g : k) * β g = 1 := by simpa [sq] using congrArg (fun θ => (θ g : k)) hθ
    rw [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    refine mul_right_cancel₀ (hx g hg) ?_
    linear_combination hval g - (α g : k) * hβg + (β g : k) * hαβ g hg

end TauCeti
