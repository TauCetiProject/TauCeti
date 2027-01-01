/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.FiniteLength
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.Length.Kernel

/-!
# Finite length of a `p`-torsion representation of a finite `p`-group

Let `G` be a finite `p`-group acting linearly on a module `V` killed by `p`, over any commutative
ring. If the invariants `V^G` have finite length, then so does `V`. Nothing is assumed about the
coefficient ring or about the finiteness of `V`.

The proof is by induction on the order of `G`. A nontrivial `p`-group has a central element
`z ≠ 1`, and the group `G ⧸ ⟨z⟩` acts on the vectors fixed by `z` with the same invariants, so
these vectors form a module of finite length. They are the kernel of `ρ z - 1`, which is nilpotent
because `z` has `p`-power order and `p` kills `V`; an endomorphism whose kernel has finite length
has iterates with kernels of finite length, so `V` has finite length.

## Main results

* `Representation.isFiniteLength_of_isPGroup`: a module killed by `p` with a linear action of a
  finite `p`-group has finite length as soon as its invariants do.
-/

public section

namespace Representation

variable {k : Type*} [CommRing k]

/-- If `p` kills `V` and `z ^ p ^ n = 1`, then `ρ z - 1` is nilpotent. -/
private theorem sub_one_pow_eq_zero {G V : Type*} [Group G] [AddCommGroup V] [Module k V] {p : ℕ}
    [Fact p.Prime] (ρ : Representation k G V) (hV : ∀ v : V, p • v = 0) {z : G} {n : ℕ}
    (hz : z ^ p ^ n = 1) : (ρ z - 1) ^ p ^ n = 0 := by
  have hp : (p : Module.End k V) = 0 := LinearMap.ext fun v ↦ by
    rw [natCast_apply_eq_smul, hV, LinearMap.zero_apply]
  obtain ⟨r, hr⟩ := (Commute.one_right (ρ z - 1)).exists_add_pow_prime_pow_eq
    (Fact.out : p.Prime) n
  rwa [sub_add_cancel, ← map_pow, hz, map_one, one_pow, hp, zero_mul, zero_mul, zero_mul, add_zero,
    right_eq_add] at hr

/-- **Finite length is detected on the invariants of a finite `p`-group.** Let a finite `p`-group
`G` act linearly on a module `V` killed by `p`, over any commutative ring. If the invariants have
finite length, then `V` has finite length. -/
theorem isFiniteLength_of_isPGroup {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module k V]
    {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) (ρ : Representation k G V)
    (hV : ∀ v : V, p • v = 0) (h : IsFiniteLength k ρ.invariants) : IsFiniteLength k V := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G V with
  | _ n ih =>
  subst hn
  cases subsingleton_or_nontrivial G with
  | inl _ =>
    have htop : ρ.invariants = ⊤ := eq_top_iff.2 fun v _ g ↦ by
      rw [Subsingleton.elim g 1, map_one, one_apply_eq_self]
    exact (htop ▸ h).of_surjective (f := (⊤ : Submodule k V).subtype)
      fun v ↦ ⟨⟨v, Submodule.mem_top⟩, rfl⟩
  | inr _ =>
    have := hG.center_nontrivial
    obtain ⟨⟨z, hzc⟩, hz1⟩ := exists_ne (1 : Subgroup.center G)
    have hz : z ≠ 1 := fun h0 ↦ hz1 (Subtype.ext h0)
    let Z := Subgroup.zpowers z
    have : Z.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.2 hzc)
    have hcard : Nat.card (G ⧸ Z) < Nat.card G := by
      have : Nontrivial Z := Subgroup.nontrivial_iff_ne_bot _ |>.2 (by simpa [Z] using hz)
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup Z]
      exact lt_mul_of_one_lt_right Nat.card_pos Finite.one_lt_card
    -- The vectors fixed by `z` have finite length, by induction applied to `G ⧸ ⟨z⟩`.
    have hfix : IsFiniteLength k (invariants (ρ.comp Z.subtype)) :=
      ih _ hcard (hG.to_quotient Z) (ρ.quotientToInvariants Z) (fun v ↦ Subtype.ext (hV v))
        (h.of_injective (f := (ρ.quotientToInvariantsInvariantsEquiv Z).toLinearMap)
          (LinearEquiv.injective _)) rfl
    -- They contain the kernel of `ρ z - 1`, which is nilpotent.
    have hker : LinearMap.ker (ρ z - 1) ≤ invariants (ρ.comp Z.subtype) := fun v hv g ↦ by
      have hzv : ρ z v = v := sub_eq_zero.1 (LinearMap.mem_ker.1 hv)
      have hle : Z ≤ ρ.stabilizer v := Subgroup.zpowers_le.2 (mem_stabilizer.2 hzv)
      exact mem_stabilizer.1 (hle g.property)
    obtain ⟨n, hn⟩ := hG z
    have hlen := Module.End.length_ker_pow_le (ρ z - 1) (p ^ n)
    rw [sub_one_pow_eq_zero ρ hV hn, LinearMap.ker_zero, Module.length_top] at hlen
    have hk := Module.length_ne_top_iff.2
      (hfix.of_injective (f := Submodule.inclusion hker) (Submodule.inclusion_injective hker))
    exact Module.length_ne_top_iff.1
      (ne_top_of_le_ne_top (WithTop.mul_ne_top (ENat.natCast_ne_top _) hk) hlen)

end Representation
