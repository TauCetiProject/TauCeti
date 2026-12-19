/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Congruence.Subtractive

/-! # Ideals saturated for a congruence

Over a semiring `R`, an ideal `p` is *saturated* for a congruence `c : RingCon R`
(`RingCon.IsSaturated`) when it is a union of `c`-classes. Saturated ideals are those that
descend to the quotient `c.Quotient`.

* `RingCon.isSaturated_ker_iff_comap_map_eq`: for a surjective homomorphism `f`, an ideal is
  saturated for the kernel congruence of `f` exactly when it is the preimage of its image.
* `RingCon.IsSaturated.isPrime_map`: the image of a saturated prime under such an `f` is prime.
* `Ideal.isSaturated_toRingCon_iff`: an ideal is saturated for the Bourne congruence of an ideal
  `I` exactly when it contains `I` and is subtractive with respect to `I`; in particular every
  subtractive ideal containing `I` is saturated
  (`Submodule.IsSubtractive.isSaturated_toRingCon`).

## References

* J. Giansiracusa, N. Giansiracusa, *Equations of tropical varieties*, Duke Math. J. 165 (2016),
  Remark 3.3.2.
-/

public section

namespace RingCon

section Semiring

variable {R S : Type*} [Semiring R] [Semiring S]

/-- An ideal `p` is saturated for a congruence `c` when it is a union of `c`-classes: elements
related by `c` lie in `p` together or not at all. -/
def IsSaturated (c : RingCon R) (p : Ideal R) : Prop :=
  ∀ ⦃a b : R⦄, c a b → (a ∈ p ↔ b ∈ p)

/-- An ideal is saturated for `c` exactly when `c`-related elements lie in it together. -/
-- Not `@[simp]`: keep `IsSaturated` folded rather than expanding it into a universal predicate.
theorem isSaturated_iff (c : RingCon R) (p : Ideal R) :
    c.IsSaturated p ↔ ∀ ⦃a b : R⦄, c a b → (a ∈ p ↔ b ∈ p) := Iff.rfl

/-- Every ideal is saturated for the trivial congruence. -/
@[simp] theorem isSaturated_bot (p : Ideal R) : (⊥ : RingCon R).IsSaturated p := by
  intro a b h
  rw [(RingCon.coe_bot (R := R) ▸ h : a = b)]

/-- Saturation is inherited by smaller congruences. -/
theorem IsSaturated.of_le {c d : RingCon R} {p : Ideal R} (hcd : c ≤ d) (hd : d.IsSaturated p) :
    c.IsSaturated p :=
  fun _ _ h ↦ hd (hcd h)

/-- An ideal saturated for `c` contains the zero class of `c`. -/
theorem IsSaturated.zeroIdeal_le {c : RingCon R} {p : Ideal R} (hp : c.IsSaturated p) :
    c.zeroIdeal ≤ p :=
  fun _ ha ↦ (hp (c.mem_zeroIdeal.mp ha)).mpr p.zero_mem

/-- The preimage of an ideal under a homomorphism is saturated for its kernel congruence. -/
theorem isSaturated_ker_comap (f : R →+* S) (q : Ideal S) :
    (RingCon.ker f).IsSaturated (q.comap f) := by
  intro a b h
  rw [Ideal.mem_comap, Ideal.mem_comap, (RingCon.ker_apply f).mp h]

/-- For a surjective homomorphism `f`, an ideal is saturated for the kernel congruence of `f`
exactly when it is the preimage of its image. -/
theorem isSaturated_ker_iff_comap_map_eq {f : R →+* S} (hf : Function.Surjective f)
    (p : Ideal R) : (RingCon.ker f).IsSaturated p ↔ (p.map f).comap f = p := by
  refine ⟨fun hp ↦ le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map, fun h ↦ h ▸ ?_⟩
  · obtain ⟨b, hb, hba⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp (Ideal.mem_comap.mp ha)
    exact (hp ((RingCon.ker_apply f).mpr hba)).mp hb
  · exact isSaturated_ker_comap f _

/-- An ideal is saturated for `c` exactly when it is the preimage of its image in the quotient. -/
theorem isSaturated_iff_comap_map_mk'_eq (c : RingCon R) (p : Ideal R) :
    c.IsSaturated p ↔ (p.map c.mk').comap c.mk' = p := by
  conv_lhs => rw [← c.ker_mk'_eq]
  exact isSaturated_ker_iff_comap_map_eq c.mk'_surjective p

/-- The image of a prime ideal saturated for the kernel congruence of a surjective homomorphism
is prime. -/
theorem IsSaturated.isPrime_map {f : R →+* S} (hf : Function.Surjective f) {p : Ideal R}
    [hp : p.IsPrime] (hs : (RingCon.ker f).IsSaturated p) : (p.map f).IsPrime := by
  have hcm := (isSaturated_ker_iff_comap_map_eq hf p).mp hs
  refine ⟨fun htop ↦ hp.ne_top ?_, fun {x y} hxy ↦ ?_⟩
  · rw [← hcm, htop, Ideal.comap_top]
  · obtain ⟨a, rfl⟩ := hf x
    obtain ⟨b, rfl⟩ := hf y
    have hab : a * b ∈ p := hcm ▸ Ideal.mem_comap.mpr ((map_mul f a b).symm ▸ hxy)
    exact (hp.mem_or_mem hab).imp (Ideal.mem_map_of_mem f) (Ideal.mem_map_of_mem f)

end Semiring

end RingCon

section BourneIdeal

variable {R : Type*} [Semiring R]

/-- An ideal `p` is saturated for the Bourne congruence of `I` exactly when it contains `I` and is
subtractive with respect to `I`: if `a + i ∈ p` with `i ∈ I`, then `a ∈ p`. -/
theorem Ideal.isSaturated_toRingCon_iff (I : Ideal R) [I.IsTwoSided] (p : Ideal R) :
    I.toRingCon.IsSaturated p ↔ I ≤ p ∧ ∀ ⦃a i : R⦄, i ∈ I → a + i ∈ p → a ∈ p := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ (h (I.toRingCon_of_mem hi)).mpr p.zero_mem,
    fun a i hi hai ↦ (h (I.toRingCon_of_add_eq_add I.zero_mem hi (add_zero (a + i)))).mp hai⟩,
    fun ⟨hIp, hsub⟩ a b hab ↦ ?_⟩
  obtain ⟨i, hi, j, hj, h⟩ := I.toRingCon_iff.mp hab
  exact ⟨fun ha ↦ hsub hj (h ▸ p.add_mem ha (hIp hi)),
    fun hb ↦ hsub hi (h.symm ▸ p.add_mem hb (hIp hj))⟩

/-- A subtractive ideal containing `I` is saturated for the Bourne congruence of `I`. -/
theorem Submodule.IsSubtractive.isSaturated_toRingCon {I p : Ideal R} [I.IsTwoSided]
    (hp : p.IsSubtractive) (hIp : I ≤ p) : I.toRingCon.IsSaturated p :=
  (I.isSaturated_toRingCon_iff p).mpr
    ⟨hIp, fun _ _ hi hai ↦ (Submodule.isSubtractive_iff p).mp hp (hIp hi) hai⟩

end BourneIdeal
