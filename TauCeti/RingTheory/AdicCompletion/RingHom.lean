/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic

import Mathlib.LinearAlgebra.SModEq.Pow
import TauCeti.RingTheory.Ideal.Maps

/-!
# Ring homomorphisms into adically separated rings

Let `ι : R →+* B` be a ring homomorphism whose image is dense for the `I`-adic topology of `B`:
every element of `B` is congruent, modulo every power of `I`, to an element of the image of `ι`.
Two ring homomorphisms `g h : B →+* T` into a `J`-adically Hausdorff ring which carry `I` into `J`
are equal as soon as they agree on the image of `ι`
(`IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow`): their values at any element differ by an
element of every power of `J`.

The typical application is to local homomorphisms out of a local ring `B` into a Noetherian local
ring `T`, with `I` and `J` the maximal ideals: a local homomorphism carries the maximal ideal into
the maximal ideal (`IsLocalRing.maximalIdeal_comap`), and by Krull's intersection theorem a
Noetherian local ring is Hausdorff for its maximal ideal. For instance, the germs of holomorphic
functions at a point of `ℂⁿ` agree with polynomials to every finite order, so a local homomorphism
out of this ring of germs into a Noetherian local ring is determined by its values on polynomials.

If instead every element of `B` is a `q`-th power modulo an element `ϖ`, and `q ∈ J`, then two ring
homomorphisms `B →+* T` with the same value in `J` at `ϖ` are equal as soon as they agree modulo `J`
(`IsHausdorff.ringHom_ext_of_forall_exists_pow_add_mul`), since raising to the `q`-th power improves
congruences modulo powers of `J`. This applies to lifts `B` of perfect rings of characteristic `p`,
such as rings of Witt vectors. For the same reason, two multiplicative maps into `T` from a monoid
in which every element is a `q`-th power are equal as soon as they agree modulo `J`
(`IsHausdorff.monoidHom_ext_of_surjective_pow`), so Teichmüller representatives are unique.
-/

public section

/-- **Ring homomorphisms are determined on an adically dense subring.** Let `ι : R →+* B` have
`I`-adically dense image, in the sense that every element of `B` is congruent to an element of the
image of `ι` modulo every power of `I`. Two ring homomorphisms from `B` into a `J`-adically
Hausdorff ring which carry `I` into `J` and agree on the image of `ι` are equal. -/
theorem IsHausdorff.ringHom_ext_of_forall_exists_sub_mem_pow {R B T : Type*} [Semiring R]
    [Ring B] [CommRing T] {I : Ideal B} {J : Ideal T} [IsHausdorff J T] {ι : R →+* B}
    (hι : ∀ (n : ℕ) (b : B), ∃ r : R, b - ι r ∈ I ^ n) {g h : B →+* T} (hg : I ≤ J.comap g)
    (hh : I ≤ J.comap h) (H : g.comp ι = h.comp ι) : g = h :=
  RingHom.coe_inj <| IsHausdorff.funext' J fun n b ↦ by
    obtain ⟨r, hr⟩ := hι n b
    have hdiff : g b - h b = g (b - ι r) - h (b - ι r) := by
      rw [map_sub, map_sub, ← RingHom.comp_apply g, ← RingHom.comp_apply h, H,
        sub_sub_sub_cancel_right]
    rw [Ideal.Quotient.eq, hdiff]
    exact sub_mem (Ideal.map_mem_pow_of_le_comap g hg hr) (Ideal.map_mem_pow_of_le_comap h hh hr)

/-- **Ring homomorphisms are determined by their reductions when `q`-th powers are residually
surjective.** Let every element of `B` be a `q`-th power modulo `ϖ`, and let `T` be `J`-adically
Hausdorff with `q ∈ J`. Two ring homomorphisms `B →+* T` which send `ϖ` to the same element of `J`
and agree modulo `J` are equal. -/
theorem IsHausdorff.ringHom_ext_of_forall_exists_pow_add_mul {B T : Type*} [CommRing B]
    [CommRing T] {J : Ideal T} [IsHausdorff J T] {q : ℕ} (hq : (q : T) ∈ J) {ϖ : B}
    (hB : ∀ b, ∃ c d, b = c ^ q + ϖ * d) {g h : B →+* T} (hg : g ϖ ∈ J) (hϖ : g ϖ = h ϖ)
    (H : (Ideal.Quotient.mk J).comp g = (Ideal.Quotient.mk J).comp h) : g = h := by
  have key (m : ℕ) (b : B) : g b ≡ h b [SMOD J ^ (m + 1)] := by
    induction m generalizing b with
    | zero => simpa [SModEq.idealQuotientMk] using RingHom.congr_fun H b
    | succ m ih =>
      obtain ⟨c, d, rfl⟩ := hB b
      rw [map_add, map_add, map_pow, map_pow, map_mul, map_mul, ← hϖ]
      refine ((ih c).pow_add_one hq m.succ_ne_zero).add ?_
      rw [SModEq.sub_mem, ← mul_sub, pow_succ']
      exact Ideal.mul_mem_mul hg (SModEq.sub_mem.1 (ih d))
  exact RingHom.coe_inj <| IsHausdorff.funext' J fun m b ↦
    SModEq.idealQuotientMk.1 ((key m b).mono (Ideal.pow_le_pow_right m.le_succ))

/-- **Multiplicative maps out of a perfect monoid are determined by their reductions.** Let every
element of `M` be a `q`-th power, and let `T` be `J`-adically Hausdorff with `q ∈ J`. Two
multiplicative maps `M →* T` which agree modulo `J` are equal. -/
theorem IsHausdorff.monoidHom_ext_of_surjective_pow {M T : Type*} [Monoid M] [CommRing T]
    {J : Ideal T} [IsHausdorff J T] {q : ℕ} (hq : (q : T) ∈ J)
    (hM : Function.Surjective fun m : M ↦ m ^ q) {f g : M →* T}
    (H : ∀ m, Ideal.Quotient.mk J (f m) = Ideal.Quotient.mk J (g m)) : f = g := by
  refine DFunLike.coe_injective <| IsHausdorff.funext' J fun n m ↦ ?_
  -- Both values are the `q ^ n`-th powers of elements which agree modulo `J`.
  obtain ⟨m, rfl⟩ := hM.iterate n m
  simp only [pow_iterate, map_pow]
  exact SModEq.idealQuotientMk.1 <|
    ((SModEq.idealQuotientMk.2 (H m)).pow_pow_add_one hq n).mono (Ideal.pow_le_pow_right n.le_succ)
