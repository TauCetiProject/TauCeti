/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RepresentationTheory.RepresentationRing.Induction
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.GreenRing
import TauCeti.RingTheory.Ideal.Quotient.Finite

/-!
# The augmentation ideal of the representation ring

Let `R(G)` be the representation ring of `G` over a field `k`. The **augmentation ideal** `I_G` is
the kernel of the virtual dimension `R(G) →+* ℤ`, and `R(G) = ℤ ⊕ I_G` as an abelian group. For a
finite group this file compares the powers of `I_G` with its multiples:

`|G| · I_G ⊆ I_G ^ 2`.

Indeed `x · [k[G]] = dim(x) [k[G]]` for every virtual representation `x`, by the projection formula
for the trivial subgroup (`TauCeti.repRingInd_bot_one_mul`). So `|G| - [k[G]]` is an element of
`I_G`, and if `dim x = 0` then `|G| x = (|G| - [k[G]]) x`.

If `|G|` is invertible in `k`, then `R(G)` is a finitely generated abelian group, and it follows
that the quotients `I_G / I_G ^ n` are finite. This is the reason why the completion of `I_G` is
compact, although `R(G)` and its completion, which surject onto `ℤ`, are not.

## Main definitions

* `TauCeti.repRingAugmentationIdeal k G`: the kernel of the virtual dimension on `R(G)`.

## Main results

* `TauCeti.comap_repRingRes_repRingAugmentationIdeal`: restriction pulls the augmentation ideal back
  to the augmentation ideal.
* `TauCeti.natCard_mul_mem_repRingAugmentationIdeal_sq`: `|G| · I_G ⊆ I_G ^ 2`.
* `TauCeti.finite_cotangent_repRingAugmentationIdeal`: `I_G / I_G ^ 2` is finite if `|G|` is
  invertible in `k`.
* `TauCeti.finite_map_mk_repRingAugmentationIdeal_pow`: `I_G / I_G ^ n` is finite if `|G|` is
  invertible in `k`.

## References

* M. F. Atiyah, *Characters and cohomology of finite groups*, Publ. Math. IHÉS 9 (1961), 23–64.
* M. F. Atiyah, G. B. Segal, *Equivariant K-theory and completion*, J. Differential Geom. 3 (1969),
  1–18.
-/

public section

namespace TauCeti

universe u v v'

section Monoid

variable (k : Type u) (G : Type v) {H : Type v'} [Field k] [Monoid G] [Monoid H]

/-- **The augmentation ideal** `I_G` of the representation ring: the virtual representations of
dimension zero. -/
noncomputable def repRingAugmentationIdeal : Ideal (repRing k G) :=
  RingHom.ker (repRingFinrank k G)

/-- The augmentation ideal is the kernel of the virtual dimension. -/
theorem repRingAugmentationIdeal_def :
    repRingAugmentationIdeal k G = RingHom.ker (repRingFinrank k G) :=
  (rfl)

variable {k G}

/-- A virtual representation is in the augmentation ideal if and only if its dimension is zero. -/
@[simp]
theorem mem_repRingAugmentationIdeal_iff {x : repRing k G} :
    x ∈ repRingAugmentationIdeal k G ↔ repRingFinrank k G x = 0 := by
  rw [repRingAugmentationIdeal_def, RingHom.mem_ker]

/-- Restriction preserves dimensions, so it pulls the augmentation ideal back to the augmentation
ideal. -/
@[simp]
theorem comap_repRingRes_repRingAugmentationIdeal (φ : G →* H) :
    (repRingAugmentationIdeal k G).comap (repRingRes k φ) = repRingAugmentationIdeal k H := by
  ext x
  simp

/-- Restriction along an isomorphism carries the augmentation ideal onto the augmentation ideal. -/
@[simp]
theorem map_repRingResEquiv_repRingAugmentationIdeal (e : G ≃* H) :
    (repRingAugmentationIdeal k H).map (repRingResEquiv (k := k) e) =
      repRingAugmentationIdeal k G := by
  rw [Ideal.map_comap_of_equiv]
  ext x
  simp

/-- The augmentation ideal of a trivial group is zero. -/
@[simp]
theorem repRingAugmentationIdeal_eq_bot [Subsingleton G] : repRingAugmentationIdeal k G = ⊥ := by
  rw [repRingAugmentationIdeal_def]
  exact (RingHom.injective_iff_ker_eq_bot _).1 repRingFinrank_bijective.injective

end Monoid

section Group

variable {k : Type u} {G : Type v} [Field k] [Group G]

/-- **The order of the group multiplies the augmentation ideal into its square.** For an infinite
group the statement is trivial, since then `Nat.card G = 0`. -/
theorem natCard_mul_mem_repRingAugmentationIdeal_sq {x : repRing k G}
    (hx : x ∈ repRingAugmentationIdeal k G) :
    (Nat.card G : repRing k G) * x ∈ repRingAugmentationIdeal k G ^ 2 := by
  obtain _ | _ := finite_or_infinite G
  swap
  · simp
  -- The projection formula needs `G` in the universe of `k`.
  let e : G ≃* Shrink.{u} G := Shrink.mulEquiv.symm
  have : Finite (Shrink.{u} G) := .of_equiv _ e.toEquiv
  obtain ⟨y, rfl⟩ := (repRingResEquiv (k := k) e).surjective x
  have hy : repRingFinrank k _ y = 0 := by simpa using hx
  have hρ : (Nat.card (Shrink.{u} G) : repRing k (Shrink.{u} G)) - repRingInd k ⊥ 1 ∈
      repRingAugmentationIdeal k (Shrink.{u} G) := by simp
  have h : (Nat.card G : repRing k (Shrink.{u} G)) * y ∈
      repRingAugmentationIdeal k (Shrink.{u} G) ^ 2 := by
    have := Ideal.mul_mem_mul hρ (mem_repRingAugmentationIdeal_iff.2 hy)
    rwa [sub_mul, repRingInd_bot_one_mul, hy, zero_smul, sub_zero, ← sq,
      ← Nat.card_congr e.toEquiv] at this
  have := Ideal.mem_map_of_mem (repRingResEquiv (k := k) e : _ →+* repRing k G) h
  rwa [Ideal.map_pow, map_repRingResEquiv_repRingAugmentationIdeal, map_mul, map_natCast] at this

variable (k G) [NeZero (Nat.card G : k)]

/-- The augmentation ideal of a finite group whose order is invertible in `k` is finitely
generated. -/
theorem fg_repRingAugmentationIdeal : (repRingAugmentationIdeal k G).FG :=
  have := IsNoetherianRing.of_finite ℤ (repRing k G)
  IsNoetherian.noetherian _

/-- **The quotient `I_G / I_G ^ 2` is finite** for a finite group whose order is invertible in `k`: it
is a finitely generated abelian group killed by `|G|`. -/
instance finite_cotangent_repRingAugmentationIdeal :
    Finite (repRingAugmentationIdeal k G).Cotangent := by
  have : Module.Finite ℤ (repRingAugmentationIdeal k G) :=
    (Submodule.finite_iff_fg_restrictScalars _).2 (IsNoetherian.noetherian _)
  have := Module.Finite.of_surjective
    ((repRingAugmentationIdeal k G).toCotangent.restrictScalars ℤ)
    (repRingAugmentationIdeal k G).toCotangent_surjective
  have hG : Nat.card G ≠ 0 := fun h ↦ NeZero.ne (Nat.card G : k) (by rw [h, Nat.cast_zero])
  refine Module.finite_of_fg_torsion _ fun {y} ↦ ?_
  obtain ⟨x, rfl⟩ := (repRingAugmentationIdeal k G).toCotangent_surjective y
  refine ⟨⟨Nat.card G, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hG)⟩, ?_⟩
  rw [Submonoid.mk_smul, ← map_zsmul, Ideal.toCotangent_eq_zero]
  simpa using natCard_mul_mem_repRingAugmentationIdeal_sq x.property

/-- **The quotients `I_G / I_G ^ n` are finite** for a finite group whose order is invertible in
`k`. Here `I_G / I_G ^ n` is the image of `I_G` in `R(G) / I_G ^ n`. -/
instance finite_map_mk_repRingAugmentationIdeal_pow (n : ℕ) :
    Finite ((repRingAugmentationIdeal k G).map
      (Ideal.Quotient.mk (repRingAugmentationIdeal k G ^ n))) :=
  Ideal.finite_map_mk_pow _ n

end Group

end TauCeti
