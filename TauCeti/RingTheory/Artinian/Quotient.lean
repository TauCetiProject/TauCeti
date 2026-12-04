/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Artinian quotients by powers and radicals of an ideal

Let `I` be a finitely generated ideal of a commutative ring `A` such that `A ⧸ I` is an Artinian
ring. Then so is `A ⧸ I ^ n` for every `n` (`Ideal.isArtinianRing_quotient_pow_of_fg`), as each
layer `I ^ k ⧸ I ^ (k + 1)` is a finite module over `A ⧸ I`. Over a noetherian ring this is an
instance (`Ideal.isArtinianRing_quotient_pow`); with `TauCeti.isFiniteLength_of_isTorsionBySet`, a
finitely generated module killed by a power of `I` then has finite length. A quotient by a maximal
ideal is a field, hence Artinian (`Ideal.isArtinianRing_quotient_of_isMaximal`), which covers the
powers of the maximal ideal of a noetherian local ring.

A noetherian ring is Artinian exactly when it has Krull dimension zero. So, if `A ⧸ I` and `A ⧸ J`
are noetherian, whether they are Artinian depends only on the radicals of `I` and `J`
(`Ideal.isArtinianRing_quotient_iff_of_radical_eq`).

## Main results

* `Ideal.isArtinianRing_quotient_pow_of_fg`: if `I` is finitely generated and `A ⧸ I` is Artinian,
  then so is `A ⧸ I ^ n`.
* `Ideal.isArtinianRing_quotient_iff_of_radical_eq`: for noetherian quotients, whether the
  quotient by an ideal is Artinian depends only on the radical of the ideal.

## Main instances

* `Ideal.isArtinianRing_quotient_of_isMaximal`: the quotient by a maximal ideal is Artinian.
* `Ideal.isArtinianRing_quotient_pow`: over a noetherian ring, if `A ⧸ I` is Artinian, then so is
  `A ⧸ I ^ n`.

## References

* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Theorem 8.5.
-/

public section

namespace Ideal

variable {A : Type*} [CommRing A]

/-- The quotient by a maximal ideal is a field, hence an Artinian ring. -/
instance isArtinianRing_quotient_of_isMaximal (I : Ideal A) [I.IsMaximal] :
    IsArtinianRing (A ⧸ I) :=
  let _ := Quotient.field I
  inferInstance

/-- If `I` is finitely generated and `A ⧸ I` is an Artinian ring, then so is `A ⧸ I ^ n` for every
`n`: each layer `I ^ k ⧸ I ^ (k + 1)` is a finite module killed by `I`, hence of finite length
(`TauCeti.isFiniteLength_of_isTorsionBySet`). -/
theorem isArtinianRing_quotient_pow_of_fg {I : Ideal A} (hI : I.FG) [IsArtinianRing (A ⧸ I)]
    (n : ℕ) : IsArtinianRing (A ⧸ I ^ n) := by
  suffices IsArtinian A (A ⧸ I ^ n) from isArtinian_of_tower A this
  induction n with
  | zero =>
    rw [pow_zero, one_eq_top]
    infer_instance
  | succ n ih =>
    -- The image of `I ^ n` in `A ⧸ I ^ (n + 1)` is finite and killed by `I`, and the quotient by
    -- it is `A ⧸ I ^ n`.
    have hS : Module.IsTorsionBySet A (Submodule.map (I ^ (n + 1)).mkQ (I ^ n)) I := fun x a ↦ by
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp x.property
      ext
      rw [Submodule.coe_smul, Submodule.coe_zero, ← hyx, ← map_smul, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero, smul_eq_mul, pow_succ']
      exact mul_mem_mul a.property hy
    have : Module.Finite A (Submodule.map (I ^ (n + 1)).mkQ (I ^ n)) :=
      Module.Finite.iff_fg.mpr (Submodule.FG.map _ (hI.pow (n := n)))
    exact (isArtinian_iff_submodule_quotient (Submodule.map (I ^ (n + 1)).mkQ (I ^ n))).mpr
      ⟨(isFiniteLength_iff_isNoetherian_isArtinian.mp
          (TauCeti.isFiniteLength_of_isTorsionBySet hS)).2,
        isArtinian_of_linearEquiv (Submodule.quotientQuotientEquivQuotient _ _
          (pow_le_pow_right n.le_succ)).symm⟩

/-- If `A ⧸ I` and `A ⧸ J` are noetherian, whether they are Artinian rings depends only on the
radicals of `I` and `J`: either way it says that every minimal prime over the ideal is maximal. -/
theorem isArtinianRing_quotient_iff_of_radical_eq {I J : Ideal A} [IsNoetherianRing (A ⧸ I)]
    [IsNoetherianRing (A ⧸ J)] (h : I.radical = J.radical) :
    IsArtinianRing (A ⧸ I) ↔ IsArtinianRing (A ⧸ J) := by
  rw [isArtinianRing_iff_krullDimLE_zero, isArtinianRing_iff_krullDimLE_zero,
    krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal,
    krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal, ← radical_minimalPrimes, h,
    radical_minimalPrimes]

/-- Over a noetherian ring, if `A ⧸ I` is an Artinian ring, then so is `A ⧸ I ^ n` for every `n`. -/
instance isArtinianRing_quotient_pow [IsNoetherianRing A] (I : Ideal A) [IsArtinianRing (A ⧸ I)]
    (n : ℕ) : IsArtinianRing (A ⧸ I ^ n) :=
  isArtinianRing_quotient_pow_of_fg (IsNoetherian.noetherian I) n

end Ideal
