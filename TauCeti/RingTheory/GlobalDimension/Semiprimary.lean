/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.RingTheory.GlobalDimension

/-!
# The global dimension of a semiprimary ring

A ring `A` is semiprimary when its Jacobson radical `J` is nilpotent and `A ⧸ J` is a semisimple
ring; Artinian rings, and in particular Artin algebras, are semiprimary. Auslander's theorem says
that the global dimension of such a ring is the projective dimension of the single module `A ⧸ J`.
The ring need not be Noetherian, and no finiteness is asked of the modules.

There are two steps. A module annihilated by a two-sided ideal `I` with `A ⧸ I` semisimple has
projective dimension at most that of `A ⧸ I` (`Module.IsTorsionBySet.hasProjectiveDimensionLT`).
Every module `M` over a semiprimary ring has the finite filtration `M ⊇ J • M ⊇ J² • M ⊇ ⋯ ⊇ 0`
whose layers are annihilated by `J` (`IsSemiprimaryRing.induction`), and projective dimension
bounds pass through extensions.

The quotient `A ⧸ J` lives in the universe of `A`; for modules in another universe `v` it is
replaced by `Shrink.{v} (A ⧸ J)`, as in `TauCeti.globalDimension_le_tfae`.

If the global dimension is a positive integer `m`, there are simple left modules of
projective dimensions `m` and `m - 1`. This extends Iyama's lemma from Artin algebras to
semiprimary rings. In global dimension one or two, Tsukamoto's construction of a rejective
chain removes the projective cover of a simple of projective dimension one.

## Main results

* `ModuleCat.hasProjectiveDimensionLT_of_isSemiprimaryRing`: over a semiprimary ring, every module
  has projective dimension at most that of `A ⧸ J`.
* `TauCeti.globalDimension_eq_projectiveDimension_quotient_jacobson`: **Auslander's theorem**, the
  global dimension of a semiprimary ring is the projective dimension of `A ⧸ J`.
* `TauCeti.exists_isSimpleModule_projectiveDimension_eq_of_le_globalDimension_le_succ`:
  if the global dimension is `n` or `n + 1`, some simple left module has projective dimension `n`.

## References

* M. Auslander, *On the dimension of modules and algebras III. Global dimension*, Nagoya Math.
  J. 9 (1955), 67–77, Corollary 9 and Corollary 11 (b), p. 73.
* M. Tsukamoto, *Strongly quasi-hereditary algebras and rejective subcategories*,
  [Lemma 4.2 (Iyama, Lemma 3.6.1) and proof of Theorem 4.1](
  https://arxiv.org/pdf/1705.03279v3#page=16). The source uses right modules.
-/

public section

universe v u

open CategoryTheory

variable {A : Type u} [Ring A] [Small.{v} A]

/-- Over a semiprimary ring `A`, with Jacobson radical `J`, every module has projective dimension
`< n` as soon as `A ⧸ J` does. The layers of the filtration `M ⊇ J • M ⊇ J² • M ⊇ ⋯ ⊇ 0` are
annihilated by `J`, and projective dimension bounds pass through extensions. -/
theorem ModuleCat.hasProjectiveDimensionLT_of_isSemiprimaryRing [IsSemiprimaryRing A]
    (M : ModuleCat.{v} A) (n : ℕ)
    [HasProjectiveDimensionLT (ModuleCat.of A (Shrink.{v} (A ⧸ Ring.jacobson A))) n] :
    HasProjectiveDimensionLT M n := by
  refine IsSemiprimaryRing.induction ℤ A M
    (P := fun N _ _ _ ↦ HasProjectiveDimensionLT (ModuleCat.of A N) n)
    (fun N _ _ _ _ _ hJ ↦ hJ.hasProjectiveDimensionLT (M := ModuleCat.of A N) n)
    (fun N _ _ _ _ hK hQ ↦ ?_)
  -- Extend along the short exact sequence `0 → J • N → N → N ⧸ J • N → 0`.
  exact (Ring.jacobson A • ⊤ : Submodule A N).shortExact_quotientShortComplex
    |>.hasProjectiveDimensionLT_X₂ n hK hQ

namespace TauCeti

/-- **Auslander's theorem.** The global dimension of a semiprimary ring `A`, for instance an
Artinian ring, is the projective dimension of `A ⧸ J`, where `J` is the Jacobson radical. Both
sides are `⊥` for the zero ring. Auslander, *On the dimension of modules and algebras III*,
Corollary 11 (b). -/
theorem globalDimension_eq_projectiveDimension_quotient_jacobson [IsSemiprimaryRing A] :
    globalDimension.{v} A =
      projectiveDimension (ModuleCat.of A (Shrink.{v} (A ⧸ Ring.jacobson A))) :=
  le_antisymm ((Abelian.globalDimension_le_iff (ModuleCat A) _).mpr fun M ↦
      projectiveDimension_le_projectiveDimension_iff.2 fun n _ ↦
        M.hasProjectiveDimensionLT_of_isSemiprimaryRing n)
    (Abelian.projectiveDimension_le_globalDimension _)

variable [IsSemiprimaryRing A]

/-- In a semiprimary ring of global dimension `n` or `n + 1`, some simple left module has
projective dimension exactly `n`. This includes dimension zero. -/
theorem exists_isSimpleModule_projectiveDimension_eq_of_le_globalDimension_le_succ {n : ℕ}
    (hlo : n ≤ globalDimension.{u} A) (hhi : globalDimension.{u} A ≤ (n + 1 : ℕ)) :
    ∃ S : ModuleCat.{v} A, IsSimpleModule A S ∧ projectiveDimension S = n := by
  rw [globalDimension_eq_globalDimension.{u, v}] at hlo hhi
  have hd := (Abelian.globalDimension_le_iff_hasProjectiveDimensionLE (ModuleCat.{v} A)
    (n + 1)).mp hhi
  by_contra! h
  -- If the simples miss degree n, so do all modules. The global bound ensures that
  -- submodules of a module of dimension at most n still have dimension at most n.
  have lower (M : ModuleCat.{v} A) :
      HasProjectiveDimensionLE M n → HasProjectiveDimensionLT M n := by
    refine IsSemiprimaryRing.induction ℤ A M
      (P := fun N _ _ _ ↦ HasProjectiveDimensionLE (ModuleCat.of A N) n →
        HasProjectiveDimensionLT (ModuleCat.of A N) n)
      (fun N _ _ _ _ _ _ hN ↦ ?_) (fun N _ _ _ _ ihK ihQ hN ↦ ?_)
    · obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp A N
      let F : s → ModuleCat.{v} A := fun i ↦ ModuleCat.of A i.val
      rw [← projectiveDimension_lt_iff, projectiveDimension_eq_of_iso e.toModuleIso,
        projectiveDimension_lt_iff]
      apply hasProjectiveDimensionLT_of_isColimit_cofan (ModuleCat.coproductCoconeIsColimit F)
      intro i
      have hi := i.val.shortExact_quotientShortComplex.hasProjectiveDimensionLT_X₁
        (n + 1) hN (hd _)
      exact projectiveDimension_lt_iff.mp
        (((projectiveDimension_le_iff (F i) n).mpr hi).lt_of_ne (h (F i) (hs i)))
    · have hS := (Ring.jacobson A • ⊤ : Submodule A N).shortExact_quotientShortComplex
      have hK := ihK (hS.hasProjectiveDimensionLT_X₁ (n + 1) hN (hd _))
      exact hS.hasProjectiveDimensionLT_X₂ n hK (ihQ (hS.hasProjectiveDimensionLT_X₃ n hK hN))
  -- Lower the bound first on a syzygy of A/J, then on A/J itself.
  rw [globalDimension_eq_projectiveDimension_quotient_jacobson] at hlo
  apply (projectiveDimension_ge_iff _ _).mp hlo
  apply lower
  have hS := Projective.kernelShortComplex_shortExact
    (ModuleCat.of A (Shrink.{v} (A ⧸ Ring.jacobson A)))
  exact hS.hasProjectiveDimensionLT_X₃ n
    (lower _ ((hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp (hd _))) inferInstance

/-- A nonsemisimple semiprimary ring of global dimension at most two has a simple left
module of projective dimension one. -/
theorem exists_isSimpleModule_projectiveDimension_eq_one_of_globalDimension_le_two
    (h : ¬ IsSemisimpleRing A) (hd : globalDimension.{u} A ≤ 2) :
    ∃ S : ModuleCat.{v} A, IsSimpleModule A S ∧ projectiveDimension S = 1 := by
  have hpos : (0 : ℕ) < globalDimension.{u} A := by
    rw [Nat.cast_zero]
    by_contra! hle
    rcases hle.eq_or_lt with he | hl
    · exact h ((globalDimension_eq_zero_iff.{u} A).mp he).1
    · have := (globalDimension_eq_bot_iff.{u} A).mp (WithBot.lt_zero_iff_eq_bot.mp hl)
      exact h inferInstance
  simpa using exists_isSimpleModule_projectiveDimension_eq_of_le_globalDimension_le_succ.{v}
    (A := A) (n := 1) (by simpa using ENat.WithBot.add_one_le_iff.mpr hpos) (by exact_mod_cast hd)

end TauCeti
