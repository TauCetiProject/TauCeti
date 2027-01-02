/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
public import TauCeti.RepresentationTheory.Whittaker.Coinvariants
import TauCeti.FieldTheory.Finite.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Block
import TauCeti.NumberTheory.LocalField.AddChar.Smooth
import TauCeti.NumberTheory.LocalField.ParabolicQuotient
import TauCeti.NumberTheory.LocalField.UpperUnitriangular
import TauCeti.RepresentationTheory.Smooth.Jacquet.BigCell
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.BigCell
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UpperUnitriangular

/-!
# Whittaker functionals on the principal series of `GL₂`

Let `F` be a nonarchimedean local field, and let `W` be a smooth representation of the diagonal
matrices in `GL₂(F)` over a commutative ring `A`. For a smooth additive character `ψ` of `F` such
that `ψ x - 1` is a unit in `A` for some `x`, the Whittaker coinvariants of the normalized induced
representation `i_B W` are, as a module, a copy of `W`. The existence of such a character implies
that the order of the residue field of `F` is a unit in `A`. In particular, over a field the
representation `i_B χ` of a smooth character `χ` has exactly one Whittaker functional for `ψ ≠ 1`,
up to scalars, whether `i_B χ` is irreducible or not.

## Main results

In the namespace `TauCeti.SmoothRep`:

* `nonempty_whittakerCoinvariants_normalizedParabolicIndGL_fin_two_linearEquiv`: the Whittaker
  coinvariants of `i_B W` are a copy of `W`.
* `finrank_whittakerFunctionals_normalizedParabolicIndGL_fin_two`: over a field, the spaces of
  Whittaker functionals on `i_B W` and the space of `W` have the same `finrank`.
* `isWhittakerGeneric_normalizedParabolicIndGL_fin_two`: over a field, `i_B W` is generic if `W` is
  nonzero.

## References

* D. Bump, *Automorphic Forms and Representations*, Cambridge Studies in Advanced Mathematics 55,
  Cambridge University Press, 1997, §4.4–4.5.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

open Matrix Module Representation TauCeti.UpperUnitriangularGroup ValuativeRel

namespace TauCeti.SmoothRep

universe u v w

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **The Whittaker coinvariants of a normalized induced representation of `GL₂`.** Let `ψ` be a
smooth character of `F` such that `ψ x - 1` is a unit in `A` for some `x`. Then the largest quotient
of `i_B W` on which the upper unitriangular matrices act through `ψ` is, as a module, a copy of
`W`. -/
theorem nonempty_whittakerCoinvariants_normalizedParabolicIndGL_fin_two_linearEquiv
    {A : Type u} [CommRing A] {r : Aˣ} {ψ : AddChar F Aˣ}
    (hψ : IsSmoothCharacter ψ.toMonoidHom) {x : F} (hx : IsUnit ((ψ x : A) - 1))
    (W : SmoothRep.{max v w} A (leviSubgroup (id : Fin 2 → Fin 2) F)) :
    Nonempty (WhittakerCoinvariants
      (((normalizedParabolicIndGL.{u, v, 0, w} A (id : Fin 2 → Fin 2) r).obj W).obj.ρ.comp
        (upperUnitriangularGroup (Fin 2) F).subtype) (adjacentChar (n := 1) ψ 1) ≃ₗ[A] W.obj) := by
  have hq := FiniteField.isUnit_natCast_natCard_iff.1 (hψ.isUnit_natCard_residueField hx)
  have hsm : IsSmoothCharacter (adjacentChar (n := 1) ψ 1) := isSmoothCharacter_adjacentChar hψ 1
  obtain ⟨n, hn⟩ : ∃ n : upperUnitriangularGroup (Fin 2) F, adjacentChar (n := 1) ψ 1 n = ψ x :=
    ⟨⟨_, upperRightHom_mem_upperUnitriangularGroup x⟩, by
      simp [adjacentChar_apply, GeneralLinearGroup.upperRightHom]⟩
  rw [← hn] at hx
  clear hn
  -- The types of `n` and of the character depend on the subgroup that is rewritten, so both are
  -- generalized first.
  revert hsm hx
  generalize adjacentChar (n := 1) ψ 1 = θ
  revert θ n
  rw [upperUnitriangularGroup_eq_unitriangularSubgroup_id]
  intro θ n hθ hx
  obtain ⟨K, hK, hNK, hKi⟩ :=
    exists_monotone_isOpen_isCompact_hasUnitProOrder_unitriangularSubgroup_eq_iSup (F := F)
      (id : Fin 2 → Fin 2) hq
  exact nonempty_whittakerCoinvariants_normalizedParabolicInd_linearEquiv_of_hasOpenBigCell.{u,
    v, v, w} hasOpenBigCell_gl2WeylElement _ _ _ _ hK.directed_le hNK (fun i ↦ (hKi i).1)
      (fun i ↦ (hKi i).2.1) (fun i ↦ (hKi i).2.2)
        (by rw [toMonoidHom_continuousLeviProjection, ker_leviProjection]) hθ hx W

variable {k : Type u} [Field k] {r : kˣ} {ψ : AddChar F kˣ}

/-- Over a field, the space of Whittaker functionals on `i_B W` for a nontrivial smooth character
`ψ` of `F` has the same `finrank` as `W`. For a character `W` this is the existence and uniqueness
of Whittaker functionals on the principal series, including the reducible ones. -/
theorem finrank_whittakerFunctionals_normalizedParabolicIndGL_fin_two
    (hψ : IsSmoothCharacter ψ.toMonoidHom) (h1 : ψ ≠ 1)
    (W : SmoothRep.{max v w} k (leviSubgroup (id : Fin 2 → Fin 2) F)) :
    finrank k (((normalizedParabolicIndGL.{u, v, 0, w} k (id : Fin 2 → Fin 2) r).obj
      W).obj.ρ.whittakerFunctionals (n := 1) ψ) = finrank k W.obj := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 h1
  obtain ⟨e⟩ :=
    nonempty_whittakerCoinvariants_normalizedParabolicIndGL_fin_two_linearEquiv.{u, v, w}
      (r := r) hψ (sub_ne_zero.2 (Units.val_eq_one.not.2 hx)).isUnit W
  rw [finrank_whittakerFunctionals, e.finrank_eq]

/-- Over a field, the representation `i_B W` is generic for every nontrivial smooth character `ψ` of
`F`, if `W` is nonzero. -/
theorem isWhittakerGeneric_normalizedParabolicIndGL_fin_two
    (hψ : IsSmoothCharacter ψ.toMonoidHom) (h1 : ψ ≠ 1)
    (W : SmoothRep.{max v w} k (leviSubgroup (id : Fin 2 → Fin 2) F)) [Nontrivial W.obj] :
    ((normalizedParabolicIndGL.{u, v, 0, w} k (id : Fin 2 → Fin 2) r).obj
      W).obj.ρ.IsWhittakerGeneric (n := 1) ψ := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 h1
  obtain ⟨e⟩ :=
    nonempty_whittakerCoinvariants_normalizedParabolicIndGL_fin_two_linearEquiv.{u, v, w}
      (r := r) hψ (sub_ne_zero.2 (Units.val_eq_one.not.2 hx)).isUnit W
  exact isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants.2 e.toEquiv.nontrivial

end TauCeti.SmoothRep
