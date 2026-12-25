/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Oscillator.Highest
public import TauCeti.RepresentationTheory.DiscreteSeries.LowestKType.Basic

/-!
# Joint harmonics on the Fock module

On the Fock module `MvPolynomial (I × I') K` of the dual pair `(U(p, q), U(r, s))`
(`TauCeti/Algebra/Lie/GeneralLinear/Oscillator/DualPair.lean`), with `n` rows `I` of signs `ε`
and `n'` columns `I'` of signs `ε'`, the theta correspondence of discrete series pairs a doubled
parameter `l = 2λ` of the rows, shifted by `γ`, with a doubled parameter `m` of the columns,
shifted by `γ'`, when the two match (`TauCeti.DiscreteSeries.IsMatching`). The polynomials
realising the pairing are the joint harmonics.

A **joint harmonic** (`TauCeti.IsJointHarmonic`) is a nonzero polynomial, termwise harmonic for
the rows and for the columns, that is `K`-highest for the rows in the order of `l` and for the
columns in the order of `m`, with the weights `Λ(l) - γ + n' / 2` and `Λ(m) - γ' + n / 2`, where
`Λ` is the lowest `K`-type (`TauCeti.lowestKType`). A **pre-joint harmonic**
(`TauCeti.IsPreJointHarmonic`) is a nonzero polynomial killed by the Laplacians of both sides and
by the compact raising operators of the columns, and `K`-highest of weight `Λ(l) - γ + n' / 2` for
the rows; a joint harmonic is one (`TauCeti.IsJointHarmonic.isPreJointHarmonic`). Exchanging the
rows and the columns preserves joint harmonics (`TauCeti.IsJointHarmonic.rename_swap`).

## Conventions

The actions are those of `TauCeti.fockRowHom` and `TauCeti.fockColHom`, whose vacuum weights
contain the shifts `n' / 2` and `n / 2`. For a Fock datum `(σ, γ, γ')`, where the row action is
shifted by `γ`, the column action is the contragredient of the one here shifted by `γ'`, and the
variable `z r c` has the sign `σ ε r ε' c`, the row weight `Λ(l)` there is `Λ(l) - γ + n' / 2`
here; a column parameter `l'` and shift `γ'` there are `m = -l'` and `n - γ'` here; and `σ = -1`
is `ε'` replaced by its negation.

## Main definitions

* `TauCeti.IsJointHarmonic`, `TauCeti.IsPreJointHarmonic`: joint and pre-joint harmonics.

## Main results

* `TauCeti.IsPreJointHarmonic.of_isKHighest`, `TauCeti.IsJointHarmonic.isPreJointHarmonic`: a
  pre-joint harmonic from any column `K`-highest weight; a joint harmonic is a pre-joint harmonic.
* `TauCeti.IsPreJointHarmonic.sub_smul`: a nonzero combination `P - c • Q` of pre-joint harmonics
  is a pre-joint harmonic.
* `TauCeti.IsJointHarmonic.rename_swap`: exchanging the rows and the columns.
* `TauCeti.isJointHarmonic_one`, `TauCeti.isPreJointHarmonic_one`: the vacuum `1` is a joint
  and a pre-joint harmonic for the vacuum weights (of both sides, resp. of the rows only).

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/Lib/DiscreteSeries/Theta/FockDualPair.lean`, declarations
`New.FockDualPair.IsPreJointHarmonic`, `New.IsJointHarmonic` and `New.IsJointHarmonic.swap`, and
file `grh/src/Lib/DiscreteSeries/Theta/FockJointHarmonics.lean`, declarations
`New.FockDualPair.IsJointHighest.isPreJointHarmonic` and
`New.FockDualPair.IsPreJointHarmonic.sub_smul`. There the column action is the
contragredient of the one here, and a joint harmonic also records that the parameters match.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Fintype

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']
  (K : Type*) [Field K] (ε : I → Bool) (ε' : I' → Bool) (γ γ' : ℤ) (l : I → ℤ) (m : I' → ℤ)

/-- A **joint harmonic** for the parameters `l` of the rows and `m` of the columns, with the
shifts `γ`, `γ'`: a nonzero polynomial, termwise harmonic for the rows and for the columns, that
is `K`-highest for the rows in the order of `l` of weight `Λ(l) - γ + n' / 2` and for the columns
in the order of `m` of weight `Λ(m) - γ' + n / 2`, where `Λ` is the lowest `K`-type and `n`, `n'`
are the numbers of rows and columns. -/
structure IsJointHarmonic (P : MvPolynomial (I × I') K) : Prop where
  /-- A joint harmonic is not zero. -/
  ne_zero : P ≠ 0
  /-- The mixed second partials `∂² P / ∂ z a c ∂ z b c` vanish for rows `a`, `b` of opposite
  signs. -/
  isRowTermwiseHarmonic : IsRowTermwiseHarmonic ε P
  /-- The mixed second partials `∂² P / ∂ z a c ∂ z a d` vanish for columns `c`, `d` of opposite
  signs. -/
  isColTermwiseHarmonic : IsColTermwiseHarmonic ε' P
  /-- The weight for the rows is the lowest `K`-type of `l`, shifted by `-γ + n' / 2`. -/
  isKHighest_fockRowHom : IsKHighest (fockRowHom K ε ε') ε l
    (fun a ↦ (lowestKType ε l a : K) - γ + card I' / 2) P
  /-- The weight for the columns is the lowest `K`-type of `m`, shifted by `-γ' + n / 2`. -/
  isKHighest_fockColHom : IsKHighest (fockColHom K ε ε') ε' m
    (fun c ↦ (lowestKType ε' m c : K) - γ' + card I / 2) P

/-- A **pre-joint harmonic** for the parameters `l` of the rows and `m` of the columns, with the
shift `γ` of the rows: a nonzero polynomial killed by the Laplacians of the rows and of the
columns and by the compact raising operators of the columns in the order of `m`, and `K`-highest
for the rows in the order of `l` of weight `Λ(l) - γ + n' / 2`, where `Λ` is the lowest `K`-type
and `n'` the number of columns. -/
structure IsPreJointHarmonic (P : MvPolynomial (I × I') K) : Prop where
  /-- A pre-joint harmonic is not zero. -/
  ne_zero : P ≠ 0
  /-- The Laplacians of the rows kill `P`. -/
  fockRowLower_eq_zero : ∀ a b, ε a ≠ ε b → fockRowLower K ε ε' a b P = 0
  /-- The Laplacians of the columns kill `P`. -/
  fockColLower_eq_zero : ∀ c d, ε' c ≠ ε' d → fockColLower K ε ε' c d P = 0
  /-- The weight for the rows is the lowest `K`-type of `l`, shifted by `-γ + n' / 2`. -/
  isKHighest_fockRowHom : IsKHighest (fockRowHom K ε ε') ε l
    (fun a ↦ (lowestKType ε l a : K) - γ + card I' / 2) P
  /-- The compact raising operators of the columns, in the order of `m`, kill `P`. -/
  fockColHom_single_eq_zero : ∀ c d, ε' c = ε' d → m d < m c →
    fockColHom K ε ε' (single c d 1) P = 0

variable {K ε ε' γ γ' l m}

/-- A nonzero polynomial, termwise harmonic for the rows and for the columns, `K`-highest for the
rows of weight `Λ(l) - γ + n' / 2` and `K`-highest for the columns in the order of `m` of any
weight `ν`, is a pre-joint harmonic. -/
theorem IsPreJointHarmonic.of_isKHighest {P : MvPolynomial (I × I') K} (h0 : P ≠ 0)
    (hrow : IsRowTermwiseHarmonic ε P) (hcol : IsColTermwiseHarmonic ε' P)
    (hl : IsKHighest (fockRowHom K ε ε') ε l (fun a ↦ (lowestKType ε l a : K) - γ + card I' / 2) P)
    {ν : I' → K} (hm : IsKHighest (fockColHom K ε ε') ε' m ν P) :
    IsPreJointHarmonic K ε ε' γ l m P where
  ne_zero := h0
  fockRowLower_eq_zero _ _ hab := hrow.fockRowLower_eq_zero ε' hab
  fockColLower_eq_zero _ _ hcd := hcol.fockColLower_eq_zero ε hcd
  isKHighest_fockRowHom := hl
  fockColHom_single_eq_zero _ _ hcd hdc := hm.map_single_apply_eq_zero hcd hdc

/-- A joint harmonic is a pre-joint harmonic. -/
theorem IsJointHarmonic.isPreJointHarmonic {P : MvPolynomial (I × I') K}
    (h : IsJointHarmonic K ε ε' γ γ' l m P) : IsPreJointHarmonic K ε ε' γ l m P :=
  .of_isKHighest h.ne_zero h.isRowTermwiseHarmonic h.isColTermwiseHarmonic
    h.isKHighest_fockRowHom h.isKHighest_fockColHom

/-- A combination `P - c • Q` of pre-joint harmonics is a pre-joint harmonic, unless it is zero. -/
theorem IsPreJointHarmonic.sub_smul {P Q : MvPolynomial (I × I') K} {c : K}
    (hP : IsPreJointHarmonic K ε ε' γ l m P) (hQ : IsPreJointHarmonic K ε ε' γ l m Q)
    (h : P ≠ c • Q) : IsPreJointHarmonic K ε ε' γ l m (P - c • Q) where
  ne_zero := sub_ne_zero.2 h
  fockRowLower_eq_zero a b hab := by
    simp [hP.fockRowLower_eq_zero a b hab, hQ.fockRowLower_eq_zero a b hab]
  fockColLower_eq_zero c d hcd := by
    simp [hP.fockColLower_eq_zero c d hcd, hQ.fockColLower_eq_zero c d hcd]
  isKHighest_fockRowHom := by
    simpa [sub_eq_add_neg] using hP.isKHighest_fockRowHom.add (hQ.isKHighest_fockRowHom.smul (-c))
  fockColHom_single_eq_zero c d hcd hdc := by
    simp [hP.fockColHom_single_eq_zero c d hcd hdc, hQ.fockColHom_single_eq_zero c d hcd hdc]

/-- **Exchanging the two members of the pair.** Renaming `z a c` as `z c a` turns a joint
harmonic for `(ε, l, γ)` on the rows and `(ε', m, γ')` on the columns into a joint harmonic with
the rows and the columns exchanged. -/
theorem IsJointHarmonic.rename_swap {P : MvPolynomial (I × I') K}
    (h : IsJointHarmonic K ε ε' γ γ' l m P) :
    IsJointHarmonic K ε' ε γ' γ m l (rename Prod.swap P) where
  ne_zero := (map_ne_zero_iff _ (rename_injective _ Prod.swap_injective)).2 h.ne_zero
  isRowTermwiseHarmonic := isRowTermwiseHarmonic_rename_swap_iff.2 h.isColTermwiseHarmonic
  isColTermwiseHarmonic := isColTermwiseHarmonic_rename_swap_iff.2 h.isRowTermwiseHarmonic
  isKHighest_fockRowHom := isKHighest_fockColHom_iff.1 h.isKHighest_fockColHom
  isKHighest_fockColHom := isKHighest_fockColHom_iff.2 <| by
    rw [rename_rename, Prod.swap_swap_eq, rename_id_apply]
    exact h.isKHighest_fockRowHom

open Finset in
/-- The vacuum `1` is `K`-highest for the rows of the prescribed weight when it is the vacuum
weight of `TauCeti.fockRowHom`. -/
private theorem isKHighest_fockRowHom_one_of_eq [NeZero (2 : K)]
    (hl : ∀ a, (lowestKType ε l a : K) - γ + card I' / 2 =
      ((univ.filter fun c ↦ ε a = ε' c).card - (univ.filter fun c ↦ ε a ≠ ε' c).card : K) / 2) :
    IsKHighest (fockRowHom K ε ε') ε l (fun a ↦ (lowestKType ε l a : K) - γ + card I' / 2)
      (1 : MvPolynomial (I × I') K) := by
  convert isKHighest_fockRowHom_one (K := K) (ε := ε) (ε' := ε') l using 2 with a
  exact hl a

open Finset in
/-- **The vacuum is a joint harmonic.** The constant polynomial `1` is a joint harmonic whenever
the prescribed weights `Λ(l) - γ + n' / 2` of the rows and `Λ(m) - γ' + n / 2` of the columns are
the vacuum weights of `TauCeti.fockRowHom` and `TauCeti.fockColHom`. -/
theorem isJointHarmonic_one [NeZero (2 : K)]
    (hl : ∀ a, (lowestKType ε l a : K) - γ + card I' / 2 =
      ((univ.filter fun c ↦ ε a = ε' c).card - (univ.filter fun c ↦ ε a ≠ ε' c).card : K) / 2)
    (hm : ∀ c, (lowestKType ε' m c : K) - γ' + card I / 2 =
      ((univ.filter fun a ↦ ε a = ε' c).card - (univ.filter fun a ↦ ε a ≠ ε' c).card : K) / 2) :
    IsJointHarmonic K ε ε' γ γ' l m (1 : MvPolynomial (I × I') K) where
  ne_zero := one_ne_zero
  isRowTermwiseHarmonic := isRowTermwiseHarmonic_one ε
  isColTermwiseHarmonic := isColTermwiseHarmonic_one ε'
  isKHighest_fockRowHom := isKHighest_fockRowHom_one_of_eq hl
  isKHighest_fockColHom := by
    convert isKHighest_fockColHom_one (K := K) (ε := ε) (ε' := ε') m using 2 with c
    exact hm c

open Finset in
/-- The vacuum `1` is a pre-joint harmonic whenever the prescribed weight `Λ(l) - γ + n' / 2` of
the rows is the vacuum weight of `TauCeti.fockRowHom`; no condition is put on the columns. -/
theorem isPreJointHarmonic_one [NeZero (2 : K)]
    (hl : ∀ a, (lowestKType ε l a : K) - γ + card I' / 2 =
      ((univ.filter fun c ↦ ε a = ε' c).card - (univ.filter fun c ↦ ε a ≠ ε' c).card : K) / 2) :
    IsPreJointHarmonic K ε ε' γ l m (1 : MvPolynomial (I × I') K) :=
  .of_isKHighest one_ne_zero (isRowTermwiseHarmonic_one ε) (isColTermwiseHarmonic_one ε')
    (isKHighest_fockRowHom_one_of_eq hl) (isKHighest_fockColHom_one (K := K) (ε := ε) (ε' := ε') m)

end TauCeti
