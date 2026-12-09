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
shifted by `γ'`. The parameters that can be paired match
(`TauCeti.DiscreteSeries.IsMatching`, with the matched rows and columns
`TauCeti.DiscreteSeries.IsMatchedPair`), and the polynomials realising the pairing are the joint
harmonics.

A **joint harmonic** (`TauCeti.IsJointHarmonic`) is a nonzero polynomial, termwise harmonic for
the rows and for the columns, that is `K`-highest for the rows in the order of `l` and for the
columns in the order of `m`, with the weights `Λ(l) - γ + n' / 2` and `Λ(m) - γ' + n / 2`, where
`Λ` is the lowest `K`-type (`TauCeti.lowestKType`). A **pre-joint harmonic**
(`TauCeti.IsPreJointHarmonic`) is a nonzero polynomial killed by the Laplacians of both sides and
by the compact raising operators of the columns, and `K`-highest of weight `Λ(l) - γ + n' / 2` for
the rows; a joint harmonic is one (`TauCeti.IsJointHarmonic.isPreJointHarmonic`). Exchanging the
rows and the columns preserves joint harmonics (`TauCeti.IsJointHarmonic.rename_swap`).

## Conventions

The actions are those of `TauCeti.fockRowHom` and `TauCeti.fockColHom`, with the shifts `n' / 2`
and `n / 2`. In the convention of a Fock datum `(σ, γ, γ')`, where the row action is shifted by `γ`,
the column action is the contragredient of the one here shifted by `γ'`, and the variable `z r c`
has the sign `σ ε r ε' c`, the row weight `Λ(l)` there is the weight `Λ(l) - γ + n' / 2` here; a
column parameter `l'` and shift `γ'` there are `m = -l'` and `n - γ'` here; and `σ = -1` is
`ε'` replaced by its negation. Under these translations the matching and the joint harmonics
above are those of the datum.

## Main definitions

* `TauCeti.IsJointHarmonic`, `TauCeti.IsPreJointHarmonic`: joint and pre-joint harmonics.

## Main results

* `TauCeti.IsJointHarmonic.rename_swap`, `TauCeti.IsJointHarmonic.isPreJointHarmonic`.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* M. Kashiwara and M. Vergne, *On the Segal–Shale–Weil representations and harmonic
  polynomials*, Invent. Math. 44 (1978), 1--47.
* Ported from leanprover-community/riemann-hypothesis at bc0e48a9c6 (Apache 2.0, descended from
  https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC):
  `New.FockDualPair.IsPreJointHarmonic`, `New.IsJointHarmonic` and their swaps in
  `src/Lib/DiscreteSeries/Theta/FockDualPair.lean`. There the column action is the
  contragredient of the one here.
-/

public section

namespace TauCeti

open MvPolynomial Matrix Fintype

/-! ### Joint harmonics -/

section JointHarmonic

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

/-- A joint harmonic is a pre-joint harmonic. -/
theorem IsJointHarmonic.isPreJointHarmonic {P : MvPolynomial (I × I') K}
    (h : IsJointHarmonic K ε ε' γ γ' l m P) : IsPreJointHarmonic K ε ε' γ l m P where
  ne_zero := h.ne_zero
  fockRowLower_eq_zero _ _ hab := h.isRowTermwiseHarmonic.fockRowLower_eq_zero ε' hab
  fockColLower_eq_zero _ _ hcd := h.isColTermwiseHarmonic.fockColLower_eq_zero ε hcd
  isKHighest_fockRowHom := h.isKHighest_fockRowHom
  fockColHom_single_eq_zero _ _ hcd hm := h.isKHighest_fockColHom.map_single_apply_eq_zero hcd hm

/-- **Exchanging the two members of the pair.** Renaming `z a c` as `z c a` turns a joint
harmonic for `(ε, l, γ)` on the rows and `(ε', m, γ')` on the columns into a joint harmonic with
the rows and the columns exchanged. -/
theorem IsJointHarmonic.rename_swap {P : MvPolynomial (I × I') K}
    (h : IsJointHarmonic K ε ε' γ γ' l m P) :
    IsJointHarmonic K ε' ε γ' γ m l (rename Prod.swap P) where
  ne_zero := (map_ne_zero_iff _ (rename_injective _ Prod.swap_injective)).2 h.ne_zero
  isRowTermwiseHarmonic := h.isColTermwiseHarmonic.rename_swap
  isColTermwiseHarmonic := h.isRowTermwiseHarmonic.rename_swap
  isKHighest_fockRowHom := isKHighest_fockColHom_iff.1 h.isKHighest_fockColHom
  isKHighest_fockColHom := isKHighest_fockColHom_iff.2 <| by
    rw [rename_rename, Prod.swap_swap_eq, rename_id_apply]
    exact h.isKHighest_fockRowHom

end JointHarmonic

end TauCeti
