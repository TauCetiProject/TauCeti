/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Maximal.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.Basic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Permutation
public import TauCeti.RingTheory.Jacobson.Semilocal
public import TauCeti.RingTheory.StableRange
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.Semilocal
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.FrameComplex.StableRange
import TauCeti.RingTheory.StableRange.Semilocal

/-!
# The spectral sequence of `GL_n` acting on the frame complex over a semilocal ring

Let `R` be a commutative ring with finitely many maximal ideals. The general linear group
`GL_n(R)` acts on the augmented complex `C` of unimodular frames of `Rⁿ`
(`TauCeti.frameSystem`), whose term in degree `p` is the permutation representation `k[F_p]` on
the frames with `p` columns. The spectral sequence of group hyperhomology
(`HomologicalComplex.groupHyperhomologySpectralSequence`) has first page
`E¹_(p,q) = H_q(GL_n(R), k[F_p])` and abuts to the hyperhomology `H_(p+q)(GL_n(R); C)`. This is
Suslin's spectral sequence, through which Suslin, and Nesterenko and Suslin, prove homological
stability for `GL_n` over infinite fields and over local rings with infinite residue field. This
file identifies its first page and a range in which its abutment vanishes.

* **The first page.** For `p ≤ n`, `GL_n(R)` acts transitively on `F_p`
  (`TauCeti.isPretransitive_frameSystem`), and the stabiliser of the standard frame
  `(e₁, …, e_p)` (`TauCeti.standardUnimodularFrame`) is the affine group `A_{n-p,p}(R)` of block
  matrices `(g 0; u 1)` (`TauCeti.stabilizerStandardUnimodularFrameEquivAffineGroup`). By Shapiro's
  lemma `E¹_(p,q) ≅ H_q(A_{n-p,p}(R), k)` (`TauCeti.frameSpectralSequenceFirstPageXIso`). For
  `p > n` there are no frames with `p` columns over a nontrivial ring, and `E¹_(p,q) = 0`
  (`TauCeti.isZero_frameSpectralSequenceFirstPageX_of_lt`).
* **The abutment.** The frame complex is exact in every degree `p < n`
  (`TauCeti.frameSystem_chainComplex_exactAt_of_lt`), so the hyperhomology vanishes in every
  degree `< n` (`TauCeti.isZero_groupHyperhomology_frameSystem_of_lt`). This holds over every
  semilocal ring, commutative or not, and over a ring of Bass stable range at most `r` in the
  degrees `i` with `i + r ≤ n`
  (`TauCeti.HasStableRangeLE.isZero_groupHyperhomology_frameSystem`).

When every residue field of `R` is infinite, the Nesterenko–Suslin property, that
`g ↦ diag(g, 1)` induces isomorphisms `H_q(GL_{n-p}(R)) ≅ H_q(A_{n-p,p}(R))`, then rewrites the
first page as `E¹_(p,q) ≅ H_q(GL_{n-p}(R))`.

## Main definitions

* `TauCeti.groupHomologyFrameSystemIso`: Shapiro's lemma, `H_q(GL_n(R), k[F_p]) ≅
  H_q(A_{n-p,p}(R), k)`.
* `TauCeti.frameSpectralSequenceFirstPageXIso`: the first page, `E¹_(p,q) ≅ H_q(A_{n-p,p}(R), k)`.

## Main results

* `TauCeti.isZero_frameSpectralSequenceFirstPageX_of_lt`: `E¹_(p,q) = 0` for `p > n`.
* `TauCeti.HasStableRangeLE.isZero_groupHyperhomology_frameSystem`: over a ring of Bass stable
  range at most `r`, `H_i(GL_n(R); C) = 0` for `i + r ≤ n`.
* `TauCeti.isZero_groupHyperhomology_frameSystem_of_lt`: over a semilocal ring,
  `H_i(GL_n(R); C) = 0` for `i < n`.

## References

* A. A. Suslin, *Homology of `GL_n`, characteristic classes and Milnor K-theory*, in Algebraic
  K-theory, number theory, geometry and analysis, Lecture Notes in Math. 1046, Springer, 1984,
  357–375, §2.
* Yu. P. Nesterenko and A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145, §§1–2.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. 60 (1980), 269–295,
  Proposition 3.7.
-/

public section

noncomputable section

open CategoryTheory Limits Matrix MulAction

namespace TauCeti

universe u

variable (k R : Type u) [CommRing k] [CommRing R]

/-- **Shapiro's lemma for the frames of a semilocal ring.** Over a commutative ring with finitely
many maximal ideals, the homology of `GL_n(R)` with coefficients in the permutation
representation on the frames of `Rⁿ` with `p ≤ n` columns is the homology of the affine group
`A_{n-p,p}(R)`, the stabiliser of the standard frame. Its inverse is the map induced by the
inclusion of the stabiliser and by `r ↦ r • [e₁, …, e_p]`
(`TauCeti.groupHomologyFrameSystemIso_inv`). -/
def groupHomologyFrameSystemIso [Finite (MaximalSpectrum R)] {p n : ℕ} (h : p ≤ n) (q : ℕ) :
    groupHomology (Rep.ofMulAction k (GL (Fin n) R) ((frameSystem R (Fin n)).carrier p)) q ≅
      groupHomology (Rep.trivial k (affineGroup R (Fin (n - p)) (Fin p)) k) q :=
  groupHomology.ofMulActionStabilizerIso (standardUnimodularFrame R h) q ≪≫
    groupHomology.mapIso (stabilizerStandardUnimodularFrameEquivAffineGroup R h)
      (LinearEquiv.refl k k) (fun _ ↦ by ext; simp) q

/-- The inverse of Shapiro's isomorphism for the frames is the map induced by the identification
of the affine group with the stabiliser of the standard frame, followed by the map induced by the
inclusion of the stabiliser and by `r ↦ r • [e₁, …, e_p]`. -/
@[simp]
theorem groupHomologyFrameSystemIso_inv [Finite (MaximalSpectrum R)] {p n : ℕ} (h : p ≤ n)
    (q : ℕ) :
    (groupHomologyFrameSystemIso k R h q).inv =
      groupHomology.map ((stabilizerStandardUnimodularFrameEquivAffineGroup R h).symm : _ →* _)
          (Rep.isIntertwiningMap_trivial k _).toRes q ≫
        groupHomology.map (stabilizer (GL (Fin n) R) (standardUnimodularFrame R h)).subtype
          (stabilizerSingleHom k _ (standardUnimodularFrame R h)) q := by
  rw [groupHomologyFrameSystemIso, Iso.trans_inv, groupHomology.ofMulActionStabilizerIso_inv]
  simp only [groupHomology.mapIso]
  congr 2
  ext
  simp

variable {k R}

/-- **The first page of the frame spectral sequence over a semilocal ring.** For `GL_n(R)` acting
on the frame complex of `Rⁿ`, the term `E¹_(p,q) = H_q(GL_n(R), k[F_p])` of the spectral sequence
of group hyperhomology is the homology `H_q(A_{n-p,p}(R), k)` of the affine group, for `p ≤ n`. It
sits at the position `(-q - 2p, p)` of Mathlib's cohomological indexing. -/
def frameSpectralSequenceFirstPageXIso [Finite (MaximalSpectrum R)] {p n : ℕ} (h : p ≤ n)
    (q : ℕ) :
    ((((frameSystem R (Fin n)).chainComplex k).groupHyperhomologySpectralSequence.page 2).X
        (-(q : ℤ) - 2 * p, p)) ≅
      groupHomology (Rep.trivial k (affineGroup R (Fin (n - p)) (Fin p)) k) q :=
  HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso _ p q ≪≫
    (groupHomology.functor k _ q).mapIso ((frameSystem R (Fin n)).chainComplexXIso k p) ≪≫
    groupHomologyFrameSystemIso k R h q

/-- **The frame spectral sequence has no columns beyond the rank.** Over a nontrivial ring there are
no frames of `Rᵐ` with more than `card m` columns, so `E¹_(p,q) = 0` for `p > card m`. -/
theorem isZero_frameSpectralSequenceFirstPageX_of_lt [Nontrivial R] {m : Type u} [Fintype m]
    [DecidableEq m] {p : ℕ} (h : Fintype.card m < p) (q : ℕ) :
    IsZero ((((frameSystem R m).chainComplex k).groupHyperhomologySpectralSequence.page 2).X
      (-(q : ℤ) - 2 * p, p)) := by
  have : IsEmpty ((frameSystem R m).carrier p) := by
    rw [frameSystem_carrier]
    exact isEmpty_unimodularFrames_of_card_lt (by simpa using h)
  refine IsZero.of_iso ?_ (HomologicalComplex.groupHyperhomologySpectralSequenceFirstPageXIso _ p q)
  exact (groupHomology.functor k _ q).map_isZero
    ((Rep.isZero_ofMulAction_of_isEmpty).of_iso ((frameSystem R m).chainComplexXIso k p))

/-- **Vanishing of the abutment in the stable range.** Over a ring of Bass stable range at most `r`,
the group hyperhomology of `GL(Rᵐ)` with coefficients in the augmented frame complex of `Rᵐ`
vanishes in every degree `i` with `i + r ≤ card m`, the complex being exact in the degrees
`≤ i`. -/
theorem HasStableRangeLE.isZero_groupHyperhomology_frameSystem {R : Type u} [Ring R] {r : ℕ}
    (hR : HasStableRangeLE R r) {m : Type u} [Fintype m] [DecidableEq m] {i : ℕ}
    (hi : i + r ≤ Fintype.card m) :
    IsZero (((frameSystem R m).chainComplex k).groupHyperhomology i) :=
  HomologicalComplex.isZero_groupHyperhomology_of_exactAt _ i fun _ hj ↦
    hR.frameSystem_chainComplex_exactAt k (by omega)

/-- **Vanishing of the abutment.** Over a semilocal ring, the group hyperhomology of `GL(Rᵐ)` with
coefficients in the augmented frame complex of `Rᵐ` vanishes in every degree below the rank
`card m`, the complex being exact in those degrees. -/
theorem isZero_groupHyperhomology_frameSystem_of_lt {R : Type u} [Ring R] [IsSemilocalRing R]
    {m : Type u} [Fintype m] [DecidableEq m] {i : ℕ} (hi : i < Fintype.card m) :
    IsZero (((frameSystem R m).chainComplex k).groupHyperhomology i) :=
  (hasStableRangeLE_one_of_isSemilocalRing R).isZero_groupHyperhomology_frameSystem hi

end TauCeti
