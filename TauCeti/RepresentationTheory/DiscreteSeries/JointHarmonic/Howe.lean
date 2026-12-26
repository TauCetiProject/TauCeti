/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.GeneralLinear.Root.Cone
public import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Fischer
import TauCeti.RepresentationTheory.DiscreteSeries.JointHarmonic.Uniqueness

/-!
# Howe's argument

Let the parameters `l` of the rows and `m` of the columns of the Fock module match
(`TauCeti.DiscreteSeries.IsMatching`), and let `Λ` be the lowest `K`-type of `l`. Howe's argument
gives conditions under which a column-stable space `G` of polynomials that contains a joint
harmonic contains every polynomial: `G` contains the images of the compact lowering operators of
the rows, the images of the operators by which the `E a a` differ from the weight of the joint
harmonic, and the images under all of `gl I` of the `K`-highest vectors for the rows whose weight
differs from `Λ` by a vector outside the root cone of `l`. In the theta correspondence of discrete
series this takes the place of Howe's duality theorem. It is applied to the space of the
polynomials whose projection to the `K`-highest vectors of weight `Λ` in the discrete series of
parameter `l` is obtained from that of the joint harmonic by the action of the second group.

The proof is by induction on the degree `j`. If `G` contains the polynomials of degree less than
`j` but not those of degree `j`, its orthogonal complement in degree at most `j` for the Fischer
pairing is not zero. It consists of `K`-highest vectors of the weight of the joint harmonic, killed
by the Laplacians of the columns and of the rows
(`TauCeti/RepresentationTheory/DiscreteSeries/JointHarmonic/Fischer.lean`), and it is stable under
the compact operators of the columns, so it contains a pre-joint harmonic. By uniqueness this is a
multiple of the given one, so it lies in `G` and in its orthogonal complement, a contradiction.

## Main results

* `TauCeti.DiscreteSeries.IsMatching.eq_top_of_isPreJointHarmonic_mem`: Howe's argument.

## References

* R. Howe, *Transcending classical invariant theory*, J. Amer. Math. Soc. 2 (1989), 535--552.
* The statement corresponds to `New.IsJointHarmonic.howe_argument` in grh-lean
  (https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `grh/src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`, and in its descendant
  https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0), file
  `src/Lib/DiscreteSeries/Theta/LocalCorrespondence.lean`.
-/

public section

namespace TauCeti.DiscreteSeries

open MvPolynomial Matrix Fintype

variable {K : Type*} [RCLike K] {I I' : Type*} [Fintype I] [DecidableEq I] [Fintype I']
  [DecidableEq I'] {gap : ℕ} {s : I → ℤˣ} {t : I' → ℤˣ} {γ γ' : ℤ} {l : I → ℤ} {m : I' → ℤ}

/-- **Howe's argument.** Let the parameters `l` of the rows and `m` of the columns match, with gap
at least the number of rows minus the number of columns, and let `Λ` be the lowest `K`-type of
`l`. Let `G` be a space of polynomials that is stable under the action of the columns and contains
a pre-joint harmonic `Φ`, for instance a joint harmonic. Suppose that `G` contains

* `X • P` for every `X` in `gl I` and every `P` that is `K`-highest for the rows of a weight `ν`,
  shifted by `-γ + n' / 2` like that of `Φ`, with `ν - Λ` outside the root cone of `l`;
* the images of the compact lowering operators `E b a` of the rows (`ε a = ε b`, `l b < l a`);
* the images of the `E a a - (Λ a - γ + n' / 2)`.

Then `G` contains every polynomial. -/
theorem IsMatching.eq_top_of_isPreJointHarmonic_mem (hm : IsMatching gap s t γ' γ l m)
    (hgap : card I - card I' ≤ gap) {Φ : MvPolynomial (I × I') K}
    (hΦ : IsPreJointHarmonic K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) γ l m Φ)
    {G : Submodule K (MvPolynomial (I × I') K)} (hΦG : Φ ∈ G)
    (hcol : ∀ Y, ∀ P ∈ G,
      fockColHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) Y P ∈ G)
    (hcone : ∀ ν : I → ℤ, ν - lowestKType (fun a ↦ decide (s a = 1)) l ∉ rootCone l →
      ∀ P, IsKHighest (fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)))
        (fun a ↦ decide (s a = 1)) l (fun a ↦ (ν a : K) - γ + card I' / 2) P →
      ∀ X, fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) X P ∈ G)
    (hlower : ∀ a b, decide (s a = 1) = decide (s b = 1) → l b < l a → ∀ P,
      fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) (single b a 1) P ∈ G)
    (hdiag : ∀ a P,
      fockRowHom K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) (single a a 1) P -
        ((lowestKType (fun a ↦ decide (s a = 1)) l a : K) - γ + card I' / 2) • P ∈ G) :
    G = ⊤ := by
  suffices h : ∀ n : ℕ, ∀ j : ℤ, j < n → totalDegreeLE K j ≤ G from
    Submodule.eq_top_iff'.2 fun P ↦
      h (P.totalDegree + 1) P.totalDegree (by simp) (mem_totalDegreeLE_natCast.2 le_rfl)
  intro n
  induction n with
  | zero => exact fun j hj ↦ (totalDegreeLE_eq_bot hj).trans_le bot_le
  | succ n ih =>
    intro j hj
    by_contra hjG
    have ih' : ∀ k < j, totalDegreeLE K k ≤ G := fun k hk ↦ ih k (by push_cast at hj; omega)
    have : FiniteDimensional K (orthogonalDegreeLE j G) :=
      Submodule.finiteDimensional_of_le fun P hP ↦ (mem_orthogonalDegreeLE.1 hP).1
    -- a vector of the orthogonal complement killed by the compact raising operators of the columns
    obtain ⟨Q, hQ, hQ0, hraise⟩ := exists_mem_ne_zero_forall_map_single_eq_zero (l := m)
      (orthogonalDegreeLE_ne_bot hjG)
      (fun c ↦ mapsTo_fockColHom_single_orthogonalDegreeLE rfl (hcol _))
      (fun c d hcd _ ↦ mapsTo_fockColHom_single_orthogonalDegreeLE hcd (hcol _))
    -- it is a pre-joint harmonic
    have hhigh := isKHighest_fockRowHom_of_mem_orthogonalDegreeLE hQ hlower hdiag
    have hQcol : ∀ c d, decide (t c = 1) ≠ decide (t d = 1) →
        fockColLower K (fun a ↦ decide (s a = 1)) (fun c ↦ decide (t c = 1)) c d Q = 0 :=
      fun c d hcd ↦ fockColLower_eq_zero_of_mem_orthogonalDegreeLE ih' hQ hcd (hcol _ _)
    have hQrow := hm.fockRowLower_eq_zero_of_mem_orthogonalDegreeLE hgap ih' hQ hhigh hQcol
      fun a b _ hlt P hP ↦ hcone
        (lowestKType (fun a ↦ decide (s a = 1)) l + (Pi.single a 1 - Pi.single b 1))
        (by
          -- pairing with `-l` shows that the negative root `e a - e b` is outside the root cone
          rw [add_sub_cancel_left]
          intro h
          have hle : l b ≤ l a := by
            simpa [dotProduct_sub] using mem_rootCone.1 h (-l) fun _ _ ↦ neg_lt_neg
          exact hle.not_gt hlt)
        P (by
          convert hP using 2 with r
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
          push_cast
          ring) _
    -- so it is a multiple of `Φ`, hence lies in `G`
    obtain ⟨c, rfl⟩ := hm.exists_eq_smul_of_isPreJointHarmonic hgap
      ⟨hQ0, hQrow, hQcol, hhigh, hraise⟩ hΦ
    exact hQ0 (eq_zero_of_mem_orthogonalDegreeLE hQ (G.smul_mem c hΦG))

end TauCeti.DiscreteSeries
