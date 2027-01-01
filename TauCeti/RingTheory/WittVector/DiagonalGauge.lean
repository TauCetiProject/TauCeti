/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Isocrystal
public import TauCeti.RingTheory.Etale.FiniteEtaleSplit.Basic
public import TauCeti.RingTheory.Etale.Torsor.Tower.Colimit
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.RingTheory.WittVector.Complete
import TauCeti.RingTheory.AdicCompletion.DiagonalGauge
import TauCeti.RingTheory.Etale.ArtinSchreier
import TauCeti.RingTheory.Etale.Torsor.Tower.Canonical
import TauCeti.RingTheory.WittVector.FractionRing

/-!
# Diagonal Frobenius gauges over Witt vectors

Let `R` be a perfect ring of characteristic `p`, let `φ` be the Frobenius of `W(R)` and let `a ≥ 1`.
Consider a `φ ^ a`-semilinear map over `W(R)[1/p]`, or over a subring of it, with matrix `A D`,
where `D` is the diagonal matrix of the powers `p ^ d i`, `d i ∈ ℤ`, and `A` is a square matrix over
`W(R)` with `A ≡ 1` modulo `p`. This file proves that after a pro-finite étale extension the
matrix `A` can be removed: there are an `R`-algebra `S`, which is a union of faithfully flat finite
étale `R`-subalgebras, and `U ∈ GL_n(W(S))` with `U ≡ 1` modulo `p` and `U⁻¹ (A D) φ ^ a (U) = D`.
The union does not have to be completed, and one `S` serves for all `A`, `D` and `a`: one can take
the colimit of any finite étale torsor tower over `R` (`TauCeti.FiniteEtaleTorsorTower`). This is a
lemma of Kedlaya and Liu, who use it for matrices over their extended Robba rings, which are
subrings of `W(R)` and `W(R)[1/p]`.

For a point of `Spec R` with values in an algebraically closed field `k`, the base change of the
semilinear map to the fraction field `K(p, k)` of `W(k)` has the Newton slopes `d i`. Here a slope
is measured with respect to `φ ^ a` and `p`; in the normalization of Kedlaya and Liu, which
divides by `a` and changes the sign, the slopes are `-d i / a`.

## Main results

* `TauCeti.WittVector.exists_inv_mul_mul_map_eq_diagonal`: the gauge `U` over `W(S)` for a perfect
  ring `S` without nonsplit finite étale covers.
* `TauCeti.WittVector.exists_colim_inv_mul_mul_map_eq_diagonal`: over a perfect ring `R`, the gauge
  exists over the colimit of every finite étale torsor tower over `R`.
* `TauCeti.WittVector.exists_algebra_inv_mul_mul_map_eq_diagonal`: over a perfect ring
  `R`, the gauge exists over a union `S` of faithfully flat finite étale `R`-subalgebras.
* `TauCeti.WittVector.hasNewtonSlopes_mulVecSemilinear_mul_diagonal`: the Newton slopes at a
  geometric point.

## References

* K. S. Kedlaya and R. Liu, *Relative `p`-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 7.4.4.
-/

public section

open Function Matrix WittVector
open scoped Isocrystal

universe u v w

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime]

local notation "𝕎" => _root_.WittVector p

/-- If a matrix over `W(R)` reduces to `1` along `W(R) → R`, so does its image over `W(S)` under a
ring map `R → S`. -/
private theorem map_map_constantCoeff_eq_one {ι R S : Type*} [DecidableEq ι] [CommRing R]
    [CommRing S] (f : R →+* S) {A : Matrix ι ι (𝕎 R)} (hA : A.map constantCoeff = 1) :
    (A.map (_root_.WittVector.map f)).map constantCoeff = 1 := by
  have h : (A.map (_root_.WittVector.map f)).map constantCoeff = (A.map constantCoeff).map f := by
    ext i j
    simp
  rw [h, hA, Matrix.map_one f (map_zero f) (map_one f)]

/-- **Diagonal Frobenius gauge over a ring without nonsplit finite étale covers.** Let `S` be a
perfect ring of characteristic `p` without nonsplit finite étale covers and let `a ≠ 0`. Let `K` be
a `W(S)`-algebra in which the image `ϖ` of `p` is a unit, for instance `W(S)[1/p]`, with an
endomorphism `σ` compatible with `φ ^ a`. If `A` is a square matrix over `W(S)` with `A ≡ 1` modulo
`p` and `D` is the diagonal matrix with entries `p ^ d i`, `d i ∈ ℤ`, then `U⁻¹ (A D) σ(U) = D` for
some `U ∈ GL_n(W(S))` with `U ≡ 1` modulo `p`. -/
theorem exists_inv_mul_mul_map_eq_diagonal {ι : Type v} [Fintype ι] [DecidableEq ι] {S : Type u}
    [CommRing S] [CharP S p] [PerfectRing S p] [IsFiniteEtaleSplit S] {a : ℕ} (ha : a ≠ 0)
    {K : Type w} [CommRing K] [Algebra (𝕎 S) K] {σ : K →+* K}
    (hσ : ∀ x, σ (algebraMap (𝕎 S) K x) = algebraMap (𝕎 S) K (frobenius^[a] x))
    {ϖ : Kˣ} (hϖ : (ϖ : K) = p) {A : Matrix ι ι (𝕎 S)} (hA : A.map constantCoeff = 1)
    (d : ι → ℤ) :
    ∃ U : GL ι (𝕎 S), U.val.map constantCoeff = 1 ∧
      (GeneralLinearGroup.map (algebraMap (𝕎 S) K) U)⁻¹.val *
          (A.map (algebraMap (𝕎 S) K) * diagonal fun i ↦ ((ϖ ^ d i : Kˣ) : K)) *
        (GeneralLinearGroup.map (algebraMap (𝕎 S) K) U).val.map σ =
      diagonal fun i ↦ ((ϖ ^ d i : Kˣ) : K) := by
  -- modulo `p`, the endomorphism `φ ^ a` is `x ↦ x ^ p ^ a`
  have hφ (x : 𝕎 S) : constantCoeff ((WittVector.frobenius ^ a : 𝕎 S →+* 𝕎 S) x) =
      constantCoeff x ^ p ^ a := by
    rw [RingHom.coe_pow, constantCoeff_apply, iterate_frobenius_coeff, constantCoeff_apply]
  refine IsAdicComplete.exists_inv_mul_mul_map_eq_diagonal (π := (p : 𝕎 S))
    (φ := WittVector.frobenius ^ a) ker_constantCoeff (map_natCast _ p) (fun b ↦ ?_) (fun b ↦ ?_)
    (fun x ↦ by rw [hσ, RingHom.coe_pow]) (hϖ.trans (map_natCast _ p).symm) hA d
  · obtain ⟨y, rfl⟩ := (bijective_iterateFrobenius (R := S) (p := p) (n := a)).2 b
    exact ⟨teichmuller p y, by
      simp only [hφ, constantCoeff_apply, teichmuller_coeff_zero, iterateFrobenius_def]⟩
  · have hq : ((p ^ a : ℕ) : S) = 0 := by simp [ha]
    obtain ⟨y, hy⟩ := IsFiniteEtaleSplit.exists_pow_sub_self_eq hq (-b)
    exact ⟨teichmuller p y, by
      simp only [map_sub, hφ, constantCoeff_apply, teichmuller_coeff_zero]
      rw [← neg_sub, hy, neg_neg]⟩

/-- **Diagonal Frobenius gauge over a finite étale torsor tower.** Let `R` be a perfect ring of
characteristic `p` and let `S = T.colim` be the colimit of a finite étale torsor tower `T` over `R`.
Let `a ≠ 0`, let `K` be a `W(S)`-algebra in which the image `ϖ` of `p` is a unit, for instance
`W(S)[1/p]`, and let `σ` be an endomorphism of `K` compatible with `φ ^ a`. If `A` is a square
matrix over `W(R)` with `A ≡ 1` modulo `p` and `D` is the diagonal matrix with entries `p ^ d i`,
`d i ∈ ℤ`, then `U⁻¹ (A D) σ(U) = D` for some `U ∈ GL_n(W(S))` with `U ≡ 1` modulo `p`.

The ring `S` is perfect by `TauCeti.FiniteEtaleTorsorTower.perfectRing_colim`, and it is a union of
faithfully flat finite étale `R`-subalgebras by
`TauCeti.FiniteEtaleTorsorTower.exists_subalgebra_of_finite`. -/
theorem exists_colim_inv_mul_mul_map_eq_diagonal {ι : Type v} [Fintype ι] [DecidableEq ι]
    {R : Type u} [CommRing R] [CharP R p] [PerfectRing R p] (T : FiniteEtaleTorsorTower R) {a : ℕ}
    (ha : a ≠ 0) {K : Type w} [CommRing K] [Algebra (𝕎 T.colim) K] {σ : K →+* K}
    (hσ : ∀ x, σ (algebraMap (𝕎 T.colim) K x) = algebraMap (𝕎 T.colim) K (frobenius^[a] x))
    {ϖ : Kˣ} (hϖ : (ϖ : K) = p) {A : Matrix ι ι (𝕎 R)} (hA : A.map constantCoeff = 1)
    (d : ι → ℤ) :
    ∃ U : GL ι (𝕎 T.colim), U.val.map constantCoeff = 1 ∧
      (GeneralLinearGroup.map (algebraMap (𝕎 T.colim) K) U)⁻¹.val *
          ((A.map (_root_.WittVector.map (algebraMap R T.colim))).map (algebraMap _ K) *
            diagonal fun i ↦ ((ϖ ^ d i : Kˣ) : K)) *
        (GeneralLinearGroup.map (algebraMap (𝕎 T.colim) K) U).val.map σ =
      diagonal fun i ↦ ((ϖ ^ d i : Kˣ) : K) := by
  have : CharP T.colim p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R T.colim) p
  have := T.perfectRing_colim p (CharP.cast_eq_zero R p)
  exact exists_inv_mul_mul_map_eq_diagonal ha hσ hϖ (map_map_constantCoeff_eq_one _ hA) d

variable (p) in
/-- **Diagonal Frobenius gauge normal form.** Let `R` be a perfect ring of characteristic `p`. There
is a perfect `R`-algebra `S` of characteristic `p` which is a union of faithfully flat finite étale
`R`-subalgebras, in the sense that every finite subset of `S` lies in one of them, such that the
following holds. Let `a ≠ 0`, let `K` be a `W(S)`-algebra in which the image `ϖ` of `p` is a unit,
for instance `W(S)[1/p]`, and let `σ` be an endomorphism of `K` compatible with `φ ^ a`. If `A` is
a square matrix over `W(R)` with `A ≡ 1` modulo `p` and `D` is the diagonal matrix with entries
`p ^ d i`, `d i ∈ ℤ`, then `U⁻¹ (A D) σ(U) = D` for some `U ∈ GL_n(W(S))` with `U ≡ 1` modulo `p`.

The algebra `S` is chosen before `ι`, `a`, `K`, `A` and `D`, and it need not be completed. It is the
colimit of a finite étale torsor tower over `R`. To use one and the same `S` for `ι` and `K` in
several universes, or to use the tower, fix a tower and apply
`TauCeti.WittVector.exists_colim_inv_mul_mul_map_eq_diagonal`. -/
theorem exists_algebra_inv_mul_mul_map_eq_diagonal (R : Type u) [CommRing R] [CharP R p]
    [PerfectRing R p] :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : CharP S p) (_ : PerfectRing S p),
      (∀ s : Set S, s.Finite → ∃ B : Subalgebra R S, s ⊆ B ∧ Algebra.Etale R B ∧
        Module.Finite R B ∧ Module.FaithfullyFlat R B) ∧
      ∀ {ι : Type v} [Fintype ι] [DecidableEq ι] {a : ℕ} {K : Type w} [CommRing K]
        [Algebra (𝕎 S) K] {σ : K →+* K} {ϖ : Kˣ}
        {A : Matrix ι ι (𝕎 R)} (d : ι → ℤ), a ≠ 0 →
        (∀ x, σ (algebraMap (𝕎 S) K x) = algebraMap _ K (frobenius^[a] x)) →
        (ϖ : K) = p → A.map constantCoeff = 1 →
        ∃ U : GL ι (𝕎 S), U.val.map constantCoeff = 1 ∧
          (GeneralLinearGroup.map (algebraMap _ K) U)⁻¹.val *
              ((A.map (_root_.WittVector.map (algebraMap R S))).map (algebraMap _ K) *
                diagonal fun i ↦ ((ϖ ^ d i : Kˣ) : K)) *
            (GeneralLinearGroup.map (algebraMap _ K) U).val.map σ =
          diagonal fun i ↦ ((ϖ ^ d i : Kˣ) : K) := by
  obtain ⟨T⟩ := FiniteEtaleTorsorTower.nonempty_tower R
  have hchar : CharP T.colim p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective R T.colim) p
  have hperf := T.perfectRing_colim p (CharP.cast_eq_zero R p)
  refine ⟨T.colim, inferInstance, inferInstance, hchar, hperf,
    fun s hs ↦ T.exists_subalgebra_of_finite hs, fun d ha hσ hϖ hA ↦
      exists_colim_inv_mul_mul_map_eq_diagonal T ha hσ hϖ hA d⟩

/-- **Newton slopes at a geometric point.** Let `f : R → k` be a ring map to an algebraically closed
field of characteristic `p`, let `A` be a square matrix over `W(R)` whose reduction along
`W(R) → R` is `1`, that is, `A ≡ 1` modulo `p` if `R` is perfect of characteristic `p`, let
`d i ∈ ℤ`, and let `a ≠ 0`. The `φ ^ a`-semilinear map over `K(p, k) = W(k)[1/p]` whose matrix is
the image of `A D`, where `D` is the diagonal matrix with entries `p ^ d i`, has the Newton slopes
`d i` with respect to `p`. -/
theorem hasNewtonSlopes_mulVecSemilinear_mul_diagonal {ι : Type v} [Fintype ι] [DecidableEq ι]
    {R k : Type*} [CommRing R] [Field k] [IsAlgClosed k] [CharP k p] (f : R →+* k) {a : ℕ}
    (ha : a ≠ 0) {A : Matrix ι ι (𝕎 R)} (hA : A.map constantCoeff = 1) (d : ι → ℤ) :
    (((A.map (_root_.WittVector.map f)).map (algebraMap (𝕎 k) K(p, k)) *
        diagonal fun i ↦ (p : K(p, k)) ^ d i).mulVecSemilinear
      (φ(p, k) ^ a)).HasNewtonSlopes (p : K(p, k)) fun i ↦ (d i : ℚ) := by
  have hp := (_root_.WittVector.FractionRing.isUniformizer_natCast p k).ne_zero
  obtain ⟨U, -, hU⟩ := exists_inv_mul_mul_map_eq_diagonal (K := K(p, k)) (ϖ := .mk0 _ hp)
    (σ := φ(p, k) ^ a) ha (fun x ↦ by
      rw [RingHom.coe_pow]
      -- `φ(p, k)` is by definition the ring map underlying `FractionRing.frobenius p k`
      exact _root_.WittVector.FractionRing.iterate_frobenius_algebraMap a x) rfl
    (map_map_constantCoeff_eq_one f hA) d
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0] at hU
  exact hasNewtonSlopes_mulVecSemilinear_of_inv_mul_mul_map_eq_diagonal hU

end TauCeti.WittVector
