/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RingTheory.MvPolynomial.Homogeneous.HilbertFunction
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Projective.ZeroLocus
public import TauCeti.RingTheory.MvPolynomial.ZeroDimensional.Multiplicity
import TauCeti.LinearAlgebra.Dimension.Monotone
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# The affine chart of a linear form

Let `I` be an ideal of `k[X_i : i ∈ σ]` and `ℓ` a linear form, that is, a form of degree `1`. The
quotient `k[X] ⧸ (I + (ℓ - 1))` is the coordinate ring of the zero set of `I` in the affine chart
`ℓ = 1`. In it `ℓ` becomes `1`, so the images of the forms of degree `s` increase with `s`, and
they exhaust the quotient. For finitely many variables over a field, this file compares its
dimension with the Hilbert function `H(I; ·)` of `I`:

* the dimension is at most every `c` with `H(I; s) ≤ c` for arbitrarily large `s`;
* for homogeneous `I`, it is the value of `H(I; s)` for all large `s` exactly when `I + (ℓ)`
  contains a power of the ideal of the variables.

By the projective weak Nullstellensatz, over an algebraically closed field the last condition holds
when `ℓ` vanishes at no projective zero of the homogeneous ideal `I`; the multiplicities of the
points of the chart then add up to `H(I; s)` for all large `s`. This is the count in Fulton's
proof of Bézout's theorem for plane curves, for an arbitrary homogeneous ideal and with a linear
form in the place of a coordinate.

## Main results

* `Ideal.IsHomogeneous.mem_sup_span_sub_one_iff`: over any commutative ring, a form `p` lies in
  `I + (ℓ - 1)` exactly when `ℓ ^ n * p` lies in the homogeneous ideal `I` for some `n`.
* `Ideal.monotone_hilbertFunction_of_sub_one_mem`,
  `Ideal.eventually_hilbertFunction_eq_iff_of_sub_one_mem`: the Hilbert function of an ideal `J`
  containing `ℓ - 1` is monotone, and it is eventually equal to `r` exactly when `k[X] ⧸ J` is
  finite-dimensional of dimension `r`.
* `Ideal.finite_quotient_and_finrank_le_of_frequently_hilbertFunction_le`: the bound.
* `Ideal.IsHomogeneous.eventually_hilbertFunction_eq_finrank_iff`: the criterion for equality.
* `Ideal.IsHomogeneous.eventually_hilbertFunction_eq_finrank_of_disjoint`,
  `Ideal.IsHomogeneous.eventually_finsum_pointMultiplicity_eq_hilbertFunction_of_disjoint`: the
  dimension and the sum of the multiplicities over an algebraically closed field.

## References

* W. Fulton, *Algebraic Curves*, 2008 edition, §5.3, proof of Bézout's theorem, Steps 1–3,
  pp. 57–58.
* Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>), files
  `POLY/Nullstellensatz/BezoutCount.lean` and `POLY/Nullstellensatz/CoprimeCurves.lean`, which
  treat the ideal of two relatively prime forms in three variables.
-/

public section

open MvPolynomial Filter

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Ideal

/-- **Forms in the ideal of a chart.** Let `I` be a homogeneous ideal and `ℓ` a linear form over a
commutative ring. A form `p` lies in `I + (ℓ - 1)` exactly when `I` contains the product of `p`
and some power of `ℓ`. -/
theorem IsHomogeneous.mem_sup_span_sub_one_iff {σ R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial σ R)} (hI : I.IsHomogeneous (homogeneousSubmodule σ R))
    {ℓ : MvPolynomial σ R} (hℓ : ℓ.IsHomogeneous 1) {p : MvPolynomial σ R} {d : ℕ}
    (hp : p.IsHomogeneous d) : p ∈ I ⊔ span {ℓ - 1} ↔ ∃ n, ℓ ^ n * p ∈ I := by
  constructor
  · intro h
    -- The map `φ : X i ↦ X i / ℓ` into the localization of `R[X] ⧸ I` away from `ℓ` multiplies the
    -- class of a form of degree `e` by `ℓ⁻ᵉ`, so it kills `I` and `ℓ - 1`.
    let A := Localization.Away (Quotient.mk I ℓ)
    let f : MvPolynomial σ R →+* A := (algebraMap _ A).comp (Quotient.mk I)
    let u : A := IsLocalization.Away.invSelf (Quotient.mk I ℓ)
    have hu : f ℓ * u = 1 := IsLocalization.Away.mul_invSelf (S := A) (Quotient.mk I ℓ)
    let φ : MvPolynomial σ R →+* A := eval₂Hom (f.comp C) fun i ↦ u * f (X i)
    have hφ {q : MvPolynomial σ R} {e : ℕ} (hq : q.IsHomogeneous e) : φ q = u ^ e * f q := by
      conv_rhs => rw [← eval₂_eta q, eval₂_comp_left]
      exact hq.eval₂_const_mul _ _ _
    have hle : I ⊔ span {ℓ - 1} ≤ RingHom.ker φ := by
      refine sup_le (fun q hq ↦ ?_) ((span_singleton_le_iff_mem _).2 ?_)
      · rw [RingHom.mem_ker, ← sum_homogeneousComponent q, map_sum]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [hφ (homogeneousComponent_isHomogeneous e q), RingHom.comp_apply,
          Quotient.eq_zero_iff_mem.2 (homogeneousComponent_mem_of_mem hI hq e), map_zero, mul_zero]
      · rw [RingHom.mem_ker, map_sub, map_one, hφ hℓ, pow_one, mul_comm, hu, sub_self]
    have h0 : f p = 0 := by
      rw [← one_mul (f p), ← one_pow d, ← hu, mul_pow, mul_assoc, ← hφ hp, hle h, mul_zero]
    obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (Quotient.mk I ℓ)
      (h0.trans (map_zero (algebraMap _ A)).symm)
    exact ⟨n, Quotient.eq_zero_iff_mem.1 (by rw [map_mul, map_pow, hn, mul_zero])⟩
  · rintro ⟨n, hn⟩
    -- Modulo `I + (ℓ - 1)` the polynomial `ℓ ^ n * p` is congruent to `p`.
    have hℓ1 : Quotient.mk (I ⊔ span {ℓ - 1}) ℓ = 1 := by
      rw [← map_one (Quotient.mk (I ⊔ span {ℓ - 1})), Quotient.eq]
      exact mem_sup_right (mem_span_singleton_self _)
    have h := Quotient.eq_zero_iff_mem.2 (mem_sup_left (T := span {ℓ - 1}) hn)
    rwa [map_mul, map_pow, hℓ1, one_pow, one_mul, Quotient.eq_zero_iff_mem] at h

variable {σ k : Type*} [Field k] [Finite σ] {I J : Ideal (MvPolynomial σ k)}
  {ℓ : MvPolynomial σ k}

/-- The Hilbert function of an ideal that contains `ℓ - 1` for a linear form `ℓ` is monotone. Such
an ideal is not homogeneous unless it is the unit ideal. -/
theorem monotone_hilbertFunction_of_sub_one_mem (hℓ : ℓ.IsHomogeneous 1) (hJ : ℓ - 1 ∈ J) :
    Monotone J.hilbertFunction := by
  intro s t hst
  rw [hilbertFunction_def, hilbertFunction_def]
  exact Submodule.finrank_mono (TauCeti.GradedAlgebra.monotone_quotientPiece_of_sub_one_mem
    ((mem_homogeneousSubmodule _ _).2 hℓ) hJ hst)

/-- Let `J` be an ideal, in finitely many variables, that contains `ℓ - 1` for a linear form `ℓ`.
The Hilbert function of `J` is eventually equal to `r` exactly when `k[X] ⧸ J` is
finite-dimensional of dimension `r`. -/
theorem eventually_hilbertFunction_eq_iff_of_sub_one_mem (hℓ : ℓ.IsHomogeneous 1)
    (hJ : ℓ - 1 ∈ J) {r : ℕ} :
    (∀ᶠ s in atTop, J.hilbertFunction s = r) ↔
      Module.Finite k (MvPolynomial σ k ⧸ J) ∧
        Module.finrank k (MvPolynomial σ k ⧸ J) = r := by
  simp only [hilbertFunction_def]
  exact (TauCeti.GradedAlgebra.monotone_quotientPiece_of_sub_one_mem
    ((mem_homogeneousSubmodule _ _).2 hℓ) hJ).eventually_finrank_eq_iff
    (TauCeti.GradedAlgebra.iSup_quotientPiece_eq_top _ J
      (DirectSum.Decomposition.isInternal (homogeneousSubmodule σ k)).submodule_iSup_eq_top)

/-- **The dimension of a chart is bounded by the Hilbert function.** Let `I ≤ J` be ideals, in
finitely many variables, such that `J` contains `ℓ - 1` for a linear form `ℓ`; for example
`J = I + (ℓ - 1)`. If `H(I; s) ≤ c` for arbitrarily large `s`, then `k[X] ⧸ J` is
finite-dimensional, of dimension at most `c`. Neither ideal needs to be homogeneous. -/
theorem finite_quotient_and_finrank_le_of_frequently_hilbertFunction_le
    (hℓ : ℓ.IsHomogeneous 1) (hJ : ℓ - 1 ∈ J) (hIJ : I ≤ J) {c : ℕ}
    (hc : ∃ᶠ s in atTop, I.hilbertFunction s ≤ c) :
    Module.Finite k (MvPolynomial σ k ⧸ J) ∧
      Module.finrank k (MvPolynomial σ k ⧸ J) ≤ c := by
  have hmono := monotone_hilbertFunction_of_sub_one_mem hℓ hJ
  have hle (s : ℕ) : J.hilbertFunction s ≤ c := by
    obtain ⟨t, hst, ht⟩ := frequently_atTop.1 hc s
    exact (hmono hst).trans ((hilbertFunction_antitone t hIJ).trans ht)
  obtain ⟨r, N, hr⟩ := converges_of_monotone_of_bounded hmono hle
  obtain ⟨hfin, hrank⟩ := (eventually_hilbertFunction_eq_iff_of_sub_one_mem hℓ hJ).1
    (eventually_atTop.2 ⟨N, hr⟩)
  exact ⟨hfin, hrank.trans_le (hr N le_rfl ▸ hle N)⟩

/-- If `I + (ℓ)` contains a power of the ideal of the variables, for a homogeneous ideal `I` and a
linear form `ℓ`, then from some degree `N` on the Hilbert function of `I` is constant and
multiplication by `ℓ` is injective modulo `I`. -/
private theorem IsHomogeneous.exists_forall_hilbertFunction_eq_and_mem_of_mul_mem
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hℓ : ℓ.IsHomogeneous 1) {r : ℕ}
    (hr : idealOfVars σ k ^ r ≤ I ⊔ span {ℓ}) :
    ∃ N, (∀ s, N ≤ s → I.hilbertFunction s = I.hilbertFunction N) ∧
      ∀ s, N ≤ s → ∀ p : MvPolynomial σ k, p.IsHomogeneous s → ℓ * p ∈ I → p ∈ I := by
  -- from degree `r` on, `H(I; s + 1) = H(I : ℓ; s) ≤ H(I; s)`, so `H(I; ·)` stabilizes
  have hstep (s : ℕ) (hs : r ≤ s) :
      I.hilbertFunction (s + 1) = (I.colon {ℓ}).hilbertFunction s := by
    have h0 : (I ⊔ span {ℓ}).hilbertFunction (1 + s) = 0 :=
      hilbertFunction_eq_zero_iff_pow_idealOfVars_le.2 ((pow_le_pow_right (by omega)).trans hr)
    rw [add_comm, ← hI.hilbertFunction_sup_span_singleton_add hℓ s, h0, zero_add]
  have hanti : Antitone fun s ↦ I.hilbertFunction (r + s) :=
    antitone_nat_of_succ_le fun s ↦ (hstep (r + s) (by omega)).trans_le
      (hilbertFunction_antitone _ le_colon)
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition hanti
  have hconst (s : ℕ) (hs : r + N ≤ s) : I.hilbertFunction s = I.hilbertFunction (r + N) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
    simpa only [add_assoc] using (hN (N + t) (by omega)).symm
  refine ⟨r + N, hconst, fun s hs p hp h ↦ ?_⟩
  -- the ideals `I` and `I : ℓ` have the same Hilbert function in degree `s`
  refine mem_of_le_of_hilbertFunction_eq_of_isHomogeneous (J := I.colon {ℓ}) le_colon ?_ hp ?_
  · rw [← hstep s (by omega), hconst s hs, hconst (s + 1) (by omega)]
  · rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]

/-- **The dimension of a chart and the Hilbert function.** Let `I` be a homogeneous ideal in
finitely many variables and `ℓ` a linear form. The Hilbert function of `I` is equal to the
dimension of `k[X] ⧸ (I + (ℓ - 1))` in all large degrees exactly when `I + (ℓ)` contains a power
of the ideal of the variables. In particular the Hilbert function of `I` is then eventually
constant, and the quotient is finite-dimensional by
`Ideal.finite_quotient_and_finrank_le_of_frequently_hilbertFunction_le`. -/
theorem IsHomogeneous.eventually_hilbertFunction_eq_finrank_iff
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hℓ : ℓ.IsHomogeneous 1) :
    (∀ᶠ s in atTop, I.hilbertFunction s =
        Module.finrank k (MvPolynomial σ k ⧸ (I ⊔ span {ℓ - 1}))) ↔
      ∃ r, idealOfVars σ k ^ r ≤ I ⊔ span {ℓ} := by
  have hJ : ℓ - 1 ∈ I ⊔ span {ℓ - 1} := mem_sup_right (mem_span_singleton_self _)
  have hadd (s : ℕ) := hI.hilbertFunction_sup_span_singleton_add hℓ s
  constructor
  · intro h
    obtain ⟨hfin, -⟩ := finite_quotient_and_finrank_le_of_frequently_hilbertFunction_le hℓ hJ
      le_sup_left (h.mono fun s hs ↦ hs.le).frequently
    have hJs := (eventually_hilbertFunction_eq_iff_of_sub_one_mem hℓ hJ).2 ⟨hfin, rfl⟩
    obtain ⟨s, ⟨hs, hs'⟩, hsJ⟩ := ((h.and ((tendsto_add_atTop_nat 1).eventually h)).and hJs).exists
    -- a form of degree `s` in `I : ℓ` lies in `I + (ℓ - 1)`, hence in `I`
    have hcolon : (I.colon {ℓ}).hilbertFunction s = I.hilbertFunction s := by
      rw [hilbertFunction_def, hilbertFunction_def]
      refine TauCeti.GradedAlgebra.finrank_quotientPiece_congr _ fun p hp ↦
        ⟨fun h ↦ ?_, fun h ↦ le_colon h⟩
      refine mem_of_le_of_hilbertFunction_eq_of_isHomogeneous le_sup_left (hs.trans hsJ.symm) hp ?_
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at h
      have := sub_mem (mem_sup_left (T := span {ℓ - 1}) h) (mul_mem_left _ p hJ)
      rwa [mul_sub_one, sub_sub_cancel] at this
    refine ⟨1 + s, hilbertFunction_eq_zero_iff_pow_idealOfVars_le.1 ?_⟩
    have := hadd s
    rw [add_comm s 1] at hs'
    omega
  · rintro ⟨r, hr⟩
    obtain ⟨N, hconst, hmul⟩ := hI.exists_forall_hilbertFunction_eq_and_mem_of_mul_mem hℓ hr
    have hpow (n : ℕ) : ∀ s, N ≤ s → ∀ p : MvPolynomial σ k, p.IsHomogeneous s →
        ℓ ^ n * p ∈ I → p ∈ I := by
      induction n with
      | zero => simp
      | succ n ih =>
        intro s hs p hp h
        rw [pow_succ, mul_assoc] at h
        exact hmul s hs p hp (ih (1 + s) (by omega) (ℓ * p) (hℓ.mul hp) h)
    have hIJ (s : ℕ) (hs : N ≤ s) :
        (I ⊔ span {ℓ - 1}).hilbertFunction s = I.hilbertFunction s := by
      rw [hilbertFunction_def, hilbertFunction_def]
      refine TauCeti.GradedAlgebra.finrank_quotientPiece_congr _ fun p hp ↦
        ⟨fun h ↦ ?_, fun h ↦ mem_sup_left h⟩
      obtain ⟨n, hn⟩ := (hI.mem_sup_span_sub_one_iff hℓ hp).1 h
      exact hpow n s hs p hp hn
    obtain ⟨-, hrank⟩ := (eventually_hilbertFunction_eq_iff_of_sub_one_mem hℓ hJ).1
      (eventually_atTop.2 ⟨N, fun s hs ↦ (hIJ s hs).trans (hconst s hs)⟩)
    exact eventually_atTop.2 ⟨N, fun s hs ↦ (hconst s hs).trans hrank.symm⟩

/-- **The dimension of a chart that contains all projective zeros.** Over an algebraically closed
field, let `I` be a homogeneous ideal in finitely many variables and `ℓ` a linear form that
vanishes at no projective zero of `I`. Then the dimension of `k[X] ⧸ (I + (ℓ - 1))` is the value
of the Hilbert function of `I` in all large degrees. -/
theorem IsHomogeneous.eventually_hilbertFunction_eq_finrank_of_disjoint [IsAlgClosed k]
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hℓ : ℓ.IsHomogeneous 1)
    (hd : Disjoint (TauCeti.projectiveZeroLocus I) (TauCeti.projectiveZeroLocus (span {ℓ}))) :
    ∀ᶠ s in atTop, I.hilbertFunction s =
      Module.finrank k (MvPolynomial σ k ⧸ (I ⊔ span {ℓ - 1})) := by
  have hsup : (I ⊔ span {ℓ}).IsHomogeneous (homogeneousSubmodule σ k) :=
    hI.sup (homogeneous_span _ _ (by rintro _ rfl; exact ⟨1, hℓ⟩))
  refine (hI.eventually_hilbertFunction_eq_finrank_iff hℓ).2
    ((TauCeti.projectiveZeroLocus_eq_empty_iff hsup).1
      (Set.eq_empty_of_forall_notMem fun p hp ↦ ?_))
  exact Set.disjoint_left.1 hd (TauCeti.projectiveZeroLocus_anti_mono le_sup_left hp)
    (TauCeti.projectiveZeroLocus_anti_mono le_sup_right hp)

/-- **The multiplicities in a chart that contains all projective zeros.** Over an algebraically
closed field, let `I` be a homogeneous ideal in finitely many variables and `ℓ` a linear form that
vanishes at no projective zero of `I`. Then the multiplicities of the points of `I + (ℓ - 1)`, the
zeros of `I` in the affine hyperplane `ℓ = 1`, add up to the value of the Hilbert function of `I`
in all large degrees. -/
theorem IsHomogeneous.eventually_finsum_pointMultiplicity_eq_hilbertFunction_of_disjoint
    [IsAlgClosed k] (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (hℓ : ℓ.IsHomogeneous 1)
    (hd : Disjoint (TauCeti.projectiveZeroLocus I) (TauCeti.projectiveZeroLocus (span {ℓ}))) :
    ∀ᶠ s in atTop, ∑ᶠ a ∈ zeroLocus k (I ⊔ span {ℓ - 1}),
      pointMultiplicity (I ⊔ span {ℓ - 1}) a = I.hilbertFunction s := by
  have h := hI.eventually_hilbertFunction_eq_finrank_of_disjoint hℓ hd
  obtain ⟨hfin, -⟩ := finite_quotient_and_finrank_le_of_frequently_hilbertFunction_le hℓ
    (mem_sup_right (mem_span_singleton_self _)) le_sup_left (h.mono fun s hs ↦ hs.le).frequently
  exact h.mono fun s hs ↦ (finsum_mem_pointMultiplicity_eq_finrank _).trans hs.symm

end Ideal
