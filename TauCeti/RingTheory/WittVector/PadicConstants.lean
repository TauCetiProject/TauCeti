/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.WittVector.Compare
public import TauCeti.FieldTheory.Finite.FrobeniusFixed
public import TauCeti.RingTheory.WittVector.Frobenius.Basic
public import TauCeti.RingTheory.WittVector.Ideal.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# `p`-adic and finite constants in Witt vectors

Let `k` be a domain of characteristic `p` (for instance a field). The inclusion `𝔽_p ⊆ k`
induces a ring homomorphism `ι_k : ℤ_[p] ≅ W(𝔽_p) → W(k)`, the *`p`-adic constants* of
`W(k)`. It is injective, natural in `k`, and its image is exactly the subring of Witt vectors
fixed by the Witt-vector Frobenius `σ`: since `σ` raises every Witt coordinate to its `p`-th
power, `σ x = x` says that every coordinate of `x` is a root of `X ^ p - X`, that is, lies in
`𝔽_p`.

For every ring `k` of characteristic `p`, reduction gives canonical finite constants
`ℤ/p^n → W(k)/p^n`. This map is injective because the `p`-adic constants reflect divisibility
by `p^n`, and its image is fixed by the induced Witt Frobenius.

As an application, if a matrix `T` over `W(k)` is conjugate to `σ(T)` over some faithful
`W(k)`-algebra `L` (for instance `L = W(k)[1/p]`), then its characteristic polynomial is fixed by
`σ` coefficientwise and so descends to a unique monic polynomial over `ℤ_[p]` of the same degree.
For a Dieudonné module over `𝔽_{p^a}` that is free over `W(𝔽_{p^a})`, the matrix `T` of the
linear map `F^a` satisfies this hypothesis with `B` the matrix of `F`, so the characteristic
polynomial of `F^a` has coefficients in `ℤ_p`.

## Main definitions and results

* `TauCeti.WittVector.padicConstants p k`: the homomorphism `ι_k : ℤ_[p] →+* W(k)`, with
  `TauCeti.WittVector.padicConstants_injective`, uniqueness
  (`TauCeti.WittVector.ringHom_eq_padicConstants`,
  `TauCeti.WittVector.algebraMap_eq_padicConstants`), naturality
  `TauCeti.WittVector.map_padicConstants` and the identification
  `TauCeti.WittVector.padicConstants_zmod` of `ι_{𝔽_p}` with `W(𝔽_p) ≅ ℤ_[p]`.
* `TauCeti.WittVector.isHausdorff_span_p`, `TauCeti.WittVector.isHausdorff_ker_constantCoeff`:
  `W(k)` is separated for `(p)` and for the ideal `V(W(k))` of Witt vectors with vanishing `0`-th
  coordinate, as `V(W(k)) ^ (n + 1) ⊆ (p ^ n)`
  (`TauCeti.WittVector.ker_constantCoeff_pow_succ_le`). So the primes of `W(k)` containing `p` come
  from primes of `k` (`TauCeti.WittVector.zeroLocus_p_subset_range_comap_constantCoeff`), and a
  family of ring maps `k → S x` that is jointly surjective on spectra gives maps `W(k) → W(S x)`
  whose images on spectra cover these primes
  (`TauCeti.WittVector.zeroLocus_p_subset_iUnion_range_comap_map`).
* `TauCeti.WittVector.frobeniusSubId`: the `ℤ_[p]`-linear endomorphism `φ - id` on `W(k)`.
* `TauCeti.WittVector.constantsMod`: the canonical finite constants `ℤ/p^n → W(k)/p^n`, with
  reduction formula `TauCeti.WittVector.constantsMod_toZModPow` and Frobenius invariance
  `TauCeti.WittVector.frobeniusMod_constantsMod`.
* `TauCeti.WittVector.padicConstants_mem_span_pow_iff`: the `p`-adic constants reflect
  divisibility by `p^n`, yielding `TauCeti.WittVector.constantsMod_injective`.
* `TauCeti.WittVector.toZModPow_equiv`: reducing `equiv p x ∈ ℤ_[p]` modulo `p ^ n` is
  truncating `x` to length `n`.
* `TauCeti.WittVector.truncate_padicConstants_eq_iff`: two `p`-adic constants agree at length
  `n` exactly when they agree modulo `p^n` in `ℤ_[p]`.
* `TauCeti.WittVector.frobenius_eq_self_iff` and `TauCeti.WittVector.range_padicConstants`:
  the Frobenius-fixed Witt vectors are exactly the `p`-adic constants.
* `TauCeti.WittVector.map_frobenius_eq_self_iff_mem_lifts`: the same for polynomials.
* `TauCeti.WittVector.exists_padic_charpoly`: the characteristic polynomial of a matrix that is
  `σ`-conjugation invariant over a faithful `W(k)`-algebra descends uniquely to a monic polynomial
  over `ℤ_[p]` of the same degree.

## References

* R. Lipnowski and J. Tsimerman, *How large is A_g(𝔽_q)?*, Duke Math. J. 167 (2018),
  arXiv:1511.02212, §§2–3: the Dieudonné modules with `W(𝔽_q)`-coefficients in which these
  statements are used.
-/

public section

noncomputable section

open scoped Polynomial

namespace TauCeti.WittVector

open _root_.WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]

local notation "𝕎" => _root_.WittVector p

/-- The *`p`-adic constants* `ι_k : ℤ_[p] →+* W(k)` of the Witt vectors of a ring `k` of
characteristic `p`: the identification `ℤ_[p] ≅ W(𝔽_p)` followed by the map of Witt vectors
induced by `𝔽_p → k`. -/
def padicConstants : ℤ_[p] →+* 𝕎 k :=
  (map (ZMod.castHom dvd_rfl k)).comp (equiv p).symm.toRingHom

variable {p k}

/-- The `p`-adic constant of `z` is the image under `W(𝔽_p → k)` of the Witt vector over `𝔽_p`
corresponding to `z`. -/
theorem padicConstants_apply (z : ℤ_[p]) :
    padicConstants p k z = map (ZMod.castHom dvd_rfl k) ((equiv p).symm z) := by
  rw [padicConstants, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- The `p`-adic constants of `W(𝔽_p)` are the identification `ℤ_[p] ≅ W(𝔽_p)` itself. -/
@[simp]
theorem padicConstants_zmod (z : ℤ_[p]) : padicConstants p (ZMod p) z = (equiv p).symm z := by
  rw [padicConstants_apply, RingHom.ext_zmod (ZMod.castHom dvd_rfl (ZMod p)) (RingHom.id _), map_id,
    RingHom.id_apply]

/-- The `p`-adic constants are natural in the ring of coefficients. -/
@[simp]
theorem map_padicConstants {k' : Type*} [CommRing k'] [CharP k' p] (f : k →+* k')
    (z : ℤ_[p]) : map f (padicConstants p k z) = padicConstants p k' z := by
  refine ext fun n ↦ ?_
  simp only [padicConstants_apply, map_coeff]
  rw [← RingHom.comp_apply, RingHom.ext_zmod (f.comp (ZMod.castHom dvd_rfl k))
    (ZMod.castHom dvd_rfl k')]

/-- The `p`-adic constants of a ring of characteristic `p` are injective. -/
theorem padicConstants_injective : Function.Injective (padicConstants p k) :=
  fun _ _ h ↦ (equiv p).symm.injective <| map_injective _ (ZMod.castHom_injective k) <| by
    simpa only [padicConstants_apply] using h

/-- The image of the `p`-adic constants consists of the Witt vectors all of whose coordinates lie
in the prime subring `𝔽_p`. -/
theorem range_padicConstants_eq_range_map :
    Set.range (padicConstants p k) = Set.range (map (ZMod.castHom dvd_rfl k)) := by
  rw [← (equiv p).symm.surjective.range_comp]
  exact congrArg Set.range (funext padicConstants_apply)

/-- The `p`-adic constants are fixed by the Witt-vector Frobenius. -/
@[simp]
theorem frobenius_padicConstants (z : ℤ_[p]) :
    frobenius (padicConstants p k z) = padicConstants p k z := by
  rw [frobenius_eq_self_iff_forall_coeff]
  intro n
  rw [padicConstants_apply, map_coeff, ← map_pow, ZMod.pow_card]

/-- `W(k)` is `p`-adically separated for any commutative ring `k` of characteristic `p`. -/
instance isHausdorff_span_p : IsHausdorff (Ideal.span {(p : 𝕎 k)}) (𝕎 k) where
  haus' x hx := by
    ext n
    have hmem : x ∈ Ideal.span {(p : 𝕎 k)} ^ (n + 1) := by
      simpa [SModEq.zero, smul_eq_mul, Ideal.mul_top] using hx (n + 1)
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hmem
    obtain ⟨u, rfl⟩ := hmem
    rw [mul_comm, zero_coeff]
    exact mul_pow_charP_coeff_zero u (Nat.lt_succ_self n)

omit [CharP k p] in
/-- The `(n + 1)`-st power of the ideal `V(𝕎 k)` of Witt vectors with vanishing `0`-th coordinate is
contained in `(p ^ n)`. -/
theorem ker_constantCoeff_pow_succ_le (n : ℕ) :
    RingHom.ker (constantCoeff : 𝕎 k →+* k) ^ (n + 1) ≤ Ideal.span {(p : 𝕎 k) ^ n} := by
  set I := RingHom.ker (constantCoeff : 𝕎 k →+* k)
  have hV {x : 𝕎 k} (hx : x ∈ I) : ∃ y, verschiebung y = x :=
    ⟨_, (eq_iterate_verschiebung (n := 1) fun i hi ↦ by
      rwa [Nat.lt_one_iff.mp hi, ← constantCoeff_apply, ← RingHom.mem_ker]).symm⟩
  have hI : I * I ≤ Ideal.span {(p : 𝕎 k)} * I := by
    refine Ideal.mul_le.mpr fun x hx y hy ↦ ?_
    obtain ⟨a, rfl⟩ := hV hx
    obtain ⟨b, rfl⟩ := hV hy
    rw [verschiebung_mul_verschiebung]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _)
      (RingHom.mem_ker.mpr <| by rw [constantCoeff_apply, verschiebung_coeff_zero])
  have hpow : I ^ (n + 1) ≤ Ideal.span {(p : 𝕎 k)} ^ n * I := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc I ^ (n + 1 + 1) ≤ Ideal.span {(p : 𝕎 k)} ^ n * I * I := by
            rw [pow_succ]; exact Ideal.mul_mono_left ih
        _ ≤ Ideal.span {(p : 𝕎 k)} ^ (n + 1) * I := by
            rw [mul_assoc, pow_succ, mul_assoc]; exact Ideal.mul_mono_right hI
  exact hpow.trans (Ideal.mul_le_left.trans (Ideal.span_singleton_pow _ _).le)

omit [CharP k p] in
/-- Every prime of `W(k)` containing `p` is the preimage of a prime of `k` under the zeroth
coordinate `W(k) → k`, for any commutative ring `k`. -/
theorem zeroLocus_p_subset_range_comap_constantCoeff :
    PrimeSpectrum.zeroLocus {(p : 𝕎 k)} ⊆
      Set.range (PrimeSpectrum.comap (constantCoeff : 𝕎 k →+* k)) := by
  intro P hP
  rw [range_comap_of_surjective _ _ (constantCoeff_surjective p)]
  refine P.isPrime.le_of_pow_le ((ker_constantCoeff_pow_succ_le 1).trans ?_)
  rwa [pow_one, Ideal.span_le]

omit [CharP k p] in
/-- If a family of ring maps `φ x : k → S x` is jointly surjective on spectra, then every prime of
`W(k)` containing `p` is the preimage of a prime of some `W(S x)` under `W(φ x)`. -/
theorem zeroLocus_p_subset_iUnion_range_comap_map {X : Type*} {S : X → Type*}
    [∀ x, CommRing (S x)] (φ : ∀ x, k →+* S x)
    (hφ : ⋃ x, Set.range (PrimeSpectrum.comap (φ x)) = Set.univ) :
    PrimeSpectrum.zeroLocus {(p : 𝕎 k)} ⊆
      ⋃ x, Set.range (PrimeSpectrum.comap (map (φ x) : 𝕎 k →+* 𝕎 (S x))) := by
  intro P hP
  obtain ⟨q, rfl⟩ := zeroLocus_p_subset_range_comap_constantCoeff hP
  obtain ⟨x, q', rfl⟩ := Set.mem_iUnion.1 (hφ.symm ▸ Set.mem_univ q)
  refine Set.mem_iUnion.2 ⟨x, q'.comap constantCoeff, ?_⟩
  have hcomp : (constantCoeff (p := p)).comp (map (φ x)) = (φ x).comp constantCoeff :=
    RingHom.ext fun a ↦ by simp only [RingHom.comp_apply, constantCoeff_apply, map_coeff]
  rw [← PrimeSpectrum.comap_comp_apply, ← PrimeSpectrum.comap_comp_apply, hcomp]

variable (p k) in
/-- In characteristic `p`, the `0`-th coordinate of `p : 𝕎 k` vanishes. -/
theorem natCast_mem_ker_constantCoeff :
    (p : 𝕎 k) ∈ RingHom.ker (constantCoeff : 𝕎 k →+* k) := by
  rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]

/-- In characteristic `p`, `𝕎 k` is separated for the ideal of Witt vectors with vanishing `0`-th
coordinate. For `k` perfect this ideal is `(p)`. -/
instance isHausdorff_ker_constantCoeff :
    IsHausdorff (RingHom.ker (constantCoeff : 𝕎 k →+* k)) (𝕎 k) where
  haus' x hx := by
    refine IsHausdorff.haus (I := Ideal.span {(p : 𝕎 k)}) inferInstance x fun n ↦ ?_
    have h := hx (n + 1)
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top] at h ⊢
    rw [Ideal.span_singleton_pow]
    exact ker_constantCoeff_pow_succ_le n h

/-- Any ring homomorphism `ℤ_[p] →+* W(k)` equals `padicConstants p k`. -/
theorem ringHom_eq_padicConstants (f : ℤ_[p] →+* 𝕎 k) : f = padicConstants p k :=
  PadicInt.ringHom_eq_of_isHausdorff f (padicConstants p k)

/-- Every `ℤ_[p]`-algebra structure on `W(k)` has structure map equal to `padicConstants p k`. -/
@[simp]
theorem algebraMap_eq_padicConstants [Algebra ℤ_[p] (𝕎 k)] :
    algebraMap ℤ_[p] (𝕎 k) = padicConstants p k :=
  ringHom_eq_padicConstants (algebraMap ℤ_[p] (𝕎 k))

/-- The `ℤ_[p]`-linear endomorphism `φ - id` on `W(k)`. -/
def frobeniusSubId (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [CharP k p]
    [Algebra ℤ_[p] (_root_.WittVector p k)] :
    Module.End ℤ_[p] (_root_.WittVector p k) :=
  (_root_.WittVector.frobeniusAlgHom (R := ℤ_[p]) (K := k) fun z ↦ by
    rw [algebraMap_eq_padicConstants, frobenius_padicConstants]).toLinearMap - LinearMap.id

@[simp]
theorem frobeniusSubId_apply [Algebra ℤ_[p] (𝕎 k)] (w : 𝕎 k) :
    frobeniusSubId p k w = _root_.WittVector.frobenius w - w := by
  simp [frobeniusSubId]

section FiniteConstants

variable (p k)

local notation "W" => _root_.WittVector p k

/-- The canonical finite constants `ℤ/p^n → W(k)/p^n`, obtained by reducing the p-adic constants.
This definition also applies to `n = 0`. -/
def constantsMod (n : ℕ) : ZMod (p ^ n) →+* W ⧸ Ideal.span {(p : W) ^ n} :=
  (Ideal.Quotient.lift (RingHom.ker (PadicInt.toZModPow n))
    ((Ideal.Quotient.mk _).comp (padicConstants p k)) <| by
      intro z hz
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hz
      simpa only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, map_pow, map_natCast] using
        map_dvd (padicConstants p k) hz).comp
    (RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective (PadicInt.toZModPow n))).symm.toRingHom

/-- Finite constants commute with reduction of p-adic integers. -/
@[simp]
theorem constantsMod_toZModPow (n : ℕ) (z : ℤ_[p]) :
    constantsMod p k n (PadicInt.toZModPow n z) =
      Ideal.Quotient.mk _ (padicConstants p k z) := by
  simp [constantsMod, RingHom.quotientKerEquivOfSurjective_symm_apply,
    Ideal.Quotient.lift_mk]

/-- Frobenius fixes the canonical finite constants. -/
@[simp]
theorem frobeniusMod_constantsMod (n : ℕ) (z : ZMod (p ^ n)) :
    frobeniusMod p k n (constantsMod p k n z) = constantsMod p k n z := by
  obtain ⟨z, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) z
  simp

variable {p k}

/-- A p-adic constant is divisible by `p^n` in `W(k)` exactly when it is divisible by `p^n`
in `ℤ_p`. -/
theorem padicConstants_mem_span_pow_iff (n : ℕ) (z : ℤ_[p]) :
    padicConstants p k z ∈ Ideal.span {(p : W) ^ n} ↔
      z ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
  constructor
  · intro hz
    have he : (equiv p).symm z ∈ Ideal.span {(p : _root_.WittVector p (ZMod p)) ^ n} := by
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
      rw [mem_span_p_pow_iff_le_coeff_eq_zero]
      intro i hi
      apply ZMod.castHom_injective k
      have hz := mul_pow_charP_coeff_zero u hi
      rw [hu] at hz
      simpa only [padicConstants_apply, map_coeff, map_zero] using hz
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp he
    rw [Ideal.mem_span_singleton]
    exact ⟨equiv p y, by simpa using congrArg (equiv p) hy⟩
  · intro hz
    simpa only [Ideal.mem_span_singleton, map_pow, map_natCast] using
      map_dvd (padicConstants p k) (Ideal.mem_span_singleton.mp hz)

omit [CharP k p] in
/-- Reducing the `p`-adic integer of a Witt vector over `𝔽_p` modulo `p ^ n` is the same as
truncating the Witt vector to length `n`, read in `ZMod (p ^ n)`. -/
theorem toZModPow_equiv (n : ℕ) (x : 𝕎 (ZMod p)) :
    PadicInt.toZModPow n (equiv p x) =
      (TruncatedWittVector.zmodEquivTrunc p n).symm (truncate n x) := by
  -- `equiv p` is `toPadicInt p = PadicInt.lift (toZModPow_compat p)`, and `toZModPow p n` is
  -- `(zmodEquivTrunc p n).symm` composed with `truncate n`.
  simp only [equiv, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [toPadicInt, ← RingHom.comp_apply, PadicInt.lift_spec, toZModPow, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- Two `p`-adic constants of a ring of characteristic `p` agree at length `n` exactly when the
`p`-adic integers agree modulo `p ^ n`. -/
theorem truncate_padicConstants_eq_iff (n : ℕ) {z z' : ℤ_[p]} :
    truncate n (padicConstants p k z) = truncate n (padicConstants p k z') ↔
      PadicInt.toZModPow n z = PadicInt.toZModPow n z' := by
  have key (w : ℤ_[p]) : PadicInt.toZModPow n w =
      (TruncatedWittVector.zmodEquivTrunc p n).symm (truncate n ((equiv p).symm w)) := by
    rw [← toZModPow_equiv, RingEquiv.apply_symm_apply]
  simp only [key, (TruncatedWittVector.zmodEquivTrunc p n).symm.injective.eq_iff,
    padicConstants_apply, ← TruncatedWittVector.map_wittVector_truncate,
    (TruncatedWittVector.map_injective n _ (ZMod.castHom_injective k)).eq_iff]

/-- Over a ring of characteristic `p`, the finite constants embed in `W(k)/p^n`. -/
theorem constantsMod_injective (n : ℕ) :
    Function.Injective (constantsMod p k n) := by
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  obtain ⟨z, rfl⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow n) z
  rw [constantsMod_toZModPow, Ideal.Quotient.eq_zero_iff_mem,
    padicConstants_mem_span_pow_iff] at hz
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker] at hz

end FiniteConstants

variable [IsDomain k]

/-- **Frobenius-fixed Witt vectors are the `p`-adic integers.** Over a domain `k` of
characteristic `p`, a Witt vector is fixed by the Witt-vector Frobenius if and only if it is a
`p`-adic constant. The constant is unique by `TauCeti.WittVector.padicConstants_injective`. -/
theorem frobenius_eq_self_iff {x : 𝕎 k} :
    frobenius x = x ↔ x ∈ Set.range (padicConstants p k) := by
  let := ZMod.algebra k p
  rw [frobenius_eq_self_iff_forall_coeff, range_padicConstants_eq_range_map, mem_range_map_iff]
  refine forall_congr' fun n ↦ ?_
  have h := FiniteField.pow_card_eq_self_iff_mem_range_algebraMap (K := ZMod p) (x.coeff n)
  rwa [ZMod.card, RingHom.ext_zmod (algebraMap (ZMod p) k) (ZMod.castHom dvd_rfl k)] at h

/-- Over a domain of characteristic `p`, the subring of Frobenius-fixed Witt vectors is the image
of the `p`-adic constants. -/
theorem range_padicConstants :
    (padicConstants p k).range = (frobenius : 𝕎 k →+* 𝕎 k).eqLocus (RingHom.id _) := by
  ext x
  simp [frobenius_eq_self_iff]

/-- A polynomial over `W(k)` is fixed coefficientwise by the Witt-vector Frobenius if and only if
it comes from a polynomial over `ℤ_[p]` along the `p`-adic constants. -/
theorem map_frobenius_eq_self_iff_mem_lifts {f : (𝕎 k)[X]} :
    f.map (frobenius : 𝕎 k →+* 𝕎 k) = f ↔ f ∈ Polynomial.lifts (padicConstants p k) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  refine ⟨fun h n ↦ ?_, fun h ↦ ?_⟩
  · rw [← frobenius_eq_self_iff, ← Polynomial.coeff_map, h]
  · ext n : 2
    rw [Polynomial.coeff_map]
    exact frobenius_eq_self_iff.mpr (h n)

/-- **The characteristic polynomial of a `σ`-conjugation-invariant matrix descends to `ℤ_[p]`.**
Let `k` be a domain of characteristic `p` and `L` a faithful `W(k)`-algebra (for instance
`W(k)[1/p]`). If a square matrix `T` over `W(k)` satisfies `T = B σ(T) B⁻¹` over `L` for an
invertible matrix `B`, then its characteristic polynomial is the image of a unique monic
polynomial over `ℤ_[p]` of degree the size of `T`. -/
theorem exists_padic_charpoly {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [CommRing L]
    [Algebra (𝕎 k) L] [FaithfulSMul (𝕎 k) L] {T : Matrix n n (𝕎 k)} {B : (Matrix n n L)ˣ}
    (hT : T.map (algebraMap (𝕎 k) L) =
      B.val * (T.map frobenius).map (algebraMap (𝕎 k) L) * B⁻¹.val) :
    ∃! P : ℤ_[p][X], P.Monic ∧ P.natDegree = Fintype.card n ∧
      P.map (padicConstants p k) = T.charpoly := by
  have hinj := padicConstants_injective (p := p) (k := k)
  have hfix : T.charpoly.map (frobenius : 𝕎 k →+* 𝕎 k) = T.charpoly := by
    rw [← Matrix.charpoly_map]
    exact (Matrix.charpoly_eq_of_map_eq_conj (FaithfulSMul.algebraMap_injective (𝕎 k) L) hT).symm
  obtain ⟨P, hP⟩ :=
    (Polynomial.lifts_iff_set_range _).mp (map_frobenius_eq_self_iff_mem_lifts.mp hfix)
  refine ⟨P, ⟨Polynomial.monic_of_injective hinj (hP ▸ T.charpoly_monic), ?_, hP⟩,
    fun Q hQ ↦ Polynomial.map_injective _ hinj (hQ.2.2.trans hP.symm)⟩
  rw [← Polynomial.natDegree_map_eq_of_injective hinj, hP, Matrix.charpoly_natDegree_eq_dim]

end TauCeti.WittVector
