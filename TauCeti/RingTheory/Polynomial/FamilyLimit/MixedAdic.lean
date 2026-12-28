/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.AdjoinRoot.Basic
public import TauCeti.RingTheory.Polynomial.FamilyLimit.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Polynomial.Monic.Separation

/-!
# Limits of quotients by monic polynomials over a complete ring

Let `R` be complete for an ideal `J`, and let `g` be a family of monic polynomials over `R`,
directed for divisibility. Each quotient `R[X]/(g i)` is finite and free over `R`, so it is
`J`-adically complete, and the polynomial-family limit `lim_i R[X]/(g i)` is the limit of the
quotients of `R[X]` by the ideals `(J ^ n, g i)`. If these ideals are cofinal with the powers of an
ideal `K` of `R[X]` containing `J`, the limit is the `K`-adic completion of `R[X]`
(`TauCeti.PolyFamilyLimit.mixedAdicEquiv`).

The ideals `(g i)` themselves need not be cofinal with the powers of `K`. For `R = ℤ_p`,
`g k = X ^ k` and `K = (p, X)`, the scalar `p` lies in `K`, but no power of `p` lies in `(X)`. Only
the completeness of the quotients makes the two limits agree.

For example, over `ℤ_p` the limit along the powers of `X` is `ℤ_p⟦X⟧`, which is also the
`(p, X)`-adic completion of `ℤ_p[X]`.

## Main definitions

* `TauCeti.PolyFamilyLimit.mixedAdicEquiv`: the isomorphism
  `lim_i R[X]/(g i) ≃ₐ[R] AdicCompletion K R[X]`.

## Main results

* `TauCeti.PolyFamilyLimit.evalₐ_mixedAdicEquiv_of_proj_eq_mk`: for `g i ∈ K ^ n`, a polynomial
  representing the coordinate at `i` represents the residue modulo `K ^ n`.
* `TauCeti.PolyFamilyLimit.mixedAdicEquiv_fromPoly`,
  `TauCeti.PolyFamilyLimit.mixedAdicEquiv_symm_of`: the isomorphism extends the identity of `R[X]`.

The convergence and separation statements modulo a monic polynomial come from
`TauCeti.RingTheory.Polynomial.Monic.Separation`.
-/

public section

open Polynomial Ideal

namespace TauCeti

namespace PolyFamilyLimit

variable {R : Type*} [CommRing R] {ι : Type*} {g : ι → R[X]} {J : Ideal R} {K : Ideal R[X]}

section Residue

/-- For `g i ∈ K ^ n`, the residue modulo `K ^ n` of the coordinate at `i`. -/
private noncomputable def residue {i : ι} {n : ℕ} (h : g i ∈ K ^ n) :
    PolyFamilyLimit g →ₐ[R] R[X] ⧸ K ^ n :=
  ((Ideal.Quotient.factorₐ R ((span_singleton_le_iff_mem _).2 h)).comp
    (quotientSpanAlgEquivAdjoinRoot (g i)).symm.toAlgHom).comp (proj i)

private theorem residue_eq_mk {i j : ι} {n : ℕ} (h : g i ∈ K ^ n) (hij : g i ∣ g j)
    {x : PolyFamilyLimit g} {p : R[X]} (hp : proj j x = AdjoinRoot.mk (g j) p) :
    residue h x = Ideal.Quotient.mk _ p := by
  simp [residue, ← algHomOfDvd_proj hij, hp]

variable (hg : Directed (· ∣ ·) g) (hgK : ∀ n, ∃ i, g i ∈ K ^ n)
include hg

private theorem factorₐ_comp_residue {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hmn)).comp (residue (hgK n).choose_spec) =
      residue (hgK m).choose_spec := AlgHom.ext fun x ↦ by
  obtain ⟨j, hj, hj'⟩ := hg (hgK m).choose (hgK n).choose
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj j x)
  rw [AlgHom.comp_apply, residue_eq_mk _ hj hp.symm, residue_eq_mk _ hj' hp.symm,
    Ideal.Quotient.factorₐ_apply_mk]

/-- The element of the `K`-adic completion with the residues of a compatible family. -/
private noncomputable def toMixedAdic : PolyFamilyLimit g →ₐ[R] AdicCompletion K R[X] :=
  AdicCompletion.liftAlgHom K (fun n ↦ residue (hgK n).choose_spec) (factorₐ_comp_residue hg hgK)

private theorem evalₐ_toMixedAdic {i : ι} {n : ℕ} (hi : g i ∈ K ^ n) {x : PolyFamilyLimit g}
    {p : R[X]} (hp : proj i x = AdjoinRoot.mk (g i) p) :
    AdicCompletion.evalₐ K n (toMixedAdic hg hgK x) = Ideal.Quotient.mk _ p := by
  obtain ⟨j, hj, hj'⟩ := hg (hgK n).choose i
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (proj j x)
  rw [toMixedAdic, AdicCompletion.evalₐ_liftAlgHom _ _ (factorₐ_comp_residue hg hgK),
    residue_eq_mk _ hj hq.symm, ← residue_eq_mk hi hj' hq.symm, residue_eq_mk hi dvd_rfl hp]

end Residue

section MixedAdic

variable (hg : Directed (· ∣ ·) g) (hmon : ∀ i, (g i).Monic) (hJK : J.map C ≤ K)
  (hK : ∀ i, ∃ k : ℕ, K ^ k ≤ span {g i} ⊔ J.map C) (hgK : ∀ n, ∃ i, g i ∈ K ^ n)

private theorem pow_mul_le_span_sup_map_pow {f : R[X]} {k : ℕ} (hk : K ^ k ≤ span {f} ⊔ J.map C)
    (n : ℕ) : K ^ (k * n) ≤ span {f} ⊔ (J ^ n).map C := by
  rw [Ideal.map_pow, pow_mul]
  exact (Ideal.pow_right_mono hk n).trans (Ideal.sup_pow_le_sup_pow_right _ _ n)

include hmon hK in
private theorem toMixedAdic_injective [IsHausdorff J R] :
    Function.Injective (toMixedAdic hg hgK) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ext fun i ↦ ?_
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective (proj i x)
  rw [map_zero, ← hp, AdjoinRoot.mk_eq_zero]
  refine (hmon i).dvd_of_forall_mem_span_sup (I := J) fun n ↦ ?_
  -- Compare the coordinate at `i` with one above both `i` and some `g i'` in a high power of `K`.
  obtain ⟨k, hk⟩ := hK i
  obtain ⟨i', hi'⟩ := hgK (k * n)
  obtain ⟨j, hij, hi'j⟩ := hg i i'
  obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (proj j x)
  have hqK : q ∈ K ^ (k * n) := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,
      ← evalₐ_toMixedAdic hg hgK (Ideal.mem_of_dvd _ hi'j hi') hq.symm, hx, map_zero]
  have hqp := Ideal.mem_sup_left (T := (J ^ n).map C)
    (Ideal.mem_span_singleton.2 (dvd_sub_of_mk_eq_proj hij hp hq))
  simpa using sub_mem (pow_mul_le_span_sup_map_pow hk n hqK) hqp

include hmon hJK hK in
private theorem toMixedAdic_surjective [IsAdicComplete J R] :
    Function.Surjective (toMixedAdic hg hgK) := by
  intro y
  choose P hP using fun n ↦ Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ K n y)
  have hPP {m n : ℕ} (hmn : m ≤ n) : P n - P m ∈ K ^ m := by
    rw [← Ideal.Quotient.eq, hP m]
    exact (AdicCompletion.evalₐ_eq_mk_of_le hmn (hP n).symm).symm
  -- Modulo each `g i` the representatives `P n` converge `J`-adically.
  have hQ (i : ι) : ∃ q : R[X], ∀ n, ∃ k, ∀ m ≥ k, P m - q ∈ span {g i} ⊔ (J ^ n).map C := by
    obtain ⟨k, hk⟩ := hK i
    have hle := pow_mul_le_span_sup_map_pow hk
    obtain ⟨q, hq⟩ := (hmon i).exists_forall_sub_mem_span_sup (I := J) (Q := fun n ↦ P (k * n))
      fun {b c} hbc ↦ hle b (hPP (by gcongr))
    exact ⟨q, fun n ↦ ⟨k * n, fun m hm ↦ by simpa using add_mem (hle n (hPP hm)) (hq n)⟩⟩
  choose q hq using hQ
  -- The limits form a compatible family, as `(g i)` is `J`-adically closed.
  refine ⟨⟨fun i ↦ AdjoinRoot.mk (g i) (q i), mem_polyFamilyCompat.2 fun i j hij ↦ ?_⟩, ?_⟩
  · rw [AdjoinRoot.algHomOfDvd_mk, AdjoinRoot.mk_eq_mk]
    refine (hmon i).dvd_of_forall_mem_span_sup (I := J) fun n ↦ ?_
    obtain ⟨k, hk⟩ := hq i n
    obtain ⟨k', hk'⟩ := hq j n
    have h := sup_le_sup_right (span_singleton_le_span_singleton.2 hij) ((J ^ n).map C)
      (hk' _ (le_max_right k k'))
    simpa using sub_mem (hk _ (le_max_left k k')) h
  · refine AdicCompletion.ext_evalₐ fun n ↦ ?_
    obtain ⟨i, hi⟩ := hgK n
    obtain ⟨k, hk⟩ := hq i n
    rw [evalₐ_toMixedAdic hg hgK hi (proj_mk i _ _), ← hP n, Ideal.Quotient.eq]
    have hle : span {g i} ⊔ (J ^ n).map C ≤ K ^ n := by
      rw [Ideal.map_pow]
      exact sup_le ((span_singleton_le_iff_mem _).2 hi) (Ideal.pow_right_mono hJK n)
    simpa using sub_mem (hPP (le_max_right k n)) (hle (hk _ (le_max_left k n)))

variable [IsAdicComplete J R]

/-- **Limits of quotients by monic polynomials over a complete ring.** Let `R` be `J`-adically
complete and `g` a family of monic polynomials, directed for divisibility. If `K` contains `J`,
every ideal `(J, g i)` contains a power of `K`, and every power of `K` contains some `g i`, then
`lim_i R[X]/(g i)` is the `K`-adic completion of `R[X]`. -/
noncomputable def mixedAdicEquiv : PolyFamilyLimit g ≃ₐ[R] AdicCompletion K R[X] :=
  AlgEquiv.ofBijective (toMixedAdic hg hgK)
    ⟨toMixedAdic_injective hg hmon hK hgK, toMixedAdic_surjective hg hmon hJK hK hgK⟩

/-- The coordinate equation: for `g i ∈ K ^ n`, a polynomial representing the coordinate at `i` of a
compatible family represents the residue modulo `K ^ n` of its image. -/
theorem evalₐ_mixedAdicEquiv_of_proj_eq_mk {i : ι} {n : ℕ} (hi : g i ∈ K ^ n)
    {x : PolyFamilyLimit g} {p : R[X]} (hp : proj i x = AdjoinRoot.mk (g i) p) :
    AdicCompletion.evalₐ K n (mixedAdicEquiv hg hmon hJK hK hgK x) = Ideal.Quotient.mk _ p :=
  evalₐ_toMixedAdic hg hgK hi hp

/-- The isomorphism extends the identity of `R[X]`. -/
@[simp]
theorem mixedAdicEquiv_fromPoly (p : R[X]) :
    mixedAdicEquiv hg hmon hJK hK hgK (fromPoly g p) = AdicCompletion.of K R[X] p :=
  AdicCompletion.ext_evalₐ fun n ↦ by
    obtain ⟨i, hi⟩ := hgK n
    rw [evalₐ_mixedAdicEquiv_of_proj_eq_mk hg hmon hJK hK hgK hi (proj_fromPoly i p),
      AdicCompletion.evalₐ_of]

/-- The inverse isomorphism extends the identity of `R[X]`. -/
@[simp]
theorem mixedAdicEquiv_symm_of (p : R[X]) :
    (mixedAdicEquiv hg hmon hJK hK hgK).symm (AdicCompletion.of K R[X] p) = fromPoly g p := by
  rw [AlgEquiv.symm_apply_eq, mixedAdicEquiv_fromPoly]

end MixedAdic

end PolyFamilyLimit

end TauCeti
