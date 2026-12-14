/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.FieldTheory.Separable.SimpleRoot
import TauCeti.RingTheory.Polynomial.Cyclotomic.Basic
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Restrict.Localization

/-!
# The completion at a single order as a power series ring

Let `ζ` be a root of the cyclotomic polynomial `Φ_n` in an `R`-algebra `B`. The Taylor expansion of
`Φ_n` at `ζ` is `X` times a unit of `B⟦X⟧`, that is `Φ_n` is a uniformizer, exactly when `Φ_n′(ζ)`
is a unit of `B`. Let `R[q]^{n}` be the completion of `R[q]` at the single order `n`. If `Φ_n`
divides every polynomial vanishing at `ζ` and `Φ_n′(ζ)` is a non-zero-divisor, then `X ^ k` divides
the Taylor expansion at `ζ` of `x ∈ R[q]^{n}` exactly when `Φ_n ^ k` divides `x`, so the expansion
is injective. If `Φ_n′(ζ)` is a unit and `ζ` generates `B`, every power series is an expansion. In
particular, if all three hold, the expansion at `ζ` is an isomorphism `R[q]^{n} ≃ B⟦X⟧`.

Over a `ℚ`-algebra `R`, `Φ_n` is separable, so `Φ_n′(ζ)` is a unit, and distinct cyclotomic
polynomials are coprime, so the restriction from `R[q]^S` to `R[q]^{n}`, `n ∈ S`, is surjective.
Hence the Taylor expansion of `R[q]^S` at a root `ζ` of `Φ_n` generating `B` is surjective, but if
`R` is nonzero and `S` contains another positive order, it is not injective. Over `ℚ` itself,
`Φ_n` is irreducible, so it divides every polynomial vanishing at a root `ζ` in a nonzero
`ℚ`-algebra `K`. Hence, if `ζ` generates `K`, for instance if `ζ` is a primitive `n`-th root of
unity in `K = ℚ(ζ_n)`, the expansion at `ζ` is an isomorphism `ℚ[q]^{n} ≃ K⟦X⟧`, `X = q - ζ`.

## Main results

* `TauCeti.CycloCompletion.associated_X_taylorAt_fromPoly_cyclotomic_iff`: the Taylor expansion of
  `Φ_n` at `ζ` is `X` times a unit if and only if `Φ_n′(ζ)` is a unit.
* `TauCeti.CycloCompletion.X_pow_dvd_taylorAt_iff`: `X ^ k` divides the Taylor expansion of an
  element of `R[q]^{n}` if and only if `Φ_n ^ k` divides the element.
* `TauCeti.CycloCompletion.taylorAt_singleton_injective`,
  `TauCeti.CycloCompletion.taylorAt_singleton_surjective`: the Taylor expansion of `R[q]^{n}` at
  `ζ` is injective under the hypotheses of `X_pow_dvd_taylorAt_iff`, and it is surjective if
  `Φ_n′(ζ)` is a unit and `ζ` generates `B`.
* `TauCeti.CycloCompletion.taylorAt_surjective`, `TauCeti.CycloCompletion.taylorAt_not_injective`:
  over a `ℚ`-algebra, the Taylor expansion of `R[q]^S` at a root of `Φ_n` generating `B` is
  surjective, and it is not injective if `R` is nonzero and `S` contains another positive order.
* `TauCeti.CycloCompletion.taylorAt_singleton_bijective_rat`: the Taylor expansion of `ℚ[q]^{n}`
  at a root `ζ` of `Φ_n` generating a nonzero `ℚ`-algebra `K` is a bijection onto `K⟦X⟧`.

## References

* K. Habiro, *Cyclotomic completions of polynomial rings*, Publ. Res. Inst. Math. Sci. **40**
  (2004), 1127–1146, §1, p. 1128, and §7.5, pp. 1145–1146: over `ℚ` the completion at `S` is the
  product of the completions at the single orders of `S`, and the restrictions to proper subsets of
  `S` are surjective but not injective.
-/

public section

open Polynomial

open scoped PowerSeries nonZeroDivisors

namespace TauCeti

namespace CycloCompletion

open PolyFamilyLimit

variable {R : Type*} [CommRing R] {n : ℕ} {B : Type*} [CommRing B] [Algebra R B] {ζ : B}

/-- **`Φ_n` is a uniformizer at a simple root**: the Taylor expansion of `Φ_n` at its root `ζ` is
`X` times a unit of `B⟦X⟧` if and only if `Φ_n′(ζ)` is a unit. -/
theorem associated_X_taylorAt_fromPoly_cyclotomic_iff {S : Set ℕ} (hn : n ∈ S)
    (hζ : aeval ζ (cyclotomic n R) = 0) :
    Associated PowerSeries.X (taylorAt hn ζ hζ (fromPoly R S (cyclotomic n R))) ↔
      IsUnit (aeval ζ (derivative (cyclotomic n R))) := by
  -- The expansion of `Φ_n` is `X * w`, where `w(0) = Φ_n′(ζ)`.
  obtain ⟨w, hw⟩ :=
    (PowerSeries.X_dvd_iff (φ := taylorAt hn ζ hζ (fromPoly R S (cyclotomic n R)))).2
      (by rw [constantCoeff_taylorAt, evalRoot_fromPoly, hζ])
  have hw0 : PowerSeries.constantCoeff w = aeval ζ (derivative (cyclotomic n R)) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_succ_X_mul, ← hw,
      zero_add, taylorAt_fromPoly, Polynomial.coeff_coe, coeff_taylor_map_algebraMap,
      hasseDeriv_one]
  rw [hw, ← hw0, ← PowerSeries.isUnit_iff_constantCoeff]
  exact ⟨fun ⟨u, hu⟩ ↦ PowerSeries.X_mul_cancel hu ▸ u.isUnit, associated_mul_unit_right _ _⟩

section Singleton

variable (hζ : aeval ζ (cyclotomic n R) = 0)

section Injective

variable (hdvd : ∀ p : R[X], aeval ζ p = 0 → cyclotomic n R ∣ p)
include hdvd

/-- **The order of the Taylor expansion**: if `Φ_n` divides every polynomial vanishing at `ζ` and
`Φ_n′(ζ)` is a non-zero-divisor, then `X ^ k` divides the Taylor expansion at `ζ` of an element `x`
of the completion `R[q]^{n}` at the single order `n` exactly when `Φ_n ^ k` divides `x`. -/
theorem X_pow_dvd_taylorAt_iff (hd : aeval ζ (derivative (cyclotomic n R)) ∈ B⁰)
    {x : CycloCompletion R {n}} {k : ℕ} :
    PowerSeries.X ^ k ∣ taylorAt (Set.mem_singleton n) ζ hζ x ↔
      fromPoly R {n} (cyclotomic n R) ^ k ∣ x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective
    (proj (⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k⟩ : cycloIndex R {n}) x)
  have hx : fromPoly R {n} (cyclotomic n R) ^ k ∣ x ↔ cyclotomic n R ^ k ∣ p := by
    rw [← map_pow]
    exact (proj_eq_zero_iff_dvd _ x).symm.trans (by rw [← hp, AdjoinRoot.mk_eq_zero])
  rw [hx, pow_dvd_iff_forall_aeval_hasseDeriv_eq_zero hζ hdvd hd, PowerSeries.X_pow_dvd_iff]
  exact forall₂_congr fun i hi ↦ by
    rw [coeff_taylorAt_of_proj_eq_mk _ ζ hζ (pow_dvd_pow _ hi) hp.symm]

/-- If `Φ_n` divides every polynomial vanishing at `ζ` and `Φ_n′(ζ)` is a non-zero-divisor, the
Taylor expansion at `ζ` of the completion `R[q]^{n}` at the single order `n` is injective: every
power of `Φ_n` divides an element of the kernel. -/
theorem taylorAt_singleton_injective (hd : aeval ζ (derivative (cyclotomic n R)) ∈ B⁰) :
    Function.Injective (taylorAt (Set.mem_singleton n) ζ hζ) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  ext f
  -- Every index divides a power `Φ_n ^ k`, which divides `x`.
  obtain ⟨k, hk⟩ := exists_dvd_pow_of_forall_cyclotomic_dvd_pow
    (fun m hm _ ↦ ⟨1, by rw [Set.mem_singleton_iff.1 hm, pow_one]⟩) f.property
  have h0 := (proj_eq_zero_iff_dvd
    (⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k⟩ : cycloIndex R {n}) x).2 <| by
      rw [map_pow]
      exact (X_pow_dvd_taylorAt_iff hζ hdvd hd).1 (hx ▸ dvd_zero _)
  rw [← algHomOfDvd_proj (j := ⟨_, cyclotomic_pow_mem_cycloIndex (Set.mem_singleton n) k⟩) hk x,
    h0, map_zero, map_zero]

end Injective

/-- If `Φ_n′(ζ)` is a unit and `ζ` generates `B`, the Taylor expansion at `ζ` of the completion
`R[q]^{n}` at the single order `n` is surjective. The preimage of a power series is the limit of
polynomials `p_N` with `X ^ N` dividing the difference of the expansions, where `p_{N + 1}` adds to
`p_N` a multiple of `Φ_n ^ N` that removes the coefficient of `X ^ N`. -/
theorem taylorAt_singleton_surjective (hd : IsUnit (aeval ζ (derivative (cyclotomic n R))))
    (hgen : Algebra.adjoin R {ζ} = ⊤) :
    Function.Surjective (taylorAt (Set.mem_singleton n) ζ hζ) := by
  intro g
  rcases n.eq_zero_or_pos with rfl | hpos
  · -- `Φ_0 = 1` has a root only in the zero ring.
    have h10 : (1 : B) = 0 := by simpa using hζ
    have : Subsingleton B := subsingleton_of_zero_eq_one h10.symm
    exact ⟨0, PowerSeries.ext fun _ ↦ Subsingleton.elim _ _⟩
  -- The expansion of `Φ_n` is `X * u`, and `v` inverts the constant coefficient of the unit `u`.
  obtain ⟨u, hu⟩ := (associated_X_taylorAt_fromPoly_cyclotomic_iff (Set.mem_singleton n) hζ).2 hd
  set T := taylorAt (Set.mem_singleton n) ζ hζ
  set v := PowerSeries.constantCoeff (↑u⁻¹ : B⟦X⟧)
  have huv (N : ℕ) : PowerSeries.constantCoeff (↑u : B⟦X⟧) ^ N * v ^ N = 1 := by
    rw [← mul_pow, ← map_mul, Units.mul_inv, map_one, one_pow]
  -- Every element of `B` is the value at `ζ` of a polynomial.
  have hsurj : Function.Surjective (aeval ζ : R[X] →ₐ[R] B) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval, hgen]
  choose h hh using hsurj
  let p : ℕ → R[X] := fun N ↦ Nat.rec 0 (fun N q ↦ q +
    h (-PowerSeries.coeff N (T (fromPoly R {n} q) - g) * v ^ N) * cyclotomic n R ^ N) N
  have hp (N : ℕ) : PowerSeries.X ^ N ∣ T (fromPoly R {n} (p N)) - g := by
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨r, hr⟩ := ih
      set a := PowerSeries.coeff N (T (fromPoly R {n} (p N)) - g)
      have hra : PowerSeries.constantCoeff r = a := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_X_pow_mul r N 0,
          zero_add, ← hr]
      have hstep : T (fromPoly R {n} (p (N + 1))) - g =
          PowerSeries.X ^ N * (r + T (fromPoly R {n} (h (-a * v ^ N))) * (u : B⟦X⟧) ^ N) := by
        change T (fromPoly R {n} (p N + h (-a * v ^ N) * cyclotomic n R ^ N)) - g = _
        rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hu]
        linear_combination hr
      rw [hstep, pow_succ]
      refine mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 ?_)
      rw [map_add, map_mul, map_pow, hra, constantCoeff_taylorAt, evalRoot_fromPoly, hh]
      linear_combination (-a) * huv N
  -- The chain of indices of `{n}` divides the powers of `Φ_n`, so the `p N` are compatible.
  have hchain (N : ℕ) : cycloChain R {n} N ∣ p (N + 1) - p N := by
    classical
    have hsub : p (N + 1) - p N =
        h (-PowerSeries.coeff N (T (fromPoly R {n} (p N)) - g) * v ^ N) * cyclotomic n R ^ N :=
      add_sub_cancel_left _ _
    rw [hsub, cycloChain_def]
    refine (Finset.prod_dvd_prod_of_subset _ {n} _ fun m hm ↦ ?_).trans ?_
    · exact Finset.mem_singleton.2 (Set.mem_singleton_iff.1 (Finset.mem_filter.1 hm).2)
    · rw [Finset.prod_singleton]
      exact dvd_mul_left _ _
  obtain ⟨x, hx⟩ := exists_proj_cycloChainIndex_eq_mk hchain
  refine ⟨x, PowerSeries.ext fun k ↦ ?_⟩
  have hf : cyclotomic n R ^ (k + 1) ∣
      ((cycloChainIndex R {n} (k + n) : cycloIndex R {n}) : R[X]) := by
    rw [coe_cycloChainIndex]
    exact cyclotomic_pow_dvd_cycloChain (Set.mem_singleton n) hpos (by omega) (by omega)
  rw [coeff_taylorAt_of_proj_eq_mk _ ζ hζ hf (hx (k + n)), ← sub_eq_zero,
    ← coeff_taylor_map_algebraMap, ← Polynomial.coeff_coe,
    ← taylorAt_fromPoly (Set.mem_singleton n) ζ hζ, ← map_sub]
  exact PowerSeries.X_pow_dvd_iff.1 (hp (k + n)) k (by omega)

end Singleton

section Rat

variable [Algebra ℚ R]

/-- Over a `ℚ`-algebra `R`, distinct cyclotomic polynomials are coprime, so the restriction from
`R[q]^S` to the single order `n ∈ S` is surjective, and `Φ_n` is separable, so that `Φ_n′(ζ)` is
a unit at its root `ζ`. Hence, if `ζ` generates `B`, the Taylor expansion of `R[q]^S` at `ζ` is
surjective. -/
theorem taylorAt_surjective {S : Set ℕ} (hn : n ∈ S) (hζ : aeval ζ (cyclotomic n R) = 0)
    (hgen : Algebra.adjoin R {ζ} = ⊤) : Function.Surjective (taylorAt hn ζ hζ) := by
  -- Every cyclotomic polynomial is separable over `ℚ`, hence over `R`.
  have hsep : (cyclotomic n R).Separable := by
    rcases eq_or_ne n 0 with rfl | h0
    · simp
    · have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.2 h0⟩
      simpa using (separable_cyclotomic n ℚ).map (f := algebraMap ℚ R)
  have hnS : {n} ⊆ S := Set.singleton_subset_iff.2 hn
  intro g
  obtain ⟨y, rfl⟩ := taylorAt_singleton_surjective hζ (hsep.isUnit_aeval_derivative hζ) hgen g
  obtain ⟨x, rfl⟩ := restrict_surjective hnS
    (fun a ha b hb ↦ isCoprime_cyclotomic fun hab ↦ hb.2 (hab ▸ ha)) y
  exact ⟨x, (taylorAt_restrict hnS (Set.mem_singleton n) hζ x).symm⟩

/-- Over a nonzero `ℚ`-algebra `R`, if `S` contains a positive order `m` other than `n`, the Taylor
expansion of `R[q]^S` at a root `ζ` of `Φ_n` is not injective: the element restricting to `1` on
`{m}` and to `0` on `S \ {m}` is nonzero, and its expansion at `ζ` is that of its restriction to
`S \ {m}`. -/
theorem taylorAt_not_injective [Nontrivial R] {S : Set ℕ} (hn : n ∈ S) {m : ℕ} (hm : m ∈ S)
    (hmn : m ≠ n) (hm0 : 0 < m) (hζ : aeval ζ (cyclotomic n R) = 0) :
    ¬Function.Injective (taylorAt hn ζ hζ) := by
  have hmS : {m} ⊆ S := Set.singleton_subset_iff.2 hm
  have hT : ∀ a ∈ ({m} : Set ℕ), ∀ b ∈ S \ {m}, IsCoprime (cyclotomic a R) (cyclotomic b R) :=
    fun a ha b hb ↦ isCoprime_cyclotomic fun hab ↦ hb.2 (hab ▸ ha)
  have hne : restrictProjector hmS hT ≠ 0 := by
    have := nontrivial_of_pos (R := R) (Set.mem_singleton m) hm0
    intro h
    simpa [h] using restrict_restrictProjector hmS hT
  refine fun hinj ↦ hne (hinj ?_)
  have hnT : n ∈ S \ {m} := ⟨hn, Ne.symm hmn⟩
  rw [map_zero, ← taylorAt_restrict Set.sdiff_subset hnT hζ, restrict_sdiff_restrictProjector,
    map_zero]

end Rat

/-- **The completion of `ℚ[q]` at a single order is a power series ring.** If `ζ` is a root of
`Φ_n` generating a nonzero `ℚ`-algebra `K`, for instance a primitive `n`-th root of unity in
`K = ℚ(ζ_n)`, the Taylor expansion at `ζ` is a bijection `ℚ[q]^{n} → K⟦X⟧`, `X = q - ζ`. As `Φ_n`
is irreducible over `ℚ`, it divides every polynomial vanishing at `ζ`, and as it is separable,
`Φ_n′(ζ)` is a unit. -/
theorem taylorAt_singleton_bijective_rat {K : Type*} [CommRing K] [Nontrivial K] [Algebra ℚ K]
    {ζ : K} (hζ : aeval ζ (cyclotomic n ℚ) = 0) (hgen : Algebra.adjoin ℚ {ζ} = ⊤) :
    Function.Bijective (taylorAt (Set.mem_singleton n) ζ hζ) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hζ
  have : NeZero (n : ℚ) := ⟨Nat.cast_ne_zero.2 hpos.ne'⟩
  have hmin := minpoly.eq_of_irreducible_of_monic (cyclotomic.irreducible_rat hpos) hζ
    (cyclotomic.monic n ℚ)
  refine ⟨taylorAt_singleton_injective hζ (fun p hp ↦ ?_)
    ((separable_cyclotomic n ℚ).isUnit_aeval_derivative hζ).mem_nonZeroDivisors,
    taylorAt_surjective _ hζ hgen⟩
  rw [hmin]
  exact minpoly.dvd ℚ ζ hp

end CycloCompletion

end TauCeti
