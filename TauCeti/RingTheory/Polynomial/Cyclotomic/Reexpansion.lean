/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Translation
public import TauCeti.RingTheory.Polynomial.Cyclotomic.AdjoinRoot
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Taylor.Basic
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Transition
import TauCeti.RingTheory.AdicCompletion.AdjoinRoot
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Naturality
import TauCeti.RingTheory.Polynomial.Cyclotomic.Completion.Reexpansion

/-!
# Convergent re-expansion along a prime edge of cyclotomic orders

Let `p` be a prime and `B` a `p`-adically complete and separated ring. For an order `m` write
`A_m(B) = B[X]/(Φ_m)` for the full cyclotomic algebra, with root `ζ_m`. Let `n = p * m`. A power
series `f = ∑ a_j x ^ j` over `A_m(B)`, in the variable `x = q - ζ_m`, can be re-expanded around
the root `ζ_n` of `A_n(B)`: the coefficients are transported along the transition
`TauCeti.cyclotomicTransition B : A_m(B) → A_n(B)`, and `x` is replaced by `x + c`, where
`c = ζ_n - ζ_m`. The coefficient of `x ^ j` in the result is

`∑_{i ≥ 0} (i + j).choose j * a_{i + j} * c ^ i`.

This is not a formal substitution, since `c` is in general not nilpotent. The sum converges
`p`-adically because a power of `c` is associated to `p`, and the target `A_n(B)` is finite and
free over `B`, hence `p`-adically complete.

The re-expansion `TauCeti.cyclotomicReexpand B p h`, for `h : n = p * m`, is a homomorphism of
`B`-algebras. The order `n` is a variable, rather than the literal product `p * m`, so that the
re-expansion applies to families indexed by the positive integers without a cast. There is no
topology in the definition: the coefficients are characterized by congruences modulo the powers of
`p`, and are the sums of the series above for the `p`-adic topology on `A_n(B)`.

## Main definitions

* `TauCeti.cyclotomicReexpand B p h`: the re-expansion `A_m(B)⟦X⟧ →ₐ[B] A_n(B)⟦X⟧` for
  `h : n = p * m`.

## Main results

* `TauCeti.cyclotomicReexpand_C`, `TauCeti.cyclotomicReexpand_X`,
  `TauCeti.cyclotomicReexpand_coe`: values on constants, on the variable and on polynomials.
* `TauCeti.hasSum_coeff_cyclotomicReexpand`: the coefficients are the convergent sums above.
* `TauCeti.pow_dvd_coeff_cyclotomicReexpand_sub_sum`: the coefficients modulo `p ^ k` are explicit
  finite sums.
* `TauCeti.cyclotomicReexpand_adicTaylorAlgHom`: a re-expansion around `ζ_m` followed by the
  re-expansion along `m → n` is a single re-expansion around `ζ_n`.
* `TauCeti.adicTaylorAlgHom_cyclotomicReexpand`: the opposite translation undoes the re-expansion up
  to the transport of coefficients.
* `TauCeti.map_cyclotomicReexpand`: naturality in the complete ring `B`. In particular the
  re-expansion commutes with every ring endomorphism of `B`, extended to `A_m(B)` and `A_n(B)`
  by fixing the roots.
* `TauCeti.cyclotomicReexpand_taylorAt`: the re-expansion carries the Taylor expansion at `ζ_m` of
  an element of a cyclotomic completion to its Taylor expansion at `ζ_n`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241v2 (2025), §1.3 and Definition 1.1, pp. 5–7.
* F. Wagner, *q-Hodge filtrations, Habiro cohomology, and ku*, PhD thesis, §2.2, item 2.11 and
  Lemma 2.12, pp. 31–32.
-/

public section

open Polynomial AdjoinRoot Ideal

namespace TauCeti

section Complete

variable (B : Type*) [CommRing B] (p n : ℕ) [IsAdicComplete (span {(p : B)}) B]

/-- The full cyclotomic algebra over a `p`-adically complete ring is `p`-adically complete, as it is
finite and free. -/
instance isAdicComplete_adjoinRoot_cyclotomic :
    IsAdicComplete (span {(p : AdjoinRoot (cyclotomic n B))}) (AdjoinRoot (cyclotomic n B)) := by
  rw [← map_span_natCast (algebraMap B (AdjoinRoot (cyclotomic n B))) p]
  exact (cyclotomic.monic n B).isAdicComplete_adjoinRoot (span {(p : B)})

end Complete

section PrimeEdge

variable (B : Type*) [CommRing B] (p : ℕ) {m n : ℕ} [hp : Fact p.Prime]
  [IsAdicComplete (span {(p : B)}) B] (h : n = p * m)

/-- The **re-expansion along the prime edge** `m → n = p * m`: over a `p`-adically complete ring
`B`, the coefficients of a series in `x = q - ζ_m` are transported to `A_n(B)`, and `x` is replaced
by `x + (ζ_n - ζ_m)`. -/
noncomputable def cyclotomicReexpand :
    PowerSeries (AdjoinRoot (cyclotomic m B)) →ₐ[B]
      PowerSeries (AdjoinRoot (cyclotomic n B)) :=
  ((PowerSeries.adicTaylorAlgHom _
    (root_sub_cyclotomicTransition_root_mem_radical B hp.out h)).restrictScalars B).comp
      (PowerSeries.mapAlgHom (cyclotomicTransition B (Dvd.intro_left p h.symm)))

variable {B}

/-- The re-expansion transports the coefficients and then translates by the root difference. -/
theorem cyclotomicReexpand_apply (f : PowerSeries (AdjoinRoot (cyclotomic m B))) :
    cyclotomicReexpand B p h f =
      PowerSeries.adicTaylorAlgHom _ (root_sub_cyclotomicTransition_root_mem_radical B hp.out h)
        (PowerSeries.map (cyclotomicTransition B (Dvd.intro_left p h.symm) : _ →+* _) f) := by
  simp [cyclotomicReexpand, PowerSeries.mapAlgHom_apply]

/-- On constants the re-expansion is the transition of coefficients. -/
@[simp]
theorem cyclotomicReexpand_C (a : AdjoinRoot (cyclotomic m B)) :
    cyclotomicReexpand B p h (PowerSeries.C a) =
      PowerSeries.C (cyclotomicTransition B (Dvd.intro_left p h.symm) a) := by
  simp [cyclotomicReexpand_apply]

/-- The re-expansion sends `x` to `x + (ζ_n - ζ_m)`, so that `ζ_m + x` goes to `ζ_n + x`. -/
@[simp]
theorem cyclotomicReexpand_X :
    cyclotomicReexpand B p h PowerSeries.X =
      PowerSeries.X + PowerSeries.C (root (cyclotomic n B) -
        cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B))) := by
  simp only [cyclotomicReexpand_apply, PowerSeries.map_X, PowerSeries.adicTaylorAlgHom_X]

/-- On polynomials the re-expansion is the polynomial Taylor translation by `ζ_n - ζ_m`. -/
@[simp]
theorem cyclotomicReexpand_coe (f : (AdjoinRoot (cyclotomic m B))[X]) :
    cyclotomicReexpand B p h f =
      (taylor (root (cyclotomic n B) -
          cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B)))
        (f.map (cyclotomicTransition B (Dvd.intro_left p h.symm) : _ →+* _)) :
        (AdjoinRoot (cyclotomic n B))[X]) := by
  rw [cyclotomicReexpand_apply, ← Polynomial.polynomial_map_coe, PowerSeries.adicTaylorAlgHom_coe]

/-- For the `p`-adic topology on `A_n(B)`, the coefficient of degree `j` of the re-expansion is
the convergent sum `∑_i (i + j).choose j * a_{i + j} * (ζ_n - ζ_m) ^ i`. -/
theorem hasSum_coeff_cyclotomicReexpand [TopologicalSpace (AdjoinRoot (cyclotomic n B))]
    (hJ : IsAdic (span {(p : AdjoinRoot (cyclotomic n B))}))
    (f : PowerSeries (AdjoinRoot (cyclotomic m B))) (j : ℕ) :
    HasSum (fun i : ℕ ↦ ((i + j).choose j : AdjoinRoot (cyclotomic n B)) *
        cyclotomicTransition B (Dvd.intro_left p h.symm) (PowerSeries.coeff (i + j) f) *
        (root (cyclotomic n B) -
          cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B))) ^ i)
      (PowerSeries.coeff j (cyclotomicReexpand B p h f)) := by
  rw [cyclotomicReexpand_apply]
  simpa only [PowerSeries.coeff_map, RingHom.coe_coe] using
    PowerSeries.hasSum_coeff_adicTaylorAlgHom _ hJ
      (root_sub_cyclotomicTransition_root_mem_radical B hp.out h)
      (PowerSeries.map (cyclotomicTransition B (Dvd.intro_left p h.symm) : _ →+* _) f) j

/-- **The coefficients of a re-expansion modulo `p ^ k`** are finite sums: with `v = v_p(m)`, only
the first `φ(p ^ (v + 1)) * k` terms of the convergent sum contribute. -/
theorem pow_dvd_coeff_cyclotomicReexpand_sub_sum (f : PowerSeries (AdjoinRoot (cyclotomic m B)))
    (j k : ℕ) :
    (p : AdjoinRoot (cyclotomic n B)) ^ k ∣
      PowerSeries.coeff j (cyclotomicReexpand B p h f) -
        ∑ i ∈ Finset.range ((p ^ (m.factorization p + 1)).totient * k),
          ((i + j).choose j : AdjoinRoot (cyclotomic n B)) *
            cyclotomicTransition B (Dvd.intro_left p h.symm) (PowerSeries.coeff (i + j) f) *
            (root (cyclotomic n B) -
              cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B))) ^ i := by
  have hc : (root (cyclotomic n B) -
      cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B))) ^
        (p ^ (m.factorization p + 1)).totient ∈ span {(p : AdjoinRoot (cyclotomic n B))} := by
    subst h
    exact mem_span_singleton.mpr
      (associated_root_sub_cyclotomicTransition_root_pow_totient B hp.out m).symm.dvd
  rw [cyclotomicReexpand_apply, ← mem_span_singleton, ← span_singleton_pow]
  simpa only [PowerSeries.coeff_map, RingHom.coe_coe] using
    PowerSeries.coeff_adicTaylorAlgHom_sub_sum_mem _ hc
      (PowerSeries.map (cyclotomicTransition B (Dvd.intro_left p h.symm) : _ →+* _) f) j k

/-- **Successive re-expansions add their shifts.** Re-expanding around `ζ_m` a series at `ζ_l`, for
`l ∣ m`, and then along the edge `m → n = p * m`, is re-expanding it around `ζ_n` in one step. -/
theorem cyclotomicReexpand_adicTaylorAlgHom {l : ℕ} (hl : l ∣ m)
    (hc : root (cyclotomic m B) - cyclotomicTransition B hl (root (cyclotomic l B)) ∈
      (span {(p : AdjoinRoot (cyclotomic m B))}).radical)
    (hc' : root (cyclotomic n B) - cyclotomicTransition B (hl.trans (Dvd.intro_left p h.symm))
        (root (cyclotomic l B)) ∈ (span {(p : AdjoinRoot (cyclotomic n B))}).radical)
    (f : PowerSeries (AdjoinRoot (cyclotomic l B))) :
    cyclotomicReexpand B p h (PowerSeries.adicTaylorAlgHom _ hc
        (PowerSeries.map (cyclotomicTransition B hl : _ →+* _) f)) =
      PowerSeries.adicTaylorAlgHom _ hc'
        (PowerSeries.map (cyclotomicTransition B (hl.trans (Dvd.intro_left p h.symm)) : _ →+* _)
          f) := by
  rw [cyclotomicReexpand_apply, PowerSeries.map_adicTaylorAlgHom
    (J := span {(p : AdjoinRoot (cyclotomic n B))}) (k := 1) _
    ((pow_one _).trans_le span_natCast_le_comap), PowerSeries.adicTaylorAlgHom_adicTaylorAlgHom]
  congr 1
  · simp only [RingHom.coe_coe, map_sub, cyclotomicTransition_cyclotomicTransition,
      sub_add_sub_cancel]
  · ext j
    simp only [PowerSeries.coeff_map, RingHom.coe_coe, cyclotomicTransition_cyclotomicTransition]

/-- **Re-expanding back.** Translation by `ζ_m - ζ_n` undoes the translation in the re-expansion
along `m → n = p * m`, and leaves the transport of the coefficients to `A_n(B)`. -/
theorem adicTaylorAlgHom_cyclotomicReexpand
    (hc : cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B)) -
      root (cyclotomic n B) ∈ (span {(p : AdjoinRoot (cyclotomic n B))}).radical)
    (f : PowerSeries (AdjoinRoot (cyclotomic m B))) :
    PowerSeries.adicTaylorAlgHom _ hc (cyclotomicReexpand B p h f) =
      PowerSeries.map (cyclotomicTransition B (Dvd.intro_left p h.symm) : _ →+* _) f := by
  rw [cyclotomicReexpand_apply, PowerSeries.adicTaylorAlgHom_adicTaylorAlgHom]
  simp

/-- **Naturality of the re-expansion** in the `p`-adically complete ring `B`. For `C = B` this says
that the re-expansion commutes with every ring endomorphism of `B`, extended to the cyclotomic
algebras by fixing the roots. -/
theorem map_cyclotomicReexpand {C : Type*} [CommRing C] [IsAdicComplete (span {(p : C)}) C]
    (g : B →+* C) (f : PowerSeries (AdjoinRoot (cyclotomic m B))) :
    PowerSeries.map (AdjoinRoot.map g _ _ (map_cyclotomic n g).symm.dvd)
        (cyclotomicReexpand B p h f) =
      cyclotomicReexpand C p h
        (PowerSeries.map (AdjoinRoot.map g _ _ (map_cyclotomic m g).symm.dvd) f) := by
  have hc : AdjoinRoot.map g _ _ (map_cyclotomic n g).symm.dvd
      (root (cyclotomic n B) -
        cyclotomicTransition B (Dvd.intro_left p h.symm) (root (cyclotomic m B))) =
      root (cyclotomic n C) -
        cyclotomicTransition C (Dvd.intro_left p h.symm) (root (cyclotomic m C)) := by
    rw [map_sub, map_cyclotomicTransition, AdjoinRoot.map_root, AdjoinRoot.map_root]
  simp only [cyclotomicReexpand_apply]
  rw [PowerSeries.map_adicTaylorAlgHom (J := span {(p : AdjoinRoot (cyclotomic n C))}) (k := 1) _
    ((pow_one _).trans_le span_natCast_le_comap)]
  congr 1
  · simp only [hc]
  · ext j
    simp only [PowerSeries.coeff_map, RingHom.coe_coe, map_cyclotomicTransition]

/-- **Taylor expansions re-expand to Taylor expansions.** For an algebra `B` over `A`, the
re-expansion carries the Taylor expansion at `ζ_m` of an element of a cyclotomic completion of
`A[q]` to its Taylor expansion at `ζ_n`. -/
theorem cyclotomicReexpand_taylorAt {A : Type*} [CommRing A] [Algebra A B] {S : Set ℕ}
    (hm : m ∈ S) (hn : n ∈ S)
    (x : CycloCompletion A S) :
    cyclotomicReexpand B p h (CycloCompletion.taylorAt hm _ (aeval_root_cyclotomic A B m) x) =
      CycloCompletion.taylorAt hn _ (aeval_root_cyclotomic A B n) x := by
  have hζ := aeval_root_cyclotomic A B m
  set J := span {(p : AdjoinRoot (cyclotomic n B))}
  let : WithIdeal (AdjoinRoot (cyclotomic n B)) := ⟨J⟩
  have hJ : IsAdic J := rfl
  have hcomplete := hJ.isAdicComplete_iff.mp (isAdicComplete_adjoinRoot_cyclotomic B p n)
  have := hcomplete.1
  have := hcomplete.2
  let g : AdjoinRoot (cyclotomic m B) →ₐ[A] AdjoinRoot (cyclotomic n B) :=
    (cyclotomicTransition B (Dvd.intro_left p h.symm)).restrictScalars A
  have hclose : PowerSeries.HasEval (root (cyclotomic n B) - g (root (cyclotomic m B))) :=
    hJ.isTopologicallyNilpotent_iff_mem_radical.mpr
      (root_sub_cyclotomicTransition_root_mem_radical B hp.out h)
  rw [CycloCompletion.taylorAt_reexpansion hm hn (by rw [aeval_algHom_apply, hζ, map_zero])
    (aeval_root_cyclotomic A B n)
    hclose, CycloCompletion.taylorAt_algHom_apply hm hζ g, cyclotomicReexpand_apply]
  exact congr($(PowerSeries.adicTaylorAlgHom_eq_taylorAlgHom J hJ _) _)

end PrimeEdge

end TauCeti
