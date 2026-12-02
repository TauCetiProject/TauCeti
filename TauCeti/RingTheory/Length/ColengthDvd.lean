/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.ColengthDvd
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import TauCeti.RingTheory.DiscreteValuationRing.Length
import TauCeti.RingTheory.Length
import TauCeti.RingTheory.Length.Determinant

/-!
# Colength bounds and lengths

Over a noetherian domain `O` of Krull dimension at most one, for instance a discrete valuation
ring, a colength bound `M ⊸_z N` (`Submodule.ColengthDvd M N z`) with `z ≠ 0` bounds the length of
`M / (M ∩ N)` by the length of `O / (z)`. Over a discrete valuation ring the converse holds, so
there the predicate is exactly the standard bound for a colength:
`length (M / (M ∩ N)) ≤ length (O / (z)) = v(z)`. Neither `N ≤ M` nor finite generation of `M` is
assumed.

For generators `Φ₁, …, Φₙ` of `M`, the matrix `m` given by the hypothesis carries them into `N`,
so `M / (M ∩ N)` is a quotient of the cokernel of the transpose of `m` on `Oⁿ`. That cokernel has
length `ord_O (det m)` (`Matrix.length_quotient_range_mulVecLin_eq_ord_det`), which is at most
`ord_O z = length (O / (z))` since `det m ∣ z`; a general `M` is handled through its finitely
generated submodules (`TauCeti.length_le_of_forall_fg`). Conversely, over a discrete valuation
ring, the coefficient vectors of a family in `M` whose combinations lie in `N` form a submodule of
`Oⁿ` of colength at most `v(z)`, spanned by the rows of a square matrix whose determinant has that
colength as valuation (`IsDiscreteValuationRing.exists_matrix_span_range_row_eq`,
`Matrix.length_quotient_span_range_eq_addVal_det`).

## Main results

* `Submodule.ColengthDvd.length_quotient_le`: `length (M / (M ∩ N)) ≤ length (O / (z))`.
* `Module.End.IsOntoUpToColength.exists_length_quotient_le`: for an endomorphism `y` onto `M` modulo
  `p ^ n` up to colength `c`, the length of `M / (y (M) + p ^ n M)` is at most `l` times the length
  of `O / (p)` for some natural number `l ≤ c`.
* `Submodule.colengthDvd_of_length_quotient_le`, `Submodule.colengthDvd_iff_length_quotient_le`:
  over a discrete valuation ring, `M ⊸_z N` holds exactly when
  `length (M / (M ∩ N)) ≤ length (O / (z))`.
* `Module.End.isOntoUpToColength_iff_length_quotient_le`: over a discrete valuation ring, for
  `c ≥ 0`, `y` is onto `M` modulo `p ^ n` up to colength `c` exactly when `y(M) ⊆ M`
  and `length (M / (y (M) + p ^ n M)) ≤ ⌊c⌋ * length (O / (p))`.

## References

Adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic
PBC) at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`grh/src/New/Reduction/Lattices/Colength.lean` (`New.ColengthDvd.relLength_le`,
`New.IsOntoUpToColength.exists_relLength_le`), stated there over a discrete valuation ring and
proved through the Smith normal form. The converse comparisons over a discrete valuation ring are
not in grh-lean; they rest on the elementary divisor theorem (N. Bourbaki, *Algebra*, Chapter VII,
§4).
-/

public section

open Matrix Pointwise

namespace Submodule

section KrullDimLE

variable {O V : Type*} [CommRing O] [IsDomain O] [IsNoetherianRing O] [Ring.KrullDimLE 1 O]
  [AddCommGroup V] [Module O V] {M N : Submodule O V} {z : O}

/-- The case of a finitely generated `M` of `Submodule.ColengthDvd.length_quotient_le`. -/
private theorem ColengthDvd.length_quotient_le_of_fg (hMN : ColengthDvd M N z) (hM : M.FG)
    (hz : z ≠ 0) :
    Module.length O (M ⧸ N.comap M.subtype) ≤ Module.length O (O ⧸ Ideal.span {z}) := by
  -- the matrix given by the hypothesis for a generating family of `M` presents `M / (M ∩ N)` as a
  -- quotient of the cokernel of its transpose
  obtain ⟨n, Φ, rfl⟩ := fg_iff_exists_fin_generating_family.1 hM
  obtain ⟨m, hm_det, hm_mem⟩ := colengthDvd_iff.1 hMN n Φ fun i ↦ subset_span ⟨i, rfl⟩
  have hdet : mᵀ.det ≠ 0 := by
    rw [det_transpose]
    rintro h
    exact hz (zero_dvd_iff.1 (h ▸ hm_det))
  -- the linear combinations of the generators, followed by the quotient map
  let comb : (Fin n → O) →ₗ[O] span O (Set.range Φ) :=
    (Fintype.linearCombination O Φ).codRestrict _ fun v ↦ by
      rw [Fintype.linearCombination_apply]
      exact sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hcomb : Function.Surjective comb := by
    rintro ⟨x, hx⟩
    obtain ⟨v, rfl⟩ := (Fintype.range_linearCombination O Φ ▸ hx : x ∈ LinearMap.range _)
    exact ⟨v, rfl⟩
  let π := (N.comap (span O (Set.range Φ)).subtype).mkQ ∘ₗ comb
  -- the rows of `m` are sent into `N`
  have hker : LinearMap.range mᵀ.mulVecLin ≤ LinearMap.ker π := by
    rintro _ ⟨v, rfl⟩
    have : ∑ k, (v ᵥ* m) k • Φ k = ∑ i, v i • ∑ k, m i k • Φ k := by
      simp only [vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]
      exact Finset.sum_comm
    simpa [π, comb, Fintype.linearCombination_apply, this] using
      sum_mem fun i _ ↦ N.smul_mem (v i) (hm_mem i)
  have hπ : Function.Surjective ((LinearMap.range mᵀ.mulVecLin).liftQ π hker) := by
    rw [← LinearMap.range_eq_top, range_liftQ, LinearMap.range_eq_top]
    exact (mkQ_surjective _).comp hcomb
  calc Module.length O (span O (Set.range Φ) ⧸ N.comap (span O (Set.range Φ)).subtype)
      ≤ Module.length O ((Fin n → O) ⧸ LinearMap.range mᵀ.mulVecLin) :=
        Module.length_le_of_surjective _ hπ
    _ = Ring.ord O m.det := by
        rw [length_quotient_range_mulVecLin_eq_ord_det _ hdet, det_transpose]
    _ ≤ Ring.ord O z := Ring.ord_le_ord_of_dvd hm_det
    _ = Module.length O (O ⧸ Ideal.span {z}) := by rw [Ring.ord]

/-- **A colength bound bounds a length.** Over a noetherian domain of dimension at most one, for
instance a discrete valuation ring, let the colength of `N` in `M` divide `z ≠ 0` (`N ≤ M` is not
assumed, nor that `M` is finitely generated). Then `M / (M ∩ N)` has length at most that of
`O / (z)`. -/
theorem ColengthDvd.length_quotient_le (hMN : ColengthDvd M N z) (hz : z ≠ 0) :
    Module.length O (M ⧸ N.comap M.subtype) ≤ Module.length O (O ⧸ Ideal.span {z}) := by
  set K := N.comap M.subtype
  refine TauCeti.length_le_of_forall_fg fun P hP ↦ ?_
  -- lift generators of `P` to elements `m i` of `M`, which span a finitely generated `M₀ ≤ M`
  obtain ⟨n, g, rfl⟩ := fg_iff_exists_fin_generating_family.1 hP
  choose m hm using fun i ↦ K.mkQ_surjective (g i)
  set M₀ := span O (Set.range fun i ↦ (m i : V))
  have hM₀ : M₀ ≤ M := span_le.2 <| Set.range_subset_iff.2 fun i ↦ (m i).property
  -- the map `M₀ → M / (M ∩ N)` kills `M₀ ∩ N`, and its image contains `P`
  let φ : M₀ →ₗ[O] M ⧸ K := K.mkQ ∘ₗ inclusion hM₀
  have hφ : N.comap M₀.subtype ≤ LinearMap.ker φ := fun x hx ↦ by
    simpa [φ, K, Quotient.mk_eq_zero] using hx
  have hP_le : span O (Set.range g) ≤ LinearMap.range φ := span_le.2 <| by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨m i, subset_span ⟨i, rfl⟩⟩, by simpa [φ, inclusion_apply] using hm i⟩
  calc Module.length O (span O (Set.range g))
      ≤ Module.length O (LinearMap.range φ) :=
        Module.length_le_of_injective _ (inclusion_injective hP_le)
    _ = Module.length O (LinearMap.range ((N.comap M₀.subtype).liftQ φ hφ)) := by
        rw [range_liftQ]
    _ ≤ Module.length O (M₀ ⧸ N.comap M₀.subtype) :=
        Module.length_le_of_surjective _ (LinearMap.surjective_rangeRestrict _)
    _ ≤ Module.length O (O ⧸ Ideal.span {z}) :=
        (hMN.mono hM₀ le_rfl).length_quotient_le_of_fg (fg_span (Set.finite_range _)) hz

/-- Over a noetherian domain of dimension at most one, for instance a discrete valuation ring, let
`p ≠ 0`, and let the endomorphism `y` be onto `M` modulo `p ^ n` up to colength `c`. Then for some
natural number `l ≤ c` the length of `M / (y (M) + p ^ n M)` is at most `l` times the length of
`O / (p)`. -/
theorem _root_.Module.End.IsOntoUpToColength.exists_length_quotient_le {p : O} {n : ℕ}
    {y : Module.End O V} {c : ℝ} (h_onto : y.IsOntoUpToColength M p n c) (hp : p ≠ 0) :
    ∃ l : ℕ, l ≤ c ∧ Module.length O (M ⧸ (M.map y ⊔ p ^ n • M).comap M.subtype) ≤
      l * Module.length O (O ⧸ Ideal.span {p}) := by
  obtain ⟨-, l, hl, hl_dvd⟩ := Module.End.isOntoUpToColength_iff.1 h_onto
  refine ⟨l, hl, (hl_dvd.length_quotient_le (pow_ne_zero l hp)).trans_eq ?_⟩
  rw [← Ring.ord, Ring.ord_pow (mem_nonZeroDivisors_of_ne_zero hp), nsmul_eq_mul, Ring.ord]

end KrullDimLE

section IsDiscreteValuationRing

open IsDiscreteValuationRing

variable {O V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup V] [Module O V] {M N : Submodule O V} {z : O}

/-- **A length bound gives a colength bound.** Over a discrete valuation ring, if `M / (M ∩ N)`
has length at most that of `O / (z)`, then the colength of `N` in `M` divides `z`. Neither
`N ≤ M` nor finite generation of `M` is assumed. -/
theorem colengthDvd_of_length_quotient_le
    (h : Module.length O (M ⧸ N.comap M.subtype) ≤ Module.length O (O ⧸ Ideal.span {z})) :
    M.ColengthDvd N z := by
  rcases eq_or_ne z 0 with rfl | hz
  · exact colengthDvd_zero M N
  -- For a family `Φ` in `M`, the coefficient vectors whose combination of `Φ` lies in `N` are the
  -- kernel of a map `Oⁿ → M / (M ∩ N)`, so they form a submodule of colength at most `v(z)`. It
  -- is spanned by the rows of a square matrix whose determinant has valuation that colength.
  refine colengthDvd_iff.2 fun n Φ hΦ ↦ ?_
  let comb : (Fin n → O) →ₗ[O] M := (Fintype.linearCombination O Φ).codRestrict M fun v ↦ by
    rw [Fintype.linearCombination_apply]
    exact sum_mem fun i _ ↦ M.smul_mem _ (hΦ i)
  let g := (N.comap M.subtype).mkQ ∘ₗ comb
  have hker (v : Fin n → O) : v ∈ LinearMap.ker g ↔ ∑ k, v k • Φ k ∈ N := by
    simp [g, comb, Quotient.mk_eq_zero, Fintype.linearCombination_apply]
  have hlen : Module.length O ((Fin n → O) ⧸ LinearMap.ker g) ≤ addVal O z :=
    calc Module.length O ((Fin n → O) ⧸ LinearMap.ker g)
        = Module.length O (LinearMap.range g) := g.quotKerEquivRange.length_eq
      _ ≤ Module.length O (M ⧸ N.comap M.subtype) :=
          Module.length_le_of_injective _ (injective_subtype _)
      _ ≤ addVal O z := by rwa [← Ring.ord, Ring.ord_eq_addVal] at h
  obtain ⟨m, hm⟩ := exists_matrix_span_range_row_eq (LinearMap.ker g)
    (ne_top_of_le_ne_top (mt addVal_eq_top_iff.1 hz) hlen)
  refine ⟨m, ?_, fun i ↦ ?_⟩
  · rw [← addVal_le_iff_dvd, ← length_quotient_span_range_eq_addVal_det, hm]
    exact hlen
  · simpa only [Matrix.row] using (hker (m i)).1 (hm ▸ subset_span ⟨i, rfl⟩)

/-- **Colength and length.** Over a discrete valuation ring, the colength of `N` in `M` divides
`z` exactly when `M / (M ∩ N)` has length at most that of `O / (z)`, that is, at most the
valuation of `z` (`Ring.ord_eq_addVal`). For `z = 0` both sides hold. -/
theorem colengthDvd_iff_length_quotient_le :
    M.ColengthDvd N z ↔
      Module.length O (M ⧸ N.comap M.subtype) ≤ Module.length O (O ⧸ Ideal.span {z}) := by
  refine ⟨fun h ↦ ?_, colengthDvd_of_length_quotient_le⟩
  rcases eq_or_ne z 0 with rfl | hz
  · rw [← Ring.ord, Ring.ord_eq_addVal, addVal_zero]
    exact le_top
  · exact h.length_quotient_le hz

end IsDiscreteValuationRing

end Submodule

namespace Module.End

open Submodule

variable {O V : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup V] [Module O V] {M : Submodule O V}

/-- **Onto up to colength, and length.** Over a discrete valuation ring, for `c ≥ 0`, an
endomorphism `y` is onto `M` modulo `p ^ n` up to colength `c` exactly when `y(M) ⊆ M` and
`M / (y(M) + p ^ n M)` has length at most `⌊c⌋` times that of `O / (p)`, that is, at most `⌊c⌋`
times the valuation of `p`. -/
theorem isOntoUpToColength_iff_length_quotient_le {p : O} {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {y : Module.End O V} :
    y.IsOntoUpToColength M p n c ↔ M.map y ≤ M ∧
      Module.length O (M ⧸ (M.map y ⊔ p ^ n • M).comap M.subtype) ≤
        ⌊c⌋₊ * Module.length O (O ⧸ Ideal.span {p}) := by
  have hlen (l : ℕ) : Module.length O (O ⧸ Ideal.span {p ^ l}) =
      l * Module.length O (O ⧸ Ideal.span {p}) := by
    rw [← Ring.ord, ← Ring.ord, Ring.ord_eq_addVal, Ring.ord_eq_addVal, AddValuation.map_pow,
      nsmul_eq_mul]
  simp only [isOntoUpToColength_iff, colengthDvd_iff_length_quotient_le, hlen]
  refine and_congr_right fun _ ↦ ⟨fun ⟨l, hl, h⟩ ↦ h.trans ?_, fun h ↦ ⟨⌊c⌋₊, Nat.floor_le hc, h⟩⟩
  gcongr
  exact_mod_cast Nat.le_floor hl

end Module.End
