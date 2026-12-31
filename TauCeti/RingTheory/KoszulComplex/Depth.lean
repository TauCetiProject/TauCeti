/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.KoszulComplex.Commuting
import Mathlib.Data.Fin.Tuple.Take
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Koszul cohomology vanishes below the length of a regular sequence

Let `D : ι → Module.End R M` be a pairwise commuting family of endomorphisms of a module `M`,
enumerated as `D (e 0), …, D (e (n - 1))` by a bijection `e : Fin n ≃ ι`, and consider its
cohomological Koszul complex `K^•(D; M)` (`TauCeti.koszulCochainDifferential`). Suppose the family
is *regular* in the order given by `e`: each `D (e k)` is injective modulo
`D (e 0) M + ⋯ + D (e (k - 1)) M`. Then `K^•(D; M)` is exact in every degree `q < n`
(`TauCeti.koszulCocycles_le_koszulCoboundaries_of_comap_le`). Its cohomology is therefore
concentrated in the top degree `n`, where it is `M ⧸ ∑ᵢ D i M`
(`TauCeti.koszulTopCohomologyEquiv`). For the multiplications by the terms of a weakly regular
sequence `x₁, …, xₙ` of a commutative ring this is the classical vanishing of `Hᵠ(x; M)` for
`q < n` (`TauCeti.koszulCocycles_le_koszulCoboundaries_of_isWeaklyRegular`), the cohomological
counterpart of the acyclicity of the Koszul chain complex of a weakly regular sequence
(`TauCeti.koszulComplex.exactAt_of_isWeaklyRegular`).

Only the enumeration `e` matters for the hypothesis; the Koszul differential is written with the
order of `ι`, which need not agree with it.

## Proof

Induction on the number of indices used. For a finite set `S` of indices, consider the cochains
supported on subsets of `S`, with the Koszul differential of the `D j`, `j ∈ S`. Adjoin an index
`i ∉ S` such that `D i` is injective modulo `∑_{j ∈ S} D j M`. A cocycle `ω` for `insert i S` of
degree `q ≤ #S` splits as `a + e_i ∧ b`, where `a` is its part avoiding `i` and `b = ι_i ω` is its
contraction by `i` (`TauCeti.koszulCochainContraction`). By Cartan's formula
`d ι_i + ι_i d = D i`, `ω` is a cocycle exactly when `a` is a cocycle for `S` and `D i a = d b`.
If `q < #S`, then `a = d c` by induction. If `q = #S`, the coefficient `a_S` satisfies
`D i a_S = (d b)_S ∈ ∑_{j ∈ S} D j M`, so `a_S ∈ ∑_{j ∈ S} D j M` by regularity and again
`a = d c`. Then `b - D i c` is a cocycle for `S` of degree `q - 1 < #S`, so it is `d c'` by
induction, and `ω = d (c - e_i ∧ c')`.

## Main results

* `TauCeti.koszulCocycles_le_koszulCoboundaries_of_comap_le`: the Koszul complex of a regular
  commuting family of `n` endomorphisms is exact below degree `n`.
* `TauCeti.koszulCocycles_le_koszulCoboundaries_of_isWeaklyRegular`: the Koszul complex of the
  multiplications by a weakly regular sequence of length `n` is exact below degree `n`.

## References

* W. Bruns and J. Herzog, *Cohen–Macaulay rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1993, §1.6, for the Koszul cohomology of a regular sequence.
-/

public section

open Finset TauCeti.ExteriorAlgebra

namespace TauCeti

variable {R ι M : Type*} [Semiring R] [AddCommGroup M] [Module R M] [LinearOrder ι]
  (D : ι → Module.End R M)

/-- `ω` is a coboundary of the Koszul complex of the `D j` with `j ∈ S`, in degree `q`, among the
cochains supported on subsets of `S`. -/
private def IsRelCoboundary (S : Finset ι) : ℕ → (Finset ι → M) → Prop
  | 0, ω => ∀ J ⊆ S, ω J = 0
  | p + 1, ω => ∃ η ∈ koszulCochains R ι M p, (∀ J, ¬ J ⊆ S → η J = 0) ∧
      ∀ J ⊆ S, koszulCochainDifferential D η J = ω J

variable {D}

/-- A relative coboundary, shifted: a cochain one degree down whose differential agrees with `ω`
on the subsets of `S`. -/
private theorem IsRelCoboundary.exists {S : Finset ι} {p : ℕ} {ω : Finset ι → M}
    (hω : IsRelCoboundary D S p ω) :
    ∃ η : Finset ι → M, (∀ J, #J + 1 ≠ p → η J = 0) ∧ (∀ J, ¬ J ⊆ S → η J = 0) ∧
      ∀ J ⊆ S, koszulCochainDifferential D η J = ω J := by
  cases p with
  | zero => exact ⟨0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun J hJ ↦ by simp [hω J hJ]⟩
  | succ p =>
    obtain ⟨η, hη, hηS, hdη⟩ := hω
    exact ⟨η, fun J hJ ↦ mem_koszulCochains.1 hη J (by omega), hηS, hdη⟩


/-- **The top degree of the inductive step.** Let `a` be a cochain of degree `#S` supported on the
subsets of `S`, so that only its coefficient on `S` can be nonzero. If `D i (a S)` is the
coefficient on `S` of a differential, and `D i` is injective modulo `∑_{j ∈ S} range (D j)`, then
`a` is a relative coboundary. -/
private theorem isRelCoboundary_card {S : Finset ι} {i : ι} {a b : Finset ι → M}
    (ha : a ∈ koszulCochains R ι M #S) (hab : koszulCochainDifferential D b S = D i (a S))
    (hreg : (⨆ j ∈ S, LinearMap.range (D j)).comap (D i) ≤ ⨆ j ∈ S, LinearMap.range (D j)) :
    IsRelCoboundary D S #S a := by
  have hm : a S ∈ ⨆ j ∈ S, LinearMap.range (D j) := hreg <| by
    rw [Submodule.mem_comap, ← hab, koszulCochainDifferential_apply]
    refine sum_mem fun j hj ↦ ?_
    rw [← map_zsmul_unit]
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj (LinearMap.mem_range_self _ _))
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 hm
  choose m hmj using fun j ↦ LinearMap.mem_range.1 (μ j).property
  -- the coefficients of `a` vanish away from `S`
  have haJ : ∀ J ⊆ S, J ≠ S → a J = 0 := fun J hJ hJS ↦
    mem_koszulCochains.1 ha J (card_lt_card (ssubset_of_subset_of_ne hJ hJS)).ne
  cases hS : #S with
  | zero =>
    intro J hJ
    rw [card_eq_zero] at hS
    subst hS
    rw [subset_empty.1 hJ, ← hμ, sum_empty]
  | succ p =>
    rw [hS] at ha
    set c : Finset ι → M := ∑ j ∈ S, Pi.single (S.erase j) (basisEraseSign j S • m j) with hc
    have hcS : ∀ j ∈ S, c (S.erase j) = basisEraseSign j S • m j := fun j hj ↦ by
      rw [hc, Finset.sum_apply, sum_eq_single j (fun k hk hkj ↦ Pi.single_eq_of_ne
        (fun h ↦ hkj ((erase_inj S hk).1 h.symm)) _) (absurd hj), Pi.single_eq_same]
    have hcdeg : c ∈ koszulCochains R ι M p := mem_koszulCochains.2 fun J hJ ↦ by
      rw [hc, Finset.sum_apply]
      refine sum_eq_zero fun j hj ↦ Pi.single_eq_of_ne (fun h ↦ hJ ?_) _
      rw [h, card_erase_of_mem hj, hS, Nat.add_sub_cancel]
    refine ⟨c, hcdeg, fun J hJ ↦ ?_, fun J hJ ↦ ?_⟩
    · rw [hc, Finset.sum_apply]
      exact sum_eq_zero fun j _ ↦
        Pi.single_eq_of_ne (fun h ↦ hJ (by rw [h]; exact erase_subset j S)) _
    · by_cases hJS : J = S
      · subst hJS
        rw [koszulCochainDifferential_apply, ← hμ]
        refine sum_congr rfl fun j hj ↦ ?_
        rw [hcS j hj, map_zsmul_unit, smul_smul, Int.units_mul_self, one_smul, hmj]
      · rw [haJ J hJ hJS]
        refine mem_koszulCochains.1 (koszulCochainDifferential_mem_koszulCochains D hcdeg) J ?_
        rw [← hS]
        exact (card_lt_card (ssubset_of_subset_of_ne hJ hJS)).ne

/-- **Cartan's formula next to `S`.** If `d ω` vanishes on the subsets of `insert i S`, with
`i ∉ S`, then on the subsets of `S` the differential of the contraction `ι_i ω` is `D i ω`. -/
private theorem koszulCochainDifferential_koszulCochainContraction_apply_of_subset {S : Finset ι}
    {i : ι} (hi : i ∉ S) {ω : Finset ι → M}
    (hdω : ∀ J ⊆ insert i S, koszulCochainDifferential D ω J = 0) {J : Finset ι} (hJ : J ⊆ S) :
    koszulCochainDifferential D (koszulCochainContraction R i ω) J = D i (ω J) := by
  have := congr_fun (koszulCochainDifferential_koszulCochainContraction_add D i ω) J
  rwa [Pi.add_apply, koszulCochainContraction_apply, ite_eq_right fun h ↦ hi (hJ h),
    hdω _ (insert_subset_insert i hJ), smul_zero, add_zero] at this

/-- **The part of a cocycle avoiding `i`.** Under the hypotheses of the inductive step, the part
`a` of a cocycle `ω` for `insert i S` supported on the index sets avoiding `i` is a cocycle for
`S`, and it is a relative coboundary: by induction below the top degree, and by the regularity of
`D i` in the top degree, where `D i a = d (ι_i ω)`. -/
private theorem isRelCoboundary_ite {S : Finset ι} {i : ι} (hi : i ∉ S)
    (hS : ∀ q < #S, ∀ ω ∈ koszulCochains R ι M q, (∀ J, ¬ J ⊆ S → ω J = 0) →
      (∀ J ⊆ S, koszulCochainDifferential D ω J = 0) → IsRelCoboundary D S q ω)
    (hreg : (⨆ j ∈ S, LinearMap.range (D j)).comap (D i) ≤ ⨆ j ∈ S, LinearMap.range (D j))
    {q : ℕ} (hq : q < #S + 1) {ω : Finset ι → M} (hω : ω ∈ koszulCochains R ι M q)
    (hωS : ∀ J, ¬ J ⊆ insert i S → ω J = 0)
    (hdω : ∀ J ⊆ insert i S, koszulCochainDifferential D ω J = 0) :
    IsRelCoboundary D S q fun J ↦ if i ∈ J then 0 else ω J := by
  have ha : (fun J ↦ if i ∈ J then 0 else ω J) ∈ koszulCochains R ι M q :=
    mem_koszulCochains.2 fun J hJ ↦ by simp [mem_koszulCochains.1 hω J hJ]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hq) with hlt | rfl
  · refine hS q hlt _ ha (fun J hJ ↦ ?_) fun J hJ ↦ ?_
    · split_ifs with hiJ
      · rfl
      · exact hωS J fun h ↦ hJ ((subset_insert_iff_of_notMem hiJ).1 h)
    · have hiJ : i ∉ J := fun h ↦ hi (hJ h)
      rw [koszulCochainDifferential_apply_congr D (ω' := ω) fun j _ ↦ by simp [mem_erase, hiJ]]
      exact hdω J (hJ.trans (subset_insert i S))
  · refine isRelCoboundary_card (b := koszulCochainContraction R i ω) ha ?_ hreg
    rw [koszulCochainDifferential_koszulCochainContraction_apply_of_subset hi hdω subset_rfl]
    simp [hi]

/-- **The reconstruction in the inductive step.** Let `i ∉ S` and let `ω` be supported on the
subsets of `insert i S`. If `c` (of degree `p`) and `c'` (of degree `p - 1`) are supported on the
subsets of `S`, and on the subsets of `S` we have `d c = ω` and `d c' = ι_i ω - D i c`, then `ω` is
a relative coboundary for `insert i S`, namely the differential of `c - e_i ∧ c'`. -/
private theorem isRelCoboundary_insert_succ {S : Finset ι} {i : ι} (hi : i ∉ S) {p : ℕ}
    {ω c c' : Finset ι → M} (hc : c ∈ koszulCochains R ι M p) (hcS : ∀ J, ¬ J ⊆ S → c J = 0)
    (hc'deg : ∀ J, #J + 1 ≠ p → c' J = 0) (hc'S : ∀ J, ¬ J ⊆ S → c' J = 0)
    (hdc : ∀ J ⊆ S, koszulCochainDifferential D c J = ω J)
    (hdc' : ∀ J ⊆ S, koszulCochainDifferential D c' J =
      koszulCochainContraction R i ω J - D i (c J)) :
    IsRelCoboundary D (insert i S) (p + 1) ω := by
  -- the correction `- e_i ∧ c'`
  set ε : Finset ι → M := fun J ↦ if i ∈ J then -(basisEraseSign i J • c' (J.erase i)) else 0
  have hε : ∀ J, i ∉ J → ε J = 0 := fun J hiJ ↦ by simp [ε, hiJ]
  have hιε : koszulCochainContraction R i (c + ε) = -c' := funext fun K ↦ by
    rw [koszulCochainContraction_apply]
    split_ifs with hiK
    · rw [Pi.neg_apply, hc'S K fun h ↦ hi (h hiK), neg_zero]
    · rw [Pi.add_apply, hcS _ fun h ↦ hi (h (mem_insert_self i K)), zero_add]
      simp [ε, erase_insert hiK, smul_smul, Int.units_mul_self]
  refine ⟨c + ε, mem_koszulCochains.2 fun J hJ ↦ ?_, fun J hJ ↦ ?_, fun J hJ ↦ ?_⟩
  · rw [Pi.add_apply, mem_koszulCochains.1 hc J hJ, zero_add]
    by_cases hiJ : i ∈ J
    · simp only [ε, hiJ, ite_true]
      rw [hc'deg _ (by rw [card_erase_of_mem hiJ]; have := card_pos.2 ⟨i, hiJ⟩; omega),
        smul_zero, neg_zero]
    · exact hε J hiJ
  · rw [Pi.add_apply, hcS J fun h ↦ hJ (h.trans (subset_insert i S)), zero_add]
    by_cases hiJ : i ∈ J
    · simp only [ε, hiJ, ite_true]
      rw [hc'S _ fun h ↦ hJ ?_, smul_zero, neg_zero]
      rw [← insert_erase hiJ]
      exact insert_subset_insert i h
    · exact hε J hiJ
  · by_cases hiJ : i ∈ J
    · -- Cartan's formula at `J ∖ {i}`
      have hJ' : J.erase i ⊆ S :=
        (subset_insert_iff_of_notMem (notMem_erase i J)).1 ((erase_subset i J).trans hJ)
      -- at `K = J ∖ {i}`, `d (ι_i (c + ε)) K + ι_i (d (c + ε)) K = D i ((c + ε) K)` with
      -- `ι_i (c + ε) = -c'`, `d c' K = ι_i ω K - D i (c K)` and `ε K = 0`
      have hK := congr_fun (koszulCochainDifferential_koszulCochainContraction_add D i (c + ε))
        (J.erase i)
      simp only [hιε, map_neg, Pi.add_apply, Pi.neg_apply, hdc' _ hJ', Function.comp_apply,
        koszulCochainContraction_apply, notMem_erase, ite_false, insert_erase hiJ,
        hε _ (notMem_erase i J), add_zero] at hK
      have key : basisEraseSign i J • koszulCochainDifferential D (c + ε) J =
          basisEraseSign i J • ω J := by
        linear_combination (norm := abel) hK
      exact (smul_left_cancel_iff _).1 key
    · rw [koszulCochainDifferential_apply_congr D (ω' := c) fun j _ ↦ by
        rw [Pi.add_apply, hε _ fun h ↦ hiJ (mem_of_mem_erase h), add_zero],
        hdc J ((subset_insert_iff_of_notMem hiJ).1 hJ)]

/-- **The inductive step.** Suppose that, for cochains supported on the subsets of `S`, the Koszul
complex of the `D j` with `j ∈ S` is exact below degree `#S`, and that `D i`, for `i ∉ S`, is
injective modulo `∑_{j ∈ S} range (D j)`. Then the same holds for `insert i S` below degree
`#S + 1`. A cocycle `ω` is split as `a + e_i ∧ b`, with `b = ι_i ω`; then `a` is a cocycle for `S`
and `D i a = d b`, so `a = d c`, the cocycle `b - D i c` is `d c'`, and `ω = d (c - e_i ∧ c')`. -/
private theorem isRelCoboundary_insert (hD : Pairwise fun i j ↦ Commute (D i) (D j))
    {S : Finset ι} {i : ι} (hi : i ∉ S)
    (hS : ∀ q < #S, ∀ ω ∈ koszulCochains R ι M q, (∀ J, ¬ J ⊆ S → ω J = 0) →
      (∀ J ⊆ S, koszulCochainDifferential D ω J = 0) → IsRelCoboundary D S q ω)
    (hreg : (⨆ j ∈ S, LinearMap.range (D j)).comap (D i) ≤ ⨆ j ∈ S, LinearMap.range (D j))
    {q : ℕ} (hq : q < #S + 1) {ω : Finset ι → M} (hω : ω ∈ koszulCochains R ι M q)
    (hωS : ∀ J, ¬ J ⊆ insert i S → ω J = 0)
    (hdω : ∀ J ⊆ insert i S, koszulCochainDifferential D ω J = 0) :
    IsRelCoboundary D (insert i S) q ω := by
  have ha := isRelCoboundary_ite hi hS hreg hq hω hωS hdω
  have hiS : ∀ {J : Finset ι}, J ⊆ S → i ∉ J := fun hJ h ↦ hi (hJ h)
  -- the contraction `b = ι_i ω`, supported on the subsets of `S`
  have hbS : ∀ J, ¬ J ⊆ S → koszulCochainContraction R i ω J = 0 := fun J hJ ↦ by
    rw [koszulCochainContraction_apply]
    split_ifs with hiJ
    · rfl
    · rw [hωS (insert i J) fun h ↦ hJ ((subset_insert_iff_of_notMem hiJ).1
        ((subset_insert i J).trans h)), smul_zero]
  cases q with
  | zero =>
    intro J hJ
    by_cases hiJ : i ∈ J
    · rw [mem_koszulCochains.1 hω J (card_ne_zero.2 ⟨i, hiJ⟩)]
    · simpa [hiJ] using ha J ((subset_insert_iff_of_notMem hiJ).1 hJ)
  | succ p =>
    obtain ⟨c, hc, hcS, hdc⟩ := ha
    have hcomm : ∀ j, Commute (D j) (D i) := fun j ↦ by
      rcases eq_or_ne j i with rfl | hji
      · exact Commute.refl _
      · exact hD hji
    -- the cocycle `b - D i c` for `S`
    have hb' : koszulCochainContraction R i ω - D i ∘ c ∈ koszulCochains R ι M p :=
      mem_koszulCochains.2 fun J hJ ↦ by
        rw [Pi.sub_apply, Function.comp_apply, mem_koszulCochains.1 hc J hJ, map_zero, sub_zero]
        exact mem_koszulCochains.1 (koszulCochainContraction_mem_koszulCochains i hω) J hJ
    have hdb' : ∀ J ⊆ S, koszulCochainDifferential D
        (koszulCochainContraction R i ω - D i ∘ c) J = 0 := fun J hJ ↦ by
      rw [map_sub, koszulCochainDifferential_comp_of_commute D hcomm, Pi.sub_apply,
        Function.comp_apply, koszulCochainDifferential_koszulCochainContraction_apply_of_subset hi
          hdω hJ, hdc J hJ]
      simp [hiS hJ]
    obtain ⟨c', hc'deg, hc'S, hdc'⟩ := (hS p (by omega) _ hb' (fun J hJ ↦ by
      simp [hbS J hJ, hcS J hJ]) hdb').exists
    exact isRelCoboundary_insert_succ hi hc hcS hc'deg hc'S
      (fun J hJ ↦ by simp [hdc J hJ, hiS hJ]) hdc'

variable (D) in
/-- **Koszul cohomology vanishes below the length of a regular sequence of endomorphisms.** Let
`D` be a pairwise commuting family of endomorphisms of `M`, enumerated by `e : Fin n ≃ ι`, such
that each `D (e k)` is injective modulo `∑_{j < k} range (D (e j))`: if `D (e k) m` lies in that
sum, so does `m`. Then the Koszul complex of `D` is exact in every degree `q < n`: every cocycle of
degree `q` is a coboundary. The enumeration need not be monotone for the order of `ι` used to
write the Koszul differential. -/
theorem koszulCocycles_le_koszulCoboundaries_of_comap_le
    (hD : Pairwise fun i j ↦ Commute (D i) (D j)) {n : ℕ} (e : Fin n ≃ ι)
    (hreg : ∀ k : Fin n, (⨆ (j : Fin n) (_ : j < k), LinearMap.range (D (e j))).comap (D (e k)) ≤
      ⨆ (j : Fin n) (_ : j < k), LinearMap.range (D (e j)))
    {q : ℕ} (hq : q < n) : koszulCocycles D q ≤ koszulCoboundaries D q := by
  -- the first `k` indices of the enumeration
  set S : ℕ → Finset ι := fun k ↦ (univ.filter fun a : Fin n ↦ (a : ℕ) < k).map e.toEmbedding
  have hmemS : ∀ k j, j ∈ S k ↔ (e.symm j : ℕ) < k := fun k j ↦ by simp [S, mem_map_equiv]
  have key : ∀ k ≤ n, #(S k) = k ∧ ∀ q < #(S k), ∀ ω ∈ koszulCochains R ι M q,
      (∀ J, ¬ J ⊆ S k → ω J = 0) → (∀ J ⊆ S k, koszulCochainDifferential D ω J = 0) →
        IsRelCoboundary D (S k) q ω := by
    intro k hk
    induction k with
    | zero =>
      have : S 0 = ∅ := eq_empty_of_forall_notMem fun j ↦ by simp [hmemS]
      simp [this]
    | succ k ih =>
      obtain ⟨hcard, ih⟩ := ih (by omega)
      set x := e ⟨k, by omega⟩
      have hx : x ∉ S k := by simp [hmemS, x]
      have hins : S (k + 1) = insert x (S k) := by
        ext j
        rw [mem_insert, hmemS, hmemS, ← e.symm_apply_eq, Fin.ext_iff,
          show ((⟨k, by omega⟩ : Fin n) : ℕ) = k from rfl]
        omega
      rw [hins, card_insert_of_notMem hx, hcard]
      refine ⟨rfl, fun q hq ω hω hωS hdω ↦ isRelCoboundary_insert hD hx ih ?_ (by omega) hω
        hωS hdω⟩
      -- the indices in `S k` are those enumerated before `k`
      have hsup : ⨆ j ∈ S k, LinearMap.range (D j) =
          ⨆ (j : Fin n) (_ : j < ⟨k, by omega⟩), LinearMap.range (D (e j)) := by
        refine le_antisymm (iSup₂_le fun j hj ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
        · rw [hmemS] at hj
          rw [← e.apply_symm_apply j]
          exact le_iSup₂_of_le (e.symm j) (Fin.lt_def.2 hj) le_rfl
        · refine le_iSup₂_of_le (e j) ?_ le_rfl
          rw [hmemS, e.symm_apply_apply]
          exact Fin.lt_def.1 hj
      rw [hsup]
      exact hreg _
  obtain ⟨hcard, hn⟩ := key n le_rfl
  have hall : ∀ J, J ⊆ S n := fun J j _ ↦ (hmemS n j).2 (e.symm j).isLt
  intro ω hω
  rw [mem_koszulCocycles] at hω
  have h := hn q (by omega) ω hω.1 (fun J hJ ↦ absurd (hall J) hJ)
    (fun J _ ↦ by rw [hω.2, Pi.zero_apply])
  cases q with
  | zero =>
    rw [koszulCoboundaries_zero]
    exact (Submodule.mem_bot R).2 (funext fun J ↦ h J (hall J))
  | succ p =>
    obtain ⟨η, hη, -, hdη⟩ := h
    exact (mem_koszulCoboundaries_succ D).2 ⟨η, hη, funext fun J ↦ hdη J (hall J)⟩

section CommSemiring

open Pointwise

variable {R ι M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The range of the multiplication by `r` on `M` is the submodule `r M`. -/
theorem range_smul_one_eq_smul_top (r : R) :
    LinearMap.range (r • 1 : Module.End R M) = r • (⊤ : Submodule R M) := by
  ext m
  simp [Submodule.mem_smul_pointwise_iff_exists, eq_comm]

/-- The ranges of the multiplications by the `x i`, `i ∈ s`, on `M` add up to the submodule
`(x i : i ∈ s) M`. -/
theorem iSup_range_smul_one_eq_span_smul_top (x : ι → R) (s : Set ι) :
    ⨆ i ∈ s, LinearMap.range (x i • 1 : Module.End R M) =
      Ideal.span (x '' s) • (⊤ : Submodule R M) := by
  simp_rw [Submodule.span_smul_eq, Submodule.set_smul_eq_iSup, iSup_image,
    range_smul_one_eq_smul_top]

end CommSemiring

section CommRing

variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

variable [LinearOrder ι]

/-- **The cohomological Koszul complex of a weakly regular sequence is exact below its length.**
If `x`, enumerated by `e : Fin n ≃ ι`, is a weakly regular sequence on `M`, then the Koszul complex
of the multiplications by the `x i` on `M` is exact in every degree `q < n`. Its top cohomology is
`M ⧸ (x) M` (`TauCeti.koszulTopCohomologyEquiv` with
`TauCeti.iSup_range_smul_one_eq_span_smul_top`). -/
theorem koszulCocycles_le_koszulCoboundaries_of_isWeaklyRegular (x : ι → R) {n : ℕ}
    (e : Fin n ≃ ι) (hx : RingTheory.Sequence.IsWeaklyRegular M (List.ofFn (x ∘ e)))
    {q : ℕ} (hq : q < n) :
    koszulCocycles (fun i ↦ (x i • 1 : Module.End R M)) q ≤
      koszulCoboundaries (fun i ↦ (x i • 1 : Module.End R M)) q := by
  refine koszulCocycles_le_koszulCoboundaries_of_comap_le _ (fun i j _ ↦ ?_) e (fun k m hm ↦ ?_) hq
  · exact (Commute.one_right _).smul_left _ |>.smul_right _
  · -- `∑_{j < k} range (x (e j))` is the submodule `(x (e 0), …, x (e (k - 1))) M`
    have hN : ⨆ (j : Fin n) (_ : j < k), LinearMap.range (x (e j) • 1 : Module.End R M) =
        Ideal.ofList ((List.ofFn (x ∘ e)).take k) • (⊤ : Submodule R M) := by
      refine (iSup_range_smul_one_eq_span_smul_top (x ∘ e) {j | (j : ℕ) < k}).trans ?_
      rw [← Fin.ofFn_take_eq_take_ofFn k.isLt.le, Ideal.ofList_ofFn,
        show Fin.take k k.isLt.le (x ∘ e) = (x ∘ e) ∘ Fin.castLE k.isLt.le from
          funext (Fin.take_apply _ _ _),
        Set.range_comp, Fin.range_castLE]
    have hreg := hx.regular_mod_prev k (by simp)
    rw [List.getElem_ofFn] at hreg
    rw [hN] at hm ⊢
    rw [Submodule.mem_comap, LinearMap.smul_apply, one_apply_eq_self] at hm
    rw [← Submodule.Quotient.mk_eq_zero] at hm ⊢
    simp only [Function.comp_apply, Fin.eta] at hreg
    exact hreg.right_eq_zero_of_smul (by rw [← Submodule.Quotient.mk_smul, hm])

end CommRing

end TauCeti
