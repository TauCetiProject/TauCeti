/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Basis.String
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.Seminormal
import TauCeti.Basic.PEquiv

/-!
# The crystal of a crystal basis

Let `V` be a vector space with independent subspaces `P_μ` indexed by the weights of a Cartan datum,
and with operators `Fᵢ`, `Eᵢ` such that `Eᵢ` maps `P_μ` to `P_(μ + αᵢ)`. Let `(L, B)` be a crystal
basis of `V` such that for every `b ∈ B` and every `i` some power of `Eᵢ` maps `b` into `𝔪 L`. Then
`B` is an upper seminormal crystal: `eᵢ b = b'` when `Eᵢ b ≡ b'` modulo `𝔪 L`, and `fᵢ b = b'` when
`Fᵢ b ≡ b'`. So `εᵢ b` is the largest `n` with `Eᵢⁿ b ∉ 𝔪 L`. In this generality the construction
applies to the negative half of a quantized enveloping algebra, where the operators `Fᵢ` do not act
nilpotently.

For an integrable module, every weight vector is a sum of members of strings `v 0, …, v N` for `Fᵢ`
and `Eᵢ`, where the weight of `v n` has pairing `N - 2n` with `hᵢ`. Then the crystal is seminormal:
also `φᵢ b` is the largest `n` with `Fᵢⁿ b ∉ 𝔪 L`. This applies to Kashiwara's operators at `v = 0`
and to Lusztig's operators at `v = ∞`.

## Main definitions

* `TauCeti.IsCrystalBasis.crystal`: the crystal on `B`.
* `TauCeti.IsWeightString`: strings with the weights of an `sl₂`-string.

## Main results

* `TauCeti.IsStringSum.exists_pow_E_mem`: the operators `Eᵢ` are nilpotent on sums of members of
  such strings, as the construction of the crystal needs.
* `TauCeti.IsCrystalBasis.mem_of_isOperatorString`: if the members of a string for `Fᵢ` and `Eᵢ` lie
  in `B` and the first one has weight `μ`, then the member `v k` has weight `μ - k αᵢ`.
* `TauCeti.IsCrystalBasis.isUpperSeminormal_crystal`: the crystal is upper seminormal.
* `TauCeti.IsCrystalBasis.crystal_ε_lt_iff`: `εᵢ b < n` exactly when `Eᵢⁿ b ∈ 𝔪 L`.
* `TauCeti.IsCrystalBasis.isSeminormal_crystal`: the crystal is seminormal if every `b ∈ B` is a sum
  of members of strings with the weights of an `sl₂`-string.
* `TauCeti.IsCrystalBasis.crystal_φ_lt_iff`: under this condition `φᵢ b < n` exactly when
  `Fᵢⁿ b ∈ 𝔪 L`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.2.
-/

public section

open Module IsLocalRing

namespace TauCeti

variable {ι X Y K O V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace IsCrystalBasis

variable [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]
  {F E : ι → End K V} {P : X → Submodule K V} {L : Submodule O V} {B : Set V}

/-! ### An operator as a partial map on `B` -/

/-- The operator `Fᵢ` modulo `𝔪 L`, as a partial bijection of `B`: it sends `b` to the `b'` with
`Fᵢ b ≡ b'`, if there is one. For `Eᵢ` use `h.symm`. -/
private noncomputable def step (h : IsCrystalBasis F E P L B) (i : ι) : B ≃. B :=
  .ofRel (fun b b' => F i b - b' ∈ maximalIdeal O • L)
    (fun _ c c' hc hc' => Subtype.ext <| h.eq_of_sub_mem_smul c.property c'.property
      (by simpa using sub_mem hc' hc))
    fun b b' c hb hb' => Subtype.ext <| h.eq_of_sub_mem_smul b.property b'.property <| by
      simpa using sub_mem ((h.F_sub_mem_iff i b' b'.property c c.property).1 hb')
        ((h.F_sub_mem_iff i b b.property c c.property).1 hb)

private theorem step_eq_some_iff (h : IsCrystalBasis F E P L B) {i : ι} {b b' : B} :
    h.step i b = some b' ↔ F i b - b' ∈ maximalIdeal O • L :=
  PEquiv.ofRel_eq_some_iff

private theorem iterate_step_eq_none_iff (h : IsCrystalBasis F E P L B) (i : ι) (n : ℕ) (b : B) :
    Option.iterate (h.step i) n b = none ↔ (F i ^ n) (b : V) ∈ maximalIdeal O • L := by
  induction n generalizing b with
  | zero => simpa using h.notMem_smul b.property
  | succ n ih =>
    rw [Option.iterate_succ, pow_succ, mul_apply_eq_comp]
    rcases h.F_mem_or_exists i b b.property with h0 | ⟨b', hb', hc⟩
    · have hnone : h.step i b = none := PEquiv.ofRel_eq_none_iff.2 fun b' hb' =>
        h.notMem_smul b'.property (by simpa using sub_mem h0 hb')
      have h0' := (h.pow_F_mem_iff_of_sub_mem i (y := 0) (by simpa using h0) n).2 (by simp)
      simp [hnone, h0']
    · have hsome : h.step i b = some ⟨b', hb'⟩ := h.step_eq_some_iff.2 hc
      rw [hsome, Option.bind_some]
      exact (ih _).trans (h.pow_F_mem_iff_of_sub_mem i hc n).symm

/-! ### The crystal -/

variable [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
  (hE : ∀ i μ, ∀ x ∈ P μ, E i x ∈ P (μ + D.root i))
  (hnil : ∀ i, ∀ b ∈ B, ∃ n : ℕ, (E i ^ n) b ∈ maximalIdeal O • L)

/-- **The crystal of a crystal basis** `(L, B)`, for independent subspaces `P_μ` and operators `Eᵢ`
that map `P_μ` to `P_(μ + αᵢ)` and are nilpotent on every `b ∈ B` modulo `𝔪 L`. The operators `eᵢ`
and `fᵢ` are `Eᵢ` and `Fᵢ` modulo `𝔪 L`, `εᵢ b` counts how often `eᵢ` can be applied to `b`, and
`φᵢ b = εᵢ b + ⟨wt b, hᵢ⟩`. -/
noncomputable def crystal : KashiwaraCrystal D B :=
  .ofLocallyNilpotent (fun b => (h.exists_mem b b.property).choose) (fun i => h.symm.step i)
    (fun i => h.step i)
    (fun i b b' => by
      rw [h.step_eq_some_iff, h.symm.step_eq_some_iff]
      exact h.F_sub_mem_iff i b b.property b' b'.property)
    (fun i b b' hb => by
      have hc := h.symm.step_eq_some_iff.1 hb
      exact (h.index_eq_of_sub_mem hP (hE i _ _ (h.exists_mem b b.property).choose_spec)
        (h.exists_mem b' b'.property).choose_spec hc fun hmem =>
          h.notMem_smul b'.property (by simpa using sub_mem hmem hc)).symm)
    fun i b => (hnil i b b.property).imp fun n =>
      (h.symm.iterate_step_eq_none_iff i n b).2

variable {i : ι} {b b' : B} {n : ℕ}

private theorem crystal_e : (h.crystal hP hE hnil).e i = h.symm.step i :=
  funext fun _ => KashiwaraCrystal.ofLocallyNilpotent_e ..

private theorem crystal_f : (h.crystal hP hE hnil).f i = h.step i :=
  funext fun _ => KashiwaraCrystal.ofLocallyNilpotent_f ..

/-- The weight in the crystal is the weight of the vector. -/
theorem mem_crystal_wt (b : B) : (b : V) ∈ P ((h.crystal hP hE hnil).wt b) := by
  rw [crystal, KashiwaraCrystal.ofLocallyNilpotent_wt]
  exact (h.exists_mem b b.property).choose_spec

/-- The weight of `b ∈ P_μ` in the crystal is `μ`. -/
theorem crystal_wt_eq {μ : X} (hb : (b : V) ∈ P μ) : (h.crystal hP hE hnil).wt b = μ :=
  h.index_eq_of_sub_mem hP (h.mem_crystal_wt hP hE hnil b) hb (by simp) (h.notMem_smul b.property)

/-- `eᵢ b = b'` in the crystal exactly when `Eᵢ b ≡ b'` modulo `𝔪 L`. -/
@[simp]
theorem crystal_e_eq_some_iff :
    (h.crystal hP hE hnil).e i b = some b' ↔ E i b - b' ∈ maximalIdeal O • L := by
  rw [crystal_e, h.symm.step_eq_some_iff]

/-- `fᵢ b = b'` in the crystal exactly when `Fᵢ b ≡ b'` modulo `𝔪 L`. -/
@[simp]
theorem crystal_f_eq_some_iff :
    (h.crystal hP hE hnil).f i b = some b' ↔ F i b - b' ∈ maximalIdeal O • L := by
  rw [crystal_f, h.step_eq_some_iff]

/-- `eᵢⁿ b = 0` in the crystal exactly when `Eᵢⁿ b ∈ 𝔪 L`. -/
@[simp]
theorem iterate_crystal_e_eq_none_iff : Option.iterate ((h.crystal hP hE hnil).e i) n b = none ↔
    (E i ^ n) (b : V) ∈ maximalIdeal O • L := by
  rw [crystal_e]
  exact h.symm.iterate_step_eq_none_iff i n b

/-- `fᵢⁿ b = 0` in the crystal exactly when `Fᵢⁿ b ∈ 𝔪 L`. -/
@[simp]
theorem iterate_crystal_f_eq_none_iff : Option.iterate ((h.crystal hP hE hnil).f i) n b = none ↔
    (F i ^ n) (b : V) ∈ maximalIdeal O • L := by
  rw [crystal_f]
  exact h.iterate_step_eq_none_iff i n b

/-- `eᵢ b = 0` in the crystal exactly when `Eᵢ b ∈ 𝔪 L`. -/
@[simp]
theorem crystal_e_eq_none_iff :
    (h.crystal hP hE hnil).e i b = none ↔ E i b ∈ maximalIdeal O • L := by
  simpa using h.iterate_crystal_e_eq_none_iff hP hE hnil (i := i) (b := b) (n := 1)

/-- `fᵢ b = 0` in the crystal exactly when `Fᵢ b ∈ 𝔪 L`. -/
@[simp]
theorem crystal_f_eq_none_iff :
    (h.crystal hP hE hnil).f i b = none ↔ F i b ∈ maximalIdeal O • L := by
  simpa using h.iterate_crystal_f_eq_none_iff hP hE hnil (i := i) (b := b) (n := 1)

/-- **The crystal of a crystal basis is upper seminormal.** -/
@[simp]
theorem isUpperSeminormal_crystal : (h.crystal hP hE hnil).IsUpperSeminormal :=
  KashiwaraCrystal.isUpperSeminormal_ofLocallyNilpotent _ _ _ _ _ _

/-- `εᵢ b < n` exactly when `Eᵢⁿ b ∈ 𝔪 L`. So `εᵢ b` is the largest `n` with `Eᵢⁿ b ∉ 𝔪 L`. -/
theorem crystal_ε_lt_iff :
    (h.crystal hP hE hnil).ε i b < n ↔ (E i ^ n) (b : V) ∈ maximalIdeal O • L := by
  rw [← h.iterate_crystal_e_eq_none_iff hP hE hnil, ← not_le,
    ← (h.isUpperSeminormal_crystal hP hE hnil).isSome_iterate_e_iff, Option.not_isSome_iff_eq_none]

include h hP in
/-- Let `v` be a string of length `N` for `Fᵢ` and `Eᵢ` with `v 0, …, v N` in a crystal basis `B`,
let the subspaces `P_ν` be independent and let `Eᵢ` map each `P_ν` to `P_(ν + αᵢ)`. If `v 0` has
weight `μ`, then `v k` has weight `μ - k αᵢ`. -/
theorem mem_of_isOperatorString {v : ℕ → V} {N : ℕ} (hv : IsOperatorString (F i) (E i) v N)
    (hB : ∀ k ≤ N, v k ∈ B) (hEi : ∀ ν, ∀ x ∈ P ν, E i x ∈ P (ν + D.root i)) {μ : X}
    (h₀ : v 0 ∈ P μ) (k : ℕ) : v k ∈ P (μ - k • D.root i) := by
  rcases le_or_gt k N with hk | hk
  · induction k with
    | zero => simpa using h₀
    | succ k ih =>
      obtain ⟨ν, hν⟩ := h.exists_mem _ (hB _ hk)
      have hEk := hEi ν _ hν
      rw [hv.right_apply_succ k hk] at hEk
      have hνk : ν + D.root i = μ - k • D.root i :=
        h.index_eq_of_sub_mem hP hEk (ih (Nat.le_of_succ_le hk)) (by simp)
          (h.notMem_smul (hB _ (Nat.le_of_succ_le hk)))
      rwa [succ_nsmul, ← sub_sub, ← hνk, add_sub_cancel_right]
  · rw [hv.eq_zero k hk]
    exact zero_mem _

end IsCrystalBasis

/-! ### Integrable modules -/

variable [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}

/-- A string `v 0, …, v N` for `Fᵢ` and `Eᵢ` whose members have the weights of an `sl₂`-string: the
weight of `v n` has pairing `N - 2n` with `hᵢ`. -/
structure IsWeightString (D : CartanDatum ι X Y) (F E : ι → End K V) (P : X → Submodule K V) (i : ι)
    (v : ℕ → V) (N : ℕ) : Prop where
  isOperatorString : IsOperatorString (F i) (E i) v N
  exists_mem : ∀ n ≤ N, ∃ μ, v n ∈ P μ ∧ D.pairing μ (D.coroot i) = (N : ℤ) - 2 * n

/-- Let `x` be a sum of members of strings for `Fᵢ` and `Eᵢ` with the weights of an `sl₂`-string.
Then some power of `Eᵢ` maps `x` into any given set that contains `0`, for instance a submodule. -/
theorem IsStringSum.exists_pow_E_mem {F E : ι → End K V} {P : X → Submodule K V} {i : ι} {x : V}
    (hx : IsStringSum (IsWeightString D F E P i) x) {S : Type*} [SetLike S V] [ZeroMemClass S V]
    (M : S) : ∃ n : ℕ, (E i ^ n) x ∈ M := by
  obtain ⟨n, hn⟩ := hx.exists_pow_right_apply_eq_zero fun _ _ hv => hv.isOperatorString
  exact ⟨n, hn ▸ zero_mem _⟩

namespace IsCrystalBasis

variable [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]
  {F E : ι → End K V} {P : X → Submodule K V} {L : Submodule O V} {B : Set V}
  (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
  (hE : ∀ i μ, ∀ x ∈ P μ, E i x ∈ P (μ + D.root i))
  (hS : ∀ i, ∀ b ∈ B, IsStringSum (IsWeightString D F E P i) b)

include hS

/-- If every `b ∈ B` is a sum of members of strings with the weights of an `sl₂`-string, then
`φᵢ b < n` exactly when `Fᵢⁿ b ∈ 𝔪 L`. So `φᵢ b` is the largest `n` with `Fᵢⁿ b ∉ 𝔪 L`. -/
theorem crystal_φ_lt_iff {i : ι} {b : B} {n : ℕ} :
    (h.crystal hP hE fun i b hb => (hS i b hb).exists_pow_E_mem _).φ i b < n ↔
      (F i ^ n) (b : V) ∈ maximalIdeal O • L := by
  have hnil (i : ι) (b : V) (hb : b ∈ B) : ∃ n : ℕ, (E i ^ n) b ∈ maximalIdeal O • L :=
    (hS i b hb).exists_pow_E_mem _
  obtain ⟨v, N, r, hv, hr, -, hv₀, hbv⟩ :=
    h.exists_string (fun _ _ hv => hv.isOperatorString) (hS i) b.property
  obtain ⟨μ, hμ, hμN⟩ := hv.exists_mem r hr
  have hwt : (h.crystal hP hE hnil).wt b = μ :=
    h.index_eq_of_sub_mem hP (h.mem_crystal_wt hP hE hnil b) hμ hbv (h.notMem_smul b.property)
  obtain ⟨e, he⟩ := (h.isUpperSeminormal_crystal hP hE hnil).exists_natCast_eq_ε i b
  have her : e = r := by
    have key (j : ℕ) : e < j ↔ r < j := by
      rw [← h.pow_E_mem_iff_of_string hv.isOperatorString hv₀ hr hbv,
        ← h.crystal_ε_lt_iff hP hE hnil, ← he]
      norm_cast
    have h1 := key r
    have h2 := key e
    omega
  rw [h.pow_F_mem_iff_of_string hv.isOperatorString hv₀ hbv, KashiwaraCrystal.φ_eq_ε_add, hwt,
    ← he, her]
  norm_cast
  omega

/-- **The crystal of a crystal basis is seminormal**, if every `b ∈ B` is a sum of members of
strings with the weights of an `sl₂`-string. -/
theorem isSeminormal_crystal : (h.crystal hP hE fun i b hb =>
    (hS i b hb).exists_pow_E_mem _).IsSeminormal where
  isSome_iterate_e_iff := (h.isUpperSeminormal_crystal hP hE _).isSome_iterate_e_iff
  isSome_iterate_f_iff i n b := by
    rw [← not_lt, h.crystal_φ_lt_iff hP hE hS, ← h.iterate_crystal_f_eq_none_iff hP hE,
      Option.isSome_iff_ne_none]

end IsCrystalBasis

end TauCeti
