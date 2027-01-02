/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.End.OperatorString
public import TauCeti.RepresentationTheory.Crystal.Basis.Basic
public import TauCeti.RepresentationTheory.Crystal.IsotypicLattice

/-!
# Strings in a crystal basis

Let `(L, B)` be a crystal basis of `V` for operators `Fₖ`, `Eₖ`. Suppose that every `b ∈ B` is a sum
of members of strings of `Fₖ` and `Eₖ`, as it is for Kashiwara's and Lusztig's operators on an
integrable module over a quantized enveloping algebra. Then every `b ∈ B` is, modulo `𝔪 L`, a member
`v n` of a single string `v`, with `v 0 ∈ L` and `v 0 ∉ 𝔪 L`. If `v` has length `N`, then
`Eₖʲ b ∈ 𝔪 L` exactly for `j > n`, and `Fₖʲ b ∈ 𝔪 L` exactly for `j > N - n`.

The strings are taken from a class `C`, a predicate on sequences and lengths. In the examples it
says that `v n = fₖ^(n) u` for a weight vector `u` killed by `eₖ`, and that `N` is the pairing of
its weight with the coroot.

## Main results

* `TauCeti.IsCrystalBasis.le_span_string`: the lattice is spanned by members of strings.
* `TauCeti.IsCrystalBasis.exists_string`: members of `B` lie on strings modulo `𝔪 L`.
* `TauCeti.IsCrystalBasis.pow_E_mem_iff_of_string`,
  `TauCeti.IsCrystalBasis.pow_F_mem_iff_of_string`: the powers of the operators on such a member.
* `TauCeti.IsCrystalBasis.exists_pow_E_mem_of_isOperatorString`: some power of `Eₖ` maps a given
  member of a string into `𝔪 L`.
* `Module.Basis.isCrystalBasis_of_isOperatorString`: a basis over the field that is a string is a
  crystal basis.
* `Module.Basis.isRaisingBasis_of_isOperatorString`: it is also a raising basis, with the first
  member as distinguished member.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.2.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  Chapter 16.
-/

public section

open Module IsLocalRing

namespace TauCeti

section Field

variable {κ X K O V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]
  {F E : κ → End K V} {P : X → Submodule K V}

namespace IsCrystalBasis

variable {L : Submodule O V} {B : Set V} {C : (ℕ → V) → ℕ → Prop} {k : κ}

/-- The lattice of a crystal basis is spanned by the members `v n` of the strings in `C` with first
vector `v 0 ∈ L`, if every member of `L` in a `P_μ` is a sum of members of strings in `C`. -/
theorem le_span_string (h : IsCrystalBasis F E P L B)
    (hC : ∀ v N, C v N → IsOperatorString (F k) (E k) v N)
    (hP : ∀ μ, ∀ x ∈ L, x ∈ P μ → IsStringSum C x) :
    L ≤ Submodule.span O {x | ∃ v N n, C v N ∧ v 0 ∈ L ∧ n ≤ N ∧ v n = x} := by
  refine h.le_iSup.trans (iSup_le fun μ x hx => ?_)
  exact AddSubmonoid.closure_le (S := (Submodule.span O _).toAddSubmonoid) |>.2
    Submodule.subset_span <|
    (hP μ x hx.1 hx.2).mem_closure hC (S := L.toAddSubgroup) (h.F_mem k) (h.E_mem k) hx.1

/-- The members of a string whose first vector lies in `L` all lie in `L`. -/
theorem string_mem (h : IsCrystalBasis F E P L B) {v : ℕ → V} {N : ℕ}
    (hv : IsOperatorString (F k) (E k) v N) (hv₀ : v 0 ∈ L) (n : ℕ) : v n ∈ L := by
  induction n with
  | zero => exact hv₀
  | succ n ih => exact hv.left_apply_eq n ▸ h.F_mem k _ ih

/-- **Members of `B` lie on strings.** If every `b ∈ B` is a sum of members of strings in the class
`C`, then every `b ∈ B` is, modulo `𝔪 L`, equal to `v n` for a string `v` in `C` of a length
`N ≥ n`, with `v 0 ∈ L` not in `𝔪 L`. -/
theorem exists_string (h : IsCrystalBasis F E P L B)
    (hC : ∀ v N, C v N → IsOperatorString (F k) (E k) v N) (hB : ∀ b ∈ B, IsStringSum C b)
    {b : V} (hb : b ∈ B) : ∃ (v : ℕ → V) (N n : ℕ), C v N ∧ n ≤ N ∧ v 0 ∈ L ∧
      v 0 ∉ maximalIdeal O • L ∧ b - v n ∈ maximalIdeal O • L := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (E k ^ j) b ∈ maximalIdeal O • L := by
    obtain ⟨j, hj⟩ := (hB b hb).exists_pow_right_apply_eq_zero hC
    exact ⟨j, hj ▸ zero_mem _⟩
  induction j generalizing b with
  | zero => exact absurd (by simpa using hj) (h.notMem_smul hb)
  | succ j ih =>
    rcases h.E_mem_or_exists k b hb with hE | ⟨b', hb', hc⟩
    · -- `Eₖ b ≡ 0`, so `b` is congruent to its component killed by `Eₖ`.
      have hFE := h.F_mem_smul k hE
      have hu₀ : b - F k (E k b) ∉ maximalIdeal O • L := fun hmem =>
        h.notMem_smul hb (by simpa using add_mem hmem hFE)
      have huL : b - F k (E k b) ∈ L :=
        sub_mem (h.subset hb) (h.F_mem k _ (h.E_mem k _ (h.subset hb)))
      rcases (hB b hb).sub_left_right_eq_zero_or hC with h0 | ⟨v, N, hv, hw⟩
      · exact absurd (h0 ▸ zero_mem _) hu₀
      · exact ⟨v, N, 0, hv, N.zero_le, hw ▸ huL, hw ▸ hu₀, by rwa [← hw, sub_sub_cancel]⟩
    · rw [pow_succ, mul_apply_eq_comp, h.pow_E_mem_iff_of_sub_mem k hc] at hj
      obtain ⟨v, N, n, hv, -, hvL, hv₀, hbv⟩ := ih hb' hj
      have hF := (h.F_sub_mem_iff k b' hb' b hb).mpr hc
      have hFv := h.F_mem_smul k hbv
      rw [map_sub, (hC v N hv).left_apply_eq] at hFv
      have hbs : b - v (n + 1) ∈ maximalIdeal O • L := by simpa using sub_mem hFv hF
      refine ⟨v, N, n + 1, hv, ?_, hvL, hv₀, hbs⟩
      by_contra hlt
      rw [(hC v N hv).eq_zero _ (by omega), sub_zero] at hbs
      exact h.notMem_smul hb hbs

variable {b : V} {v : ℕ → V} {N n : ℕ}

/-- If `b ≡ v n` modulo `𝔪 L` for a string `v` of length `N ≥ n` with `v 0 ∉ 𝔪 L`, then
`Eₖʲ b ∈ 𝔪 L` exactly for `j > n`. -/
theorem pow_E_mem_iff_of_string (h : IsCrystalBasis F E P L B)
    (hv : IsOperatorString (F k) (E k) v N) (hv₀ : v 0 ∉ maximalIdeal O • L) (hn : n ≤ N)
    (hbv : b - v n ∈ maximalIdeal O • L) (j : ℕ) :
    (E k ^ j) b ∈ maximalIdeal O • L ↔ n < j :=
  (h.pow_E_mem_iff_of_sub_mem k hbv j).trans <|
    hv.pow_right_apply_mem_iff (S := (maximalIdeal O • L : Submodule O V)) (zero_mem _)
      (fun _ => h.E_mem_smul k) hv₀ hn

/-- If `b ≡ v n` modulo `𝔪 L` for a string `v` of length `N` with `v 0 ∉ 𝔪 L`, then `Fₖʲ b ∈ 𝔪 L`
exactly for `n + j > N`. Here `n ≤ N` is not assumed. -/
theorem pow_F_mem_iff_of_string (h : IsCrystalBasis F E P L B)
    (hv : IsOperatorString (F k) (E k) v N) (hv₀ : v 0 ∉ maximalIdeal O • L)
    (hbv : b - v n ∈ maximalIdeal O • L) (j : ℕ) :
    (F k ^ j) b ∈ maximalIdeal O • L ↔ N < n + j :=
  (h.pow_F_mem_iff_of_sub_mem k hbv j).trans <|
    hv.pow_left_apply_mem_iff (S := (maximalIdeal O • L : Submodule O V)) (zero_mem _)
      (fun _ => h.E_mem_smul k) hv₀

omit [Algebra O K] [IsScalarTower O K V] in
/-- For every member `b` of a string of `Fₖ` and `Eₖ`, some power of `Eₖ` maps `b` into `𝔪 L`. Here
`L` is any submodule. -/
theorem exists_pow_E_mem_of_isOperatorString (hv : IsOperatorString (F k) (E k) v N)
    (hb : b ∈ Set.range v) : ∃ j : ℕ, (E k ^ j) b ∈ maximalIdeal O • L := by
  obtain ⟨n, rfl⟩ := hb
  exact ⟨n + 1, hv.pow_right_apply_eq_zero n.lt_succ_self ▸ zero_mem _⟩

end IsCrystalBasis

/-! ### The crystal basis of a string -/

/-- **The crystal basis of a string.** Let `K` be the fraction field of `O`, and let `b` be a
`K`-basis of `V` with members in the `P_μ` that is a string of length `l` for every pair
`(Fₖ, Eₖ)`. Then `b` and its `O`-span form a crystal basis. -/
theorem _root_.Module.Basis.isCrystalBasis_of_isOperatorString [IsFractionRing O K] {l : ℕ}
    {v : ℕ → V} (hv : ∀ k, IsOperatorString (F k) (E k) v l) (b : Basis (Fin (l + 1)) K V)
    (hb : ∀ n, b n = v n) (hP : ∀ n, ∃ μ, b n ∈ P μ) :
    IsCrystalBasis F E P (Submodule.span O (Set.range b)) (Set.range b) := by
  have hE0 (k : κ) : E k (b 0) = 0 := by
    rw [hb]
    exact (hv k).right_apply_zero
  have hE (k : κ) (n : Fin l) : E k (b n.succ) = b n.castSucc := by
    rw [hb, hb]
    exact (hv k).right_apply_succ n n.isLt
  have hF (k : κ) (n : Fin l) : F k (b n.castSucc) = b n.succ := by
    rw [hb, hb]
    exact (hv k).left_apply n n.isLt.le
  have hF0 (k : κ) : F k (b (Fin.last l)) = 0 := by
    rw [hb]
    exact ((hv k).left_apply l le_rfl).trans ((hv k).eq_zero _ l.lt_succ_self)
  -- The facts on classes modulo `𝔪 L` are those of the crystal basis for the empty family.
  have h₀ : IsCrystalBasis (κ := Empty) nofun nofun P (Submodule.span O (Set.range b))
      (Set.range b) := b.isCrystalBasis hP nofun nofun nofun
  have hne (n : Fin (l + 1)) : b n ∉ maximalIdeal O • Submodule.span O (Set.range b) :=
    h₀.notMem_smul (Set.mem_range_self n)
  have hinj {m n : Fin (l + 1)}
      (hmn : b m - b n ∈ maximalIdeal O • Submodule.span O (Set.range b)) : m = n :=
    b.injective (h₀.eq_of_sub_mem_smul (Set.mem_range_self m) (Set.mem_range_self n) hmn)
  refine b.isCrystalBasis hP (fun k n => ?_) (fun k n => ?_) fun k m n => ⟨fun h => ?_, fun h => ?_⟩
  · induction n using Fin.lastCases with
    | last => exact .inl (hF0 k ▸ zero_mem _)
    | cast n => exact .inr ⟨n.succ, by simp [hF k n]⟩
  · induction n using Fin.cases with
    | zero => exact .inl (hE0 k ▸ zero_mem _)
    | succ n => exact .inr ⟨n.castSucc, by simp [hE k n]⟩
  · induction m using Fin.lastCases with
    | last => exact absurd (by simpa [hF0] using h) (hne n)
    | cast m =>
      obtain rfl := hinj (hF k m ▸ h)
      simp [hE k m]
  · induction n using Fin.cases with
    | zero => exact absurd (by simpa [hE0] using h) (hne m)
    | succ n =>
      obtain rfl := hinj (hE k n ▸ h)
      simp [hF k n]

end Field

section CommRing

variable {κ X K O V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] {F E : κ → End K V}

/-- **A string is a raising basis.** Let `b` be a `K`-basis of `V` that is a string of length `l`
for every pair `(Fₖ, Eₖ)`, where there is at least one `k`. Let its members have weights such that
`Eₖ` changes the weights by `shift k` along the string, and such that `b 0` is the only member of
its weight. Then `b` is a raising basis with distinguished member `b 0`. -/
theorem _root_.Module.Basis.isRaisingBasis_of_isOperatorString [Nonempty κ] {l : ℕ}
    {v : ℕ → V} (hv : ∀ k, IsOperatorString (F k) (E k) v l) (b : Basis (Fin (l + 1)) K V)
    (hb : ∀ n, b n = v n) {shift : κ → X → X} {wt : Fin (l + 1) → X}
    (hwt : ∀ k (n : Fin l), wt n.castSucc = shift k (wt n.succ)) (h0 : ∀ n, wt n = wt 0 → n = 0) :
    IsRaisingBasis O F E shift b wt 0 := by
  have hE0 (k : κ) : E k (b 0) = 0 := by
    rw [hb]
    exact (hv k).right_apply_zero
  have hE (k : κ) (n : Fin l) : E k (b n.succ) = b n.castSucc := by
    rw [hb, hb]
    exact (hv k).right_apply_succ n n.isLt
  have hker (n : Fin (l + 1)) : b n ∈ End.wordKer E (n + 1) := by
    induction n using Fin.induction with
    | zero => exact (End.mem_wordKer_succ _).mpr fun k => hE0 k ▸ zero_mem _
    | succ n ih => exact (End.mem_wordKer_succ _).mpr fun k => hE k n ▸ ih
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  refine ⟨h0, fun k j m hm => ?_, eq_top_iff.mpr ?_, fun j => Submodule.subset_span
    ⟨List.replicate j k₀, ?_⟩, fun j hj => ?_⟩
  · induction j using Fin.cases with
    | zero => simp [hE0] at hm
    | succ j =>
      rw [hE, Basis.repr_self, Finsupp.single_apply_ne_zero] at hm
      rw [hm.left, hwt k]
  · rw [← b.span_eq, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_iSup_of_mem _ (hker n)
  · simp only [List.map_replicate, List.prod_replicate, hb]
    exact (hv k₀).pow_left_apply_zero j
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
    refine ⟨k₀, j.castSucc, fun m _ => ⟨0, zero_mem _, ?_⟩⟩
    induction m using Fin.cases with
    | zero => simp [hE0]
    | succ m => simp [hE, Finsupp.single_apply, eq_comm]

end CommRing

end TauCeti
