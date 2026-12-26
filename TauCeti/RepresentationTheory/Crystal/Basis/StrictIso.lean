/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Crystal.Basis.Crystal
public import TauCeti.RepresentationTheory.Crystal.Kashiwara.String.Basic

/-!
# Strict isomorphisms between the crystals of crystal bases

A crystal basis gives a crystal (`TauCeti.IsCrystalBasis.crystal`). This file constructs strict
isomorphisms between such crystals. The two crystal bases may belong to different vector spaces,
operators and local rings. For a Cartan datum with one simple root, it also identifies the crystal
of a crystal basis that is a single string `v 0, …, v n` with the crystal `B(n)`.

## Main definitions

* `TauCeti.IsCrystalBasis.strictIso`: a bijection between two crystal bases that preserves weights
  and the relation `Fᵢ b ≡ b'` is a strict isomorphism of the crystals.
* `TauCeti.IsCrystalBasis.strictIsoOfCongr`: two crystal bases of the same lattice with the same
  classes have strictly isomorphic crystals.
* `TauCeti.IsCrystalBasis.strictIsoOfString`: the crystal of a crystal basis `{v 0, …, v n}` that is
  a string is `TauCeti.KashiwaraCrystal.string`.

## Main results

* `TauCeti.IsCrystalBasis.exists_pow_E_mem_of_equiv`,
  `TauCeti.IsCrystalBasis.exists_pow_E_mem_of_congr`: nilpotency of the operators `Eᵢ` modulo `𝔪 L`,
  which the crystal of the second basis needs, follows from the one for the first basis.
* `TauCeti.IsCrystalBasis.sub_strictIsoOfCongr_mem`: `b` and its image under `strictIsoOfCongr` have
  the same class.
* `TauCeti.IsCrystalBasis.mem_of_isOperatorString`: the weight of `v k` is `μ - k αᵢ` if `v 0`
  has weight `μ`.

## References

* M. Kashiwara, *On crystal bases*, in: Representations of groups (Banff, 1994), CMS Conf. Proc. 16,
  1995, §4.2.
-/

public section

noncomputable section

open Module IsLocalRing

namespace TauCeti.IsCrystalBasis

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {D : CartanDatum ι X Y}
  {K O V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [CommRing O] [IsLocalRing O] [Algebra O K] [Module O V] [IsScalarTower O K V]
  {F E : ι → End K V} {P : X → Submodule K V} {L : Submodule O V} {B : Set V}
  (h : IsCrystalBasis F E P L B) (hP : iSupIndep P)
  (hE : ∀ i μ, ∀ x ∈ P μ, E i x ∈ P (μ + D.root i))
  (hnil : ∀ i, ∀ b ∈ B, ∃ n : ℕ, (E i ^ n) b ∈ maximalIdeal O • L)

section Different

variable {K' O' V' : Type*} [Field K'] [AddCommGroup V'] [Module K' V']
  [CommRing O'] [IsLocalRing O'] [Algebra O' K'] [Module O' V'] [IsScalarTower O' K' V']
  {F' E' : ι → End K' V'} {P' : X → Submodule K' V'} {L' : Submodule O' V'} {B' : Set V'}
  (h' : IsCrystalBasis F' E' P' L' B') (hP' : iSupIndep P')
  (hE' : ∀ i μ, ∀ x ∈ P' μ, E' i x ∈ P' (μ + D.root i)) (σ : B ≃ B')
  (hσ : ∀ (b : B) μ, (b : V) ∈ P μ → (σ b : V') ∈ P' μ)
  (hF : ∀ i (b b' : B), F i b - b' ∈ maximalIdeal O • L ↔
    F' i (σ b) - σ b' ∈ maximalIdeal O' • L')

omit [AddCommGroup X] in
include h h' hF in
private theorem pow_E_mem_of_equiv {i : ι} (n : ℕ) (b : B)
    (hb : (E i ^ n) (b : V) ∈ maximalIdeal O • L) :
    (E' i ^ n) (σ b : V') ∈ maximalIdeal O' • L' := by
  have hE (b c : B) : E i b - c ∈ maximalIdeal O • L ↔ E' i (σ b) - σ c ∈ maximalIdeal O' • L' := by
    rw [← h.F_sub_mem_iff i c c.property b b.property, hF,
      h'.F_sub_mem_iff i _ (σ c).property _ (σ b).property]
  induction n generalizing b with
  | zero => exact absurd (by simpa using hb) (h.notMem_smul b.property)
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp] at hb ⊢
    rcases h'.E_mem_or_exists i _ (σ b).property with h0 | ⟨c', hc', hbc⟩
    · exact (h'.pow_E_mem_iff_of_sub_mem i (y := 0) (by simpa using h0) n).2 (by simp)
    · obtain ⟨c, hc⟩ := σ.surjective ⟨c', hc'⟩
      obtain rfl : (σ c : V') = c' := congrArg Subtype.val hc
      exact (h'.pow_E_mem_iff_of_sub_mem i hbc n).2 <|
        ih c ((h.pow_E_mem_iff_of_sub_mem i ((hE b c).2 hbc) n).1 hb)

omit [AddCommGroup X] in
include h h' hnil hF in
/-- Let `σ` be a bijection between two crystal bases such that `Fᵢ b ≡ b'` if and only if
`Fᵢ (σ b) ≡ σ b'`. If the operators `Eᵢ` are nilpotent on the first basis modulo `𝔪 L`, then they
are so on the second one. -/
theorem exists_pow_E_mem_of_equiv (i : ι) (b' : V') (hb' : b' ∈ B') :
    ∃ n : ℕ, (E' i ^ n) b' ∈ maximalIdeal O' • L' := by
  obtain ⟨b, hb⟩ := σ.surjective ⟨b', hb'⟩
  obtain rfl : (σ b : V') = b' := congrArg Subtype.val hb
  exact (hnil i b b.property).imp fun n => h.pow_E_mem_of_equiv h' σ hF n b

/-- **A strict isomorphism of the crystals of two crystal bases** from a bijection `σ` that
preserves the weights and satisfies `Fᵢ b ≡ b'` if and only if `Fᵢ (σ b) ≡ σ b'`. -/
def strictIso :
    KashiwaraCrystal.StrictIso (h.crystal hP hE hnil)
      (h'.crystal hP' hE' (h.exists_pow_E_mem_of_equiv hnil h' σ hF)) :=
  (h.isUpperSeminormal_crystal hP hE hnil).strictIso (h'.isUpperSeminormal_crystal hP' hE' _) σ
    (fun b => h'.crystal_wt_eq hP' hE' _ (hσ b _ (h.mem_crystal_wt hP hE hnil b)))
    fun i b => by
      refine Option.ext fun c => ?_
      obtain ⟨c, rfl⟩ := σ.surjective c
      rw [KashiwaraCrystal.e_eq_some_iff, h'.crystal_f_eq_some_iff, ← hF,
        ← h.crystal_f_eq_some_iff hP hE hnil, ← KashiwaraCrystal.e_eq_some_iff]
      simp

@[simp]
theorem strictIso_apply (b : B) : h.strictIso hP hE hnil h' hP' hE' σ hσ hF b = σ b :=
  KashiwaraCrystal.IsUpperSeminormal.strictIso_apply ..

end Different

/-! ### Two crystal bases with the same classes -/

variable {B₁ : Set V} (h₁ : IsCrystalBasis F E P L B₁)
  (hB : (maximalIdeal O • L).mkQ '' B = (maximalIdeal O • L).mkQ '' B₁)

omit [AddCommGroup X] in
private theorem injOn_mkQ (h : IsCrystalBasis F E P L B) :
    Set.InjOn (maximalIdeal O • L).mkQ B :=
  fun _ hb _ hc hbc => h.eq_of_sub_mem_smul hb hc ((Submodule.Quotient.eq _).1 hbc)

/-- The bijection between two crystal bases of the same lattice with the same classes. -/
private def equivOfCongr : B ≃ B₁ :=
  (Equiv.Set.imageOfInjOn _ B h.injOn_mkQ).trans <|
    (Set.equivOfEq hB).trans (Equiv.Set.imageOfInjOn _ B₁ h₁.injOn_mkQ).symm

omit [AddCommGroup X] in
private theorem sub_equivOfCongr_mem (b : B) :
    (b : V) - h.equivOfCongr h₁ hB b ∈ maximalIdeal O • L := by
  -- Both sides are the class of the image: the two equivalences keep the underlying class.
  have hb : Equiv.Set.imageOfInjOn _ B₁ h₁.injOn_mkQ (h.equivOfCongr h₁ hB b) =
      Set.equivOfEq hB (Equiv.Set.imageOfInjOn _ B h.injOn_mkQ b) :=
    Equiv.apply_symm_apply _ _
  exact (Submodule.Quotient.eq _).1 (congrArg Subtype.val hb).symm

omit [AddCommGroup X] in
include h hnil hB in
/-- If the operators `Eᵢ` are nilpotent on a crystal basis modulo `𝔪 L`, then they are so on every
set with the same classes modulo `𝔪 L`. -/
theorem exists_pow_E_mem_of_congr (i : ι) (b : V) (hb : b ∈ B₁) :
    ∃ n : ℕ, (E i ^ n) b ∈ maximalIdeal O • L := by
  obtain ⟨c, hc, hcb⟩ := hB.symm ▸ Set.mem_image_of_mem (maximalIdeal O • L).mkQ hb
  exact (hnil i c hc).imp fun n =>
    (h.pow_E_mem_iff_of_sub_mem i ((Submodule.Quotient.eq _).1 hcb) n).1

/-- **Two crystal bases of the same lattice with the same classes have strictly isomorphic
crystals.** The isomorphism maps `b` to the member of the second basis in the class of `b`. -/
def strictIsoOfCongr :
    KashiwaraCrystal.StrictIso (h.crystal hP hE hnil)
      (h₁.crystal hP hE (h.exists_pow_E_mem_of_congr hnil hB)) :=
  h.strictIso hP hE hnil h₁ hP hE (h.equivOfCongr h₁ hB)
    (fun b μ hμ => by
      obtain ⟨ν, hν⟩ := h₁.exists_mem _ (h.equivOfCongr h₁ hB b).property
      rwa [h.index_eq_of_sub_mem hP hμ hν (h.sub_equivOfCongr_mem h₁ hB b)
        (h.notMem_smul b.property)])
    fun i b b' => h.F_sub_mem_iff_of_sub_mem i (h.sub_equivOfCongr_mem h₁ hB b)
      (h.sub_equivOfCongr_mem h₁ hB b')

/-- `b` and its image under `strictIsoOfCongr` have the same class modulo `𝔪 L`. -/
theorem sub_strictIsoOfCongr_mem (b : B) :
    (b : V) - h.strictIsoOfCongr hP hE hnil h₁ hB b ∈ maximalIdeal O • L := by
  rw [strictIsoOfCongr, strictIso_apply]
  exact h.sub_equivOfCongr_mem h₁ hB b

/-! ### A crystal basis that is a string -/

section String

variable {μ : X} {n : ℕ} {v : ℕ → V}
  (hs : IsCrystalBasis F E P L (Set.range fun k : Fin (n + 1) => v k))

section Index

variable {i : ι} (hv : IsOperatorString (F i) (E i) v n)

include hs hP hv in
/-- Let `{v 0, …, v n}` be a crystal basis that is a string for `Fᵢ` and `Eᵢ`, let the subspaces
`P_ν` be independent and let `Eᵢ` map each `P_ν` to `P_(ν + αᵢ)`. If `v 0` has weight `μ`, then
`v k` has weight `μ - k αᵢ`. -/
theorem mem_of_isOperatorString (hEi : ∀ ν, ∀ x ∈ P ν, E i x ∈ P (ν + D.root i))
    (h₀ : v 0 ∈ P μ) (k : ℕ) : v k ∈ P (μ - k • D.root i) := by
  have hB {k : ℕ} (hk : k ≤ n) : v k ∈ Set.range fun k : Fin (n + 1) => v k :=
    ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩
  rcases le_or_gt k n with hk | hk
  · induction k with
    | zero => simpa using h₀
    | succ k ih =>
      obtain ⟨ν, hν⟩ := hs.exists_mem _ (hB hk)
      have hEk := hEi ν _ hν
      rw [hv.right_apply_succ k hk] at hEk
      have hνk : ν + D.root i = μ - k • D.root i :=
        hs.index_eq_of_sub_mem hP hEk (ih (Nat.le_of_succ_le hk)) (by simp)
          (hs.notMem_smul (hB (Nat.le_of_succ_le hk)))
      rwa [succ_nsmul, ← sub_sub, ← hνk, add_sub_cancel_right]
  · rw [hv.eq_zero k hk]
    exact zero_mem _

omit [AddCommGroup X] in
include hs hv in
private theorem injective_of_isOperatorString :
    Function.Injective fun k : Fin (n + 1) => v k := fun k l (hkl : v k = v l) => by
  have h₀ : v 0 ∉ maximalIdeal O • L := hs.notMem_smul ⟨0, rfl⟩
  have key (j : ℕ) : (k : ℕ) < j ↔ (l : ℕ) < j := by
    rw [← hs.pow_E_mem_iff_of_string (b := v k) hv h₀ (Nat.le_of_lt_succ k.isLt) (by simp),
      ← hs.pow_E_mem_iff_of_string (b := v l) hv h₀ (Nat.le_of_lt_succ l.isLt) (by simp), hkl]
  have h1 := key l
  have h2 := key k
  exact Fin.ext (by omega)

end Index

variable [Unique ι] (hv : IsOperatorString (F default) (E default) v n) (h₀ : v 0 ∈ P μ)

omit [AddCommGroup X] [Algebra O K] [IsScalarTower O K V] in
include hv in
/-- For one index, `E` is nilpotent on the members of a string. -/
theorem exists_pow_E_mem_of_isOperatorString (i : ι) (b : V)
    (hb : b ∈ Set.range fun k : Fin (n + 1) => v k) :
    ∃ m : ℕ, (E i ^ m) b ∈ maximalIdeal O • L := by
  obtain ⟨k, rfl⟩ := hb
  refine ⟨k + 1, ?_⟩
  rw [Subsingleton.elim i default, hv.pow_right_apply_eq_zero (k : ℕ).lt_succ_self]
  exact zero_mem _

/-- **The crystal of a string.** Let `{v 0, …, v n}` be a crystal basis that is a string, for a
Cartan datum with one simple root, and let `v 0` have weight `μ` with `⟨μ, h⟩ = n`. Then `k ↦ v k`
is a strict isomorphism from the crystal `B(n)`, with highest weight `μ`, to the crystal of the
basis. -/
def strictIsoOfString (hμ : D.pairing μ (D.coroot default) = n) :
    KashiwaraCrystal.StrictIso (KashiwaraCrystal.string D μ hμ)
      (hs.crystal hP hE (exists_pow_E_mem_of_isOperatorString hv)) :=
  (KashiwaraCrystal.isSeminormal_string D μ hμ).isUpperSeminormal.strictIso
    (hs.isUpperSeminormal_crystal hP hE _) (.ofInjective _ (hs.injective_of_isOperatorString hv))
    (fun k => by
      rw [KashiwaraCrystal.string_wt]
      exact hs.crystal_wt_eq hP hE _ (hs.mem_of_isOperatorString hP hv (hE default) h₀ k))
    fun i k => by
      obtain rfl := Subsingleton.elim i default
      induction k using Fin.cases with
      | zero => simp [hv.right_apply_zero]
      | succ k => simp [hv.right_apply_succ k k.isLt]

@[simp]
theorem coe_strictIsoOfString_apply (hμ : D.pairing μ (D.coroot default) = n) (k : Fin (n + 1)) :
    (hs.strictIsoOfString hP hE hv h₀ hμ k : V) = v k := by
  simp [strictIsoOfString]

end String

end TauCeti.IsCrystalBasis
