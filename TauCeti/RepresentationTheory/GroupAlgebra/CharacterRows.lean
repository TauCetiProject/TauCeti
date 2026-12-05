/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.TieIdeal
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Character
public import TauCeti.RingTheory.FittingIdeal.TriangleCost
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.Module.FunctionModule
import TauCeti.RingTheory.FittingIdeal.Determinant
import TauCeti.RingTheory.FittingIdeal.Span

/-!
# Tied rows for the characters

This file proves the character step of Ribet's method to first order. Let `O` be a discrete
valuation ring with valuation `v`, `J` a finite linear order, `R_J = O[X_j : j ∈ J]`, `G` a monoid
and `u x : R_J[G] → A` (`x ∈ Y`) a family of representations. The generators are elements `δ v`
(`v ∈ W`) and two finite families `g₀ i` (`i ∈ ι₀`) and `g k` (`k ∈ ι`) of `G`; the rows `z h` give
coordinates of every `h - 1` in the `gen - 1` modulo the tie ideal
`𝔞 = TauCeti.tieIdeal u p Prod.fst τ φ ε ρ₀` of the tied normalizer `ρ₀` of `(γ, a, c₁)`
(`TauCeti.tiedNormalizer`); the *tied rows* are the rows tied modulo `𝔞`
(`TauCeti.MonoidAlgebra.tiedRows`).

Let `η e : R_J[G] → R_J` (`e ∈ E`, a finite linear order) be the characters that send `h` to the
constant `χ e h`, trivial at `γ` and at the `δ v`. Let `o v(X) (X - 1)` kill every `u x (δ v)`, let
`p ≠ 0` with `ε j(χ e (φ k)) ≡ 1 mod p`, let `q e ∈ R_J[G]` act as `C` on `η e` and as `0` on the
other characters, and let `ty : J → E` be monotone. Suppose that, for every `e`, every module of
character cocycles for `χ e` (relative to the `u x`, vanishing at the `δ v`, at `γ` and `a`) has
triangle cost `({j | ty j = e}, C, b e)` for `τ (j, true)`, `τ (j, false)`, `φ (j, true)`,
`φ (j, false)` (`Submodule.HasTriangleCost`), and is detected by the `g k`
(`Submodule.IsDetectedBy`). The main theorem `TauCeti.exists_tiedRows_det_map_eq` gives matrices
`B e i` and weights `w e i` over `R_J` and, for each choice `i = (i e)_e`, a square matrix of tied
rows whose determinant on `η e` is `c₀ det (B e (i e))`, `c₀ = (∏_v o v(1)) C^#ι`, such that

`∑_i w e i det (B e i) = Γ e ∏_{ty j = e} X_j + ζ e`,

with `v(Γ e (0)) ≤ b e + (#{j | ty j = e} + #ι) v(C)` and `ζ e` in the colon ideal
`(𝔫 : ∏_{ty j < e} X_j)` of the ideal `𝔫` spanned by the monomials that do not divide
`∏_j X_j`; that is, no monomial of `ζ e ∏_{ty j < e} X_j` divides `∏_j X_j`.

For each character, the rows tied modulo `𝔞`, read on `η e` and with the coordinates of the `g₀ i`
eliminated, form a module of relations whose module of functions consists of character cocycles
(`TauCeti.isCharacterCocycle_of_mem_functionModule_tiedRows`); enlarged by the colon ideal, it has
a triangle cost, and `Submodule.exists_mul_prod_X_mem_minorsIdeal_of_hasTriangleCost` puts a
multiple of `∏_{ty j = e} X_j` in its Fitting ideal. Detection by the `g k` and duality with
values in `O ⧸ (p)` give tied rows that are, on every character, the unit vectors on the
coordinates of the `g₀ i`; they eliminate those coordinates, the elements `q e` glue the
characters into one matrix, and the rows `o v(δ v) e_v` complete it to a square matrix of tied
rows.

## Main results

* `TauCeti.exists_tiedRows_det_map_eq`: the tied rows for the characters.

## Provenance

The statement and the structure of the proof follow grh-lean
(https://github.com/lsernau/grh-lean, at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC): `New.Selmer.nonempty_characterRows`,
`New.Selmer.exists_mem_fittingIdeal_character`, `New.Selmer.exists_unit_rows_mem_tiedRows`,
`New.Selmer.det_map_polyChar_tame_rows` and
`New.Selmer.exists_sum_mul_det_of_mem_fittingIdeal_evalRowAtChar` in
`src/New/Congruences/FirstOrder/RibetMatrices.lean`, and `New.Selmer.exists_common_unit_row`,
`New.Selmer.exists_rows_det_eq_pow_mul_det`, `New.Selmer.exists_unit_row`,
`New.Selmer.exists_row_apply_eq_zero` and `New.Selmer.X_mem_colon_nonDivisorIdeal` in
`src/New/Congruences/FirstOrder/FittingBlock.lean`. Here the representations enter only through
their extensions to `R_J[G]`, the coordinates are taken modulo the tie ideal, and the characters
are any algebra maps sending each `h` to a constant.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), for Ribet's method.
-/

public section

open MonoidAlgebra Finset

namespace TauCeti

/-! ### Rows and characters -/

section Rows

variable {Λ A E κ ι : Type*} [CommRing Λ] [Ring A] [Algebra Λ A]

/-- If for each of finitely many characters `η e` and each `i` some `w ∈ N` has coordinates
`w (c j)` that `η e` sends to the unit vector `i`, then for each `i` one `w ∈ N` does so for all
`e` at once. -/
private theorem exists_forall_map_eq_ite [Finite E] [Finite κ] [DecidableEq κ]
    (η : E → A →ₐ[Λ] Λ) (N : Submodule A (ι → A)) (c : κ → ι)
    (h : ∀ e i, ∃ w ∈ N, ∀ j, η e (w (c j)) = if j = i then 1 else 0) (i : κ) :
    ∃ w ∈ N, ∀ e j, η e (w (c j)) = if j = i then 1 else 0 := by
  classical
  have := Fintype.ofFinite E
  have := Fintype.ofFinite κ
  choose m hm hm_eq using h
  suffices ∀ s : Finset E, ∃ w ∈ N, ∀ e ∈ s, ∀ j, η e (w (c j)) = if j = i then 1 else 0 by
    simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, N.zero_mem, by simp⟩
  | insert e s _ ih =>
    -- Correct `w` on the character `e` by the `m e j`, which `η e'` reads as `0` for `e' ∈ s`.
    obtain ⟨w, hw, hw_eq⟩ := ih
    refine ⟨w + ∑ j, ((if j = i then 1 else 0) - w (c j)) • m e j,
      add_mem hw (sum_mem fun j _ ↦ N.smul_mem _ (hm e j)), ?_⟩
    rw [forall_mem_insert]
    refine ⟨fun j' ↦ ?_, fun e' he' j' ↦ ?_⟩
    · simp [hm_eq, apply_ite (η e)]
    · simp [hw_eq e' he', apply_ite (η e')]

end Rows

section CharacterRows

variable {O G J W ι₀ ι Y A : Type*} [CommRing O] [Monoid G] [Ring A]
  [Algebra (MvPolynomial J O) A] [Module O A] [IsScalarTower O (MvPolynomial J O) A]
  [Fintype W] [Fintype ι₀] [Fintype ι]
  {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {τ φ : J × Bool → G}
  {ε : J → Polynomial O} {δ : W → G} {g₀ : ι₀ → G} {g : ι → G}
  {z : G → W ⊕ ι₀ ⊕ ι → (MvPolynomial J O)[G]} {γ a : G} {c₁ : O}
  {η : (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O} {χ : G → O}

/-- A character sending each `h` to the constant `χ h` sends a polynomial in `h` to the constant
value of that polynomial at `χ h`. -/
private theorem map_aeval_single (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (h : G)
    (P : Polynomial O) :
    η (Polynomial.aeval (single h (1 : MvPolynomial J O)) P) = MvPolynomial.C (P.eval (χ h)) := by
  have h' := Polynomial.aeval_algHom_apply (η.restrictScalars O) (single h 1) P
  rw [AlgHom.restrictScalars_apply, AlgHom.restrictScalars_apply, hη] at h'
  rw [← h', ← MvPolynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply,
    Polynomial.coe_aeval_eq_eval]

/-- **Functions of tied rows read on a character are character cocycles.** Read the rows tied
modulo the tie ideal on a character `η` sending each `h` to the constant `χ h`, with `χ γ = 1`,
and then through a linear map `L` that kills the coordinates of the `δ v`. If `K` contains these
images, every function of `K` along `z` is a character cocycle for `χ`, relative to the
representations `u x`, vanishing at the `δ v`, at `γ` and `a`. -/
private theorem isCharacterCocycle_of_mem_functionModule_map [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι] {κ : Type*}
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] κ → MvPolynomial J O)
    (hL : ∀ v, L (Pi.single (Sum.inl v) 1) = 0)
    {K : Submodule (MvPolynomial J O) (κ → MvPolynomial J O)}
    (hK : ∀ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
      (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)), L (η ∘ r) ∈ K)
    {c : G → O ⧸ Ideal.span {p}}
    (hc : c ∈ K.functionModule ((L ∘ₗ η.toLinearMap.compLeft _).restrictScalars O) z p) :
    IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 : G → Y → A) χ
      (Set.range δ) γ a c := by
  -- Restricting the scalars of `η`, `L` and `K` to `O` changes neither the maps nor the
  -- members, so `hK` and `hc` apply as they stand.
  refine isCharacterCocycle_of_mem_functionModule_tiedRows hz (fun θ hθ ↦ ?_)
    (fun h ↦ mul_mem_tieIdeal (by simp)) (η.restrictScalars O) hη hγ (L.restrictScalars O)
    (K := K.restrictScalars O) ?_ (fun r hr ↦ hK r hr)
    (Submodule.functionModule_le_functionModule (N := K.restrictScalars O) (N' := K)
      (fun _ hv ↦ hv) hc)
  · refine mem_tieIdeal_of_forall_eq_zero fun x ↦ ?_
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AlgHom.map_smul_of_tower]
      using congrFun hθ x
  · rintro _ ⟨v, rfl⟩
    exact ⟨Sum.inl v, rfl, by simp [hL]⟩

omit [Fintype W] [Fintype ι₀] [Fintype ι] in
/-- Reading a row on `η` and then through `L`. -/
private theorem comp_compLeft_apply {κ : Type*}
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] κ → MvPolynomial J O)
    (r : W ⊕ ι₀ ⊕ ι → (MvPolynomial J O)[G]) :
    (L ∘ₗ η.toLinearMap.compLeft _) r = L (η ∘ r) :=
  -- `LinearMap.compLeft` composes pointwise.
  rfl

omit [Module O A] [IsScalarTower O (MvPolynomial J O) A] in
/-- If `K` contains the tied rows read on `η` and through `L`, it contains the row of `z (gen j)`
minus `L` of the unit row `j`. -/
private theorem sub_single_mem_of_forall_tiedRows [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι] {κ : Type*}
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] κ → MvPolynomial J O)
    {K : Submodule (MvPolynomial J O) (κ → MvPolynomial J O)}
    (hK : ∀ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
      (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)), L (η ∘ r) ∈ K)
    (j : W ⊕ ι₀ ⊕ ι) :
    L (η ∘ z (Sum.elim δ (Sum.elim g₀ g) j)) - L (Pi.single j 1) ∈ K := by
  have h := hK _ (MonoidAlgebra.sub_single_mem_tiedRows_iff.mpr
    (hz (Sum.elim δ (Sum.elim g₀ g) j)))
  have hsingle : η ∘ Pi.single j (1 : (MvPolynomial J O)[G]) = Pi.single j 1 := funext fun k ↦
    (Pi.apply_single (fun _ ↦ η) (fun _ ↦ map_zero η) j 1 k).trans (by rw [map_one])
  rwa [← comp_compLeft_apply, map_sub, comp_compLeft_apply, comp_compLeft_apply, hsingle] at h

/-- **Unit rows on one character.** If every module of character cocycles for `χ` is detected by
the `g k`, then for each `i` some tied row is, on `η`, the unit vector `i` on the coordinates of
the `g₀`: the image of `z (g₀ i)` is forced into the tied rows by duality with values in
`O ⧸ (p)`. -/
private theorem exists_mem_tiedRows_map_eq_ite [IsDomain O] [IsPrincipalIdealRing O]
    [DecidableEq ι₀] (hp : p ≠ 0)
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (h_detect : ∀ Z : Submodule O (G → O ⧸ Ideal.span {p}),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) χ (Set.range δ) γ a c) → Z.IsDetectedBy (Set.range g))
    (i : ι₀) :
    ∃ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
        (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)),
      ∀ j, η (r (Sum.inr (Sum.inl j))) = if j = i then 1 else 0 := by
  classical
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  -- Read the tied rows on `η`, on the coordinates of the `g₀` only.
  let L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] ι₀ → MvPolynomial J O :=
    LinearMap.funLeft _ _ (Sum.inr ∘ Sum.inl)
  let K : Submodule (MvPolynomial J O) (ι₀ → MvPolynomial J O) :=
    (N.restrictScalars (MvPolynomial J O)).map (L ∘ₗ η.toLinearMap.compLeft _)
  set Φ := (L ∘ₗ η.toLinearMap.compLeft (W ⊕ ι₀ ⊕ ι)).restrictScalars O
  -- `restrictScalars` does not change the function.
  have hΦ (r) : Φ r = L (η ∘ r) := comp_compLeft_apply L r
  have hK (r) (hr : r ∈ N) : L (η ∘ r) ∈ K := by
    rw [← comp_compLeft_apply]
    exact Submodule.mem_map_of_mem hr
  have hpN (v) : Φ (p • v) ∈ K := by
    rw [hΦ]
    exact hK _ (smul_mem_tiedRows_tieIdeal v)
  have hg (k : ι) : Φ (z (g k)) ∈ K := by
    have hL : L (Pi.single (Sum.inr (Sum.inr k)) 1) = 0 := by
      ext j
      simp [L]
    rw [hΦ]
    simpa [hL] using sub_single_mem_of_forall_tiedRows hz L hK (Sum.inr (Sum.inr k))
  -- Every function vanishes on the `g k`, so it is zero, and `Φ (z (g₀ i)) ∈ K` by duality.
  have hdet : (K.functionModule Φ z p).IsDetectedBy (Set.range g) :=
    h_detect _ fun c hc ↦ isCharacterCocycle_of_mem_functionModule_map hz hη hγ L
      (fun v ↦ by ext j; simp [L]) hK hc
  have hzero (c) (hc : c ∈ K.functionModule Φ z p) : c = 0 := by
    refine Submodule.isDetectedBy_iff.1 hdet c hc ?_
    rintro _ ⟨k, rfl⟩
    obtain ⟨Ψ, hΨ, hΨc⟩ := Submodule.mem_functionModule.1 hc
    rw [← hΨc]
    exact hΨ _ (hg k)
  have hg₀ : Φ (z (g₀ i)) ∈ K := Submodule.mem_of_forall_mem_functionModule_apply_eq_zero hp hpN
    fun c hc ↦ by rw [hzero c hc, Pi.zero_apply]
  have hunit : Pi.single i 1 ∈ K := by
    have hL : L (Pi.single (Sum.inr (Sum.inl i)) 1) = Pi.single i 1 := by
      ext j
      by_cases hj : j = i <;> simp [L, hj]
    rw [hΦ] at hg₀
    simpa [hL] using K.sub_mem hg₀
      (sub_single_mem_of_forall_tiedRows hz L hK (Sum.inr (Sum.inl i)))
  obtain ⟨r, hr, hrL⟩ := Submodule.mem_map.1 hunit
  refine ⟨r, hr, fun j ↦ ?_⟩
  rw [comp_compLeft_apply] at hrL
  simpa [L, Pi.single_apply] using congrFun hrL j

omit [Fintype W] [Fintype ι₀] [Fintype ι] in
/-- The variable `X i` of a type `ty i < e` multiplies `∏_{ty j < e} X_j` to a monomial in which
`X i` occurs twice, so to an element of the ideal spanned by the monomials that do not divide
`∏_j X_j`. -/
private theorem X_mem_colon_restrictSupportIdeal [Fintype J] {E : Type*} [LinearOrder E]
    {ty : J → E} {e : E} {i : J} (hi : ty i < e) :
    (MvPolynomial.X i : MvPolynomial J O) ∈
      (MvPolynomial.restrictSupportIdeal O (Set.Iic (∑ j, Finsupp.single j 1))ᶜ
        (IsLowerSet.Iic _).compl).colon {∏ j with ty j < e, MvPolynomial.X j} := by
  classical
  set d : J →₀ ℕ := Finsupp.single i 1 + ∑ j with ty j < e, Finsupp.single j 1
  have hmon : MvPolynomial.X i * ∏ j with ty j < e, MvPolynomial.X j =
      MvPolynomial.monomial d (1 : O) := by
    simp only [d, MvPolynomial.X, ← MvPolynomial.monomial_sum_one,
      MvPolynomial.monomial_mul_monomial, one_mul]
  have hd : ¬d ≤ ∑ j, Finsupp.single j 1 := fun h ↦ by
    simpa [d, hi, Finsupp.single_apply] using h i
  rw [Submodule.mem_colon_singleton, smul_eq_mul, hmon]
  intro d' hd'
  rwa [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hd')]

/-- **The triangle step for one character.** Read the tied rows on `η` and through a linear map
`L` that kills the coordinates of the `δ v` and sends the unit row of `g k` to the unit vector
`k`, and let `𝔮` contain the variables `X i` of the types `ty i < e`. If every module of character
cocycles for `χ` has triangle cost `({j | ty j = e}, C, b)`, then some `Γ` with
`v(Γ(0)) ≤ b + (#{j | ty j = e} + #ι) v(C)` has `Γ ∏_{ty j = e} X_j` in the Fitting ideal of
the image enlarged by `𝔮 • ⊤`. -/
private theorem exists_mul_prod_X_mem_minorsIdeal_sup [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype J] [LinearOrder J] {E : Type*} [LinearOrder E] [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι] (hp : p ≠ 0)
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (hε : ∀ k, p ∣ (ε k.1).eval (χ (φ k)) - 1) (ty : J →o E) (e : E) {C : O} {b : ℕ∞}
    (h_cost : ∀ Z : Submodule O (G → O ⧸ Ideal.span {p}),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) χ (Set.range δ) γ a c) →
      Z.HasTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true))
        (fun j ↦ φ (j, false)) {j | ty j = e} C b)
    (L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] ι → MvPolynomial J O)
    (hL : ∀ v, L (Pi.single (Sum.inl v) 1) = 0)
    (hLg : ∀ k, L (Pi.single (Sum.inr (Sum.inr k)) 1) = Pi.single k 1)
    {𝔮 : Ideal (MvPolynomial J O)} (h𝔮 : ∀ i, ty i < e → MvPolynomial.X i ∈ 𝔮) :
    ∃ Γ : MvPolynomial J O,
      IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff Γ) ≤
        b + (#{j | ty j = e} + Fintype.card ι) • IsDiscreteValuationRing.addVal O C ∧
      Γ * ∏ j with ty j = e, MvPolynomial.X j ∈
        (((MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
          (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))).restrictScalars
            (MvPolynomial J O)).map (L ∘ₗ η.toLinearMap.compLeft _) ⊔
          𝔮 • ⊤).minorsIdeal (Fintype.card ι) := by
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  set K := (N.restrictScalars (MvPolynomial J O)).map (L ∘ₗ η.toLinearMap.compLeft _) ⊔
    𝔮 • (⊤ : Submodule (MvPolynomial J O) (ι → MvPolynomial J O))
  set Φ := (L ∘ₗ η.toLinearMap.compLeft (W ⊕ ι₀ ⊕ ι)).restrictScalars O
  -- `restrictScalars` does not change the function.
  have hΦ (r) : Φ r = L (η ∘ r) := comp_compLeft_apply L r
  have hK (r) (hr : r ∈ N) : L (η ∘ r) ∈ K := by
    rw [← comp_compLeft_apply]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hr)
  have hpN (v) : Φ (p • v) ∈ K := by
    rw [hΦ]
    exact hK _ (smul_mem_tiedRows_tieIdeal v)
  have hgen (k : ι) : Φ (z (g k)) - Pi.single k 1 ∈ K := by
    simpa [hΦ, hLg] using sub_single_mem_of_forall_tiedRows hz L hK (Sum.inr (Sum.inr k))
  -- The ties hold on `η` up to `p` times a tied row, as `ε j(χ (φ k)) = 1 + p c'`.
  have htie (k : J × Bool) :
      Φ (z (τ k)) - (MvPolynomial.X k.1 : MvPolynomial J O) • Φ (z (φ k)) ∈ K := by
    obtain ⟨c', hc'⟩ := hε k
    have h := hK _ (add_mem (sub_X_smul_mem_tiedRows_tieIdeal (k := k) (hz (τ k)) (hz (φ k)))
      (smul_mem_tiedRows_tieIdeal (u := u) (κ := Prod.fst) (τ := τ) (φ := φ) (ε := ε)
        (ρ₀ := tiedNormalizer γ a c₁) (gen := Sum.elim δ (Sum.elim g₀ g)) (p := p)
        ((MvPolynomial.X k.1 * MvPolynomial.C c' : MvPolynomial J O) • z (φ k))))
    have hC : MvPolynomial.C ((ε k.1).eval (χ (φ k))) =
        1 + MvPolynomial.C p * (MvPolynomial.C c' : MvPolynomial J O) := by
      rw [← map_mul, ← hc', map_sub, map_one, add_sub_cancel]
    have hrow : η ∘ (z (τ k) - (MvPolynomial.X k.1 : MvPolynomial J O) •
          Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε k.1) • z (φ k) +
        p • ((MvPolynomial.X k.1 * MvPolynomial.C c' : MvPolynomial J O) • z (φ k))) =
        η ∘ z (τ k) - (MvPolynomial.X k.1 : MvPolynomial J O) • (η ∘ z (φ k)) := by
      funext l
      simp [map_aeval_single hη, hC, MvPolynomial.smul_eq_C_mul, AlgHom.map_smul_of_tower]
      ring
    rwa [hrow, map_sub, map_smul, ← hΦ, ← hΦ] at h
  have hI (j : J) (hj : j ∈ ({j | ty j = e} : Finset J)) (i : J) (hij : i < j)
      (hi : i ∉ ({j | ty j = e} : Finset J)) (v : ι → MvPolynomial J O) :
      (MvPolynomial.X i : MvPolynomial J O) • v ∈ K := by
    have hlt : ty i < e := lt_of_le_of_ne ((ty.mono hij.le).trans_eq (by simpa using hj))
      (by simpa using hi)
    exact Submodule.mem_sup_right (Submodule.smul_mem_smul (h𝔮 i hlt) Submodule.mem_top)
  exact Submodule.exists_mul_prod_X_mem_minorsIdeal_of_hasTriangleCost K (gen := g) hp
    (h_cost _ fun c hc ↦ isCharacterCocycle_of_mem_functionModule_map hz hη hγ L hL hK hc) hpN
    hgen (fun j ↦ htie (j, true)) (fun j ↦ htie (j, false)) hI

/-- **The Fitting block of one character.** Read the tied rows on `η`, with the coordinates of the
`g₀` eliminated by rows `ν i` that `η` reads as the unit vectors there. If every module of
character cocycles for `χ` has triangle cost `({j | ty j = e}, C, b)`, then some combination
`∑_m w m det (B m)` of determinants of matrices whose rows lift to tied rows vanishing on the
coordinates of the `g₀` under `η` is `Γ ∏_{ty j = e} X_j + ζ`, with `ζ ∏_{ty j < e} X_j` free of
monomials dividing `∏_j X_j` and `v(Γ(0)) ≤ b + (#{j | ty j = e} + #ι) v(C)`. -/
private theorem exists_sum_mul_det_eq_mul_prod_X_add [IsDomain O] [IsDiscreteValuationRing O]
    [Fintype J] [LinearOrder J] {E : Type*} [LinearOrder E] [DecidableEq ι₀] [DecidableEq ι]
    (hp : p ≠ 0)
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    (hη : ∀ h, η (single h 1) = MvPolynomial.C (χ h)) (hγ : χ γ = 1)
    (hε : ∀ k, p ∣ (ε k.1).eval (χ (φ k)) - 1) (ty : J →o E) (e : E) {C : O} {b : ℕ∞}
    (h_cost : ∀ Z : Submodule O (G → O ⧸ Ideal.span {p}),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) χ (Set.range δ) γ a c) →
      Z.HasTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true))
        (fun j ↦ φ (j, false)) {j | ty j = e} C b)
    {ν : ι₀ → W ⊕ ι₀ ⊕ ι → (MvPolynomial J O)[G]}
    (hν : ∀ i, ν i ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
      (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)))
    (hν_eq : ∀ i j, η (ν i (Sum.inr (Sum.inl j))) = if j = i then 1 else 0) :
    ∃ (n : ℕ) (w : Fin n → MvPolynomial J O) (B : Fin n → Matrix ι ι (MvPolynomial J O))
      (Γ ζ : MvPolynomial J O),
      (∀ m k, ∃ r ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
          (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁)),
        (∀ j, η (r (Sum.inr (Sum.inl j))) = 0) ∧ ∀ l, η (r (Sum.inr (Sum.inr l))) = B m k l) ∧
      ∑ m, w m * (B m).det = Γ * ∏ j with ty j = e, MvPolynomial.X j + ζ ∧
      (∀ d ≤ ∑ j, Finsupp.single j 1,
        (ζ * ∏ j with ty j < e, MvPolynomial.X j).coeff d = 0) ∧
      IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff Γ) ≤
        b + (#{j | ty j = e} + Fintype.card ι) • IsDiscreteValuationRing.addVal O C := by
  classical
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  -- Read the tied rows on `η` and eliminate the coordinates of the `g₀` by the `ν i`.
  let L : (W ⊕ ι₀ ⊕ ι → MvPolynomial J O) →ₗ[MvPolynomial J O] ι → MvPolynomial J O :=
    LinearMap.pi fun l ↦ LinearMap.proj (Sum.inr (Sum.inr l)) -
      ∑ i, η (ν i (Sum.inr (Sum.inr l))) • LinearMap.proj (Sum.inr (Sum.inl i))
  have hL (v : W ⊕ ι₀ ⊕ ι → MvPolynomial J O) (l : ι) :
      L v l = v (Sum.inr (Sum.inr l)) -
        ∑ i, η (ν i (Sum.inr (Sum.inr l))) * v (Sum.inr (Sum.inl i)) := by
    simp [L]
  obtain ⟨Γ, hΓ, hmem⟩ := exists_mul_prod_X_mem_minorsIdeal_sup hp hz hη hγ hε ty e h_cost L
    (fun v ↦ by ext l; simp [hL]) (fun k ↦ by ext l; by_cases hl : l = k <;> simp [hL, hl])
    (fun _ ↦ X_mem_colon_restrictSupportIdeal)
  -- Split off the colon ideal, and expand the rest as a combination of determinants.
  obtain ⟨d, hd, ζ', hζ', hdζ⟩ :=
    Submodule.mem_sup.1 (Submodule.minorsIdeal_sup_smul_top_le _ _ _ hmem)
  rw [Submodule.minorsIdeal_card_eq_span_det] at hd
  obtain ⟨n, w, D, hD⟩ := Submodule.mem_span_set'.1 hd
  choose B hB hBdet using fun m ↦ (D m).prop
  refine ⟨n, w, B, Γ, -ζ', fun m k ↦ ?_, ?_, fun d' hd' ↦ ?_, hΓ⟩
  · -- Clear the coordinates of the `g₀` from a tied row reading as row `k` of `B m`.
    obtain ⟨r, hr, hrB⟩ := Submodule.mem_map.1 (hB m k)
    rw [comp_compLeft_apply] at hrB
    refine ⟨r - ∑ i, r (Sum.inr (Sum.inl i)) • ν i,
      sub_mem hr (sum_mem fun i _ ↦ N.smul_mem _ (hν i)), fun j ↦ ?_, fun l ↦ ?_⟩
    · simp [hν_eq]
    · rw [← hrB]
      simp [hL, mul_comm]
  · rw [eq_add_neg_iff_add_eq, ← hdζ, ← hD]
    simp only [hBdet, smul_eq_mul]
  · have h := Submodule.mem_colon_singleton.1 (neg_mem hζ')
    rw [smul_eq_mul] at h
    exact MvPolynomial.notMem_support_iff.1 fun hs ↦ h hs hd'

/-- A square matrix on `W ⊕ ι₀ ⊕ ι` whose rows on `W` are `d v` times the unit rows, which is the
identity on `ι₀ × ι₀`, zero on `ι × ι₀` and `c • B` on `ι × ι`, has determinant
`(∏_v d v) c^#ι det B`: it is block triangular. -/
private theorem det_eq_prod_mul_pow_mul_det {R : Type*} [CommRing R] [DecidableEq W]
    [DecidableEq ι₀] [DecidableEq ι] (P : Matrix (W ⊕ ι₀ ⊕ ι) (W ⊕ ι₀ ⊕ ι) R) (d : W → R) (c : R)
    (B : Matrix ι ι R) (hW : ∀ v, P (Sum.inl v) = Pi.single (Sum.inl v) (d v))
    (h₀ : ∀ i j, P (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = if j = i then 1 else 0)
    (h₁ : ∀ k j, P (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inl j)) = 0)
    (h₂ : ∀ k l, P (Sum.inr (Sum.inr k)) (Sum.inr (Sum.inr l)) = c * B k l) :
    P.det = (∏ v, d v) * c ^ Fintype.card ι * B.det := by
  have h : P = Matrix.fromBlocks (Matrix.diagonal d) 0 P.toBlocks₂₁
      (Matrix.fromBlocks 1 P.toBlocks₂₂.toBlocks₁₂ 0 (c • B)) := by
    ext (v | i | k) (v' | j | l)
    · simp [hW, Matrix.diagonal_apply, Pi.single_apply, eq_comm]
    · simp [hW]
    · simp [hW]
    · simp [Matrix.toBlocks₂₁]
    · simp [h₀, Matrix.one_apply, eq_comm]
    · simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₂]
    · simp [Matrix.toBlocks₂₁]
    · simp [h₁]
    · simp [h₂]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    Matrix.det_one, Matrix.det_smul, one_mul, mul_assoc]

/-- **Tied rows for the characters** (Ribet's method to first order). Let `O` be a discrete
valuation ring, `R_J = O[X_j : j ∈ J]` for a finite linear order `J`, and `u x : R_J[G] → A`
(`x ∈ Y`) representations of the monoid `G`. Let the rows `z h` give coordinates of the `h - 1` in
the `gen - 1`, for the generators `gen = (δ v, g₀ i, g k)`, modulo the tie ideal of the tied
normalizer of `(γ, a, c₁)`. Let `η e` (`e ∈ E`, a finite linear order) be characters sending each
`h` to the constant `χ e h`, trivial at `γ` and at the `δ v`; let `o v(X) (X - 1)` kill every
`u x (δ v)`; let `p ≠ 0`, with `ε j(χ e (φ k)) ≡ 1 mod p`; let `q e` act as `C` on `η e` and as `0`
on the other characters, and `ty : J → E` be monotone. Suppose that, for every `e`, every module of
character cocycles for `χ e` (relative to the `u x`, vanishing at the `δ v`, at `γ` and `a`) has
triangle cost `({j | ty j = e}, C, b e)` for `τ (j, true)`, `τ (j, false)`, `φ (j, true)`,
`φ (j, false)`, and is detected by the `g k`.

Then there are matrices `B e m` and weights `w e m` over `R_J` and, for each choice
`i = (i e)_e`, a square matrix `M i` of tied rows with
`det (η e (M i)) = (∏_v o v(1)) C^#ι det (B e (i e))` for every `e`, such that
`∑_m w e m det (B e m) = Γ e ∏_{ty j = e} X_j + ζ e`, where no monomial of
`ζ e ∏_{ty j < e} X_j` divides `∏_j X_j` (so `ζ e` lies in the colon ideal `(𝔫 : ∏_{ty j < e} X_j)`
of the ideal `𝔫` spanned by the monomials that do not divide `∏_j X_j`) and
`v(Γ e (0)) ≤ b e + (#{j | ty j = e} + #ι) v(C)`. -/
theorem exists_tiedRows_det_map_eq [IsDomain O] [IsDiscreteValuationRing O] [Fintype J]
    [LinearOrder J] {E : Type*} [Finite E] [LinearOrder E] [DecidableEq W] [DecidableEq ι₀]
    [DecidableEq ι]
    (hz : ∀ h, ∑ i, z h i * (single (Sum.elim δ (Sum.elim g₀ g) i) 1 - 1) - (single h 1 - 1) ∈
      tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
    {η : E → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] MvPolynomial J O} {χ : E → G → O}
    (hη : ∀ e h, η e (single h 1) = MvPolynomial.C (χ e h)) (hγ : ∀ e, χ e γ = 1)
    (hδ : ∀ e v, χ e (δ v) = 1) {o : W → Polynomial O}
    (ho : ∀ v x, u x (Polynomial.aeval (single (δ v) (1 : MvPolynomial J O)) (o v) *
      (single (δ v) 1 - 1)) = 0)
    (hp : p ≠ 0) (hε : ∀ e k, p ∣ (ε k.1).eval (χ e (φ k)) - 1) {C : O}
    {q : E → (MvPolynomial J O)[G]}
    (hq : ∀ e e', η e' (q e) = if e' = e then MvPolynomial.C C else 0) (ty : J →o E)
    {b : E → ℕ∞}
    (h_cost : ∀ e (Z : Submodule O (G → O ⧸ Ideal.span {p})),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) (χ e) (Set.range δ) γ a c) →
      Z.HasTriangleCost (fun j ↦ τ (j, true)) (fun j ↦ τ (j, false)) (fun j ↦ φ (j, true))
        (fun j ↦ φ (j, false)) {j | ty j = e} C (b e))
    (h_detect : ∀ e (Z : Submodule O (G → O ⧸ Ideal.span {p})),
      (∀ c ∈ Z, IsCharacterCocycle (fun h x ↦ u x (single h (1 : MvPolynomial J O)) - 1 :
        G → Y → A) (χ e) (Set.range δ) γ a c) → Z.IsDetectedBy (Set.range g)) :
    ∃ (n : E → ℕ) (w : ∀ e, Fin (n e) → MvPolynomial J O)
      (B : ∀ e, Fin (n e) → Matrix ι ι (MvPolynomial J O))
      (M : (∀ e, Fin (n e)) → Matrix (W ⊕ ι₀ ⊕ ι) (W ⊕ ι₀ ⊕ ι) (MvPolynomial J O)[G])
      (Γ ζ : E → MvPolynomial J O),
      (∀ i k, M i k ∈ MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
        (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))) ∧
      (∀ i e, ((M i).map (η e)).det =
        MvPolynomial.C ((∏ v, (o v).eval 1) * C ^ Fintype.card ι) * (B e (i e)).det) ∧
      (∀ e, ∑ m, w e m * (B e m).det = Γ e * ∏ j with ty j = e, MvPolynomial.X j + ζ e) ∧
      (∀ e, ∀ d ≤ ∑ j, Finsupp.single j 1,
        (ζ e * ∏ j with ty j < e, MvPolynomial.X j).coeff d = 0) ∧
      ∀ e, IsDiscreteValuationRing.addVal O (MvPolynomial.constantCoeff (Γ e)) ≤
        b e + (#{j | ty j = e} + Fintype.card ι) • IsDiscreteValuationRing.addVal O C := by
  have := Fintype.ofFinite E
  set N := MonoidAlgebra.tiedRows (Sum.elim δ (Sum.elim g₀ g))
    (tieIdeal u p Prod.fst τ φ ε (tiedNormalizer γ a c₁))
  -- Rows that are the unit vectors on the coordinates of the `g₀` on every character at once.
  choose ν hν hν_eq using exists_forall_map_eq_ite η N (Sum.inr ∘ Sum.inl) fun e i ↦
    exists_mem_tiedRows_map_eq_ite hp hz (hη e) (hγ e) (h_detect e) i
  choose n w B Γ ζ hrows hsum hζ hΓ using fun e ↦
    exists_sum_mul_det_eq_mul_prod_X_add hp hz (hη e) (hγ e) (hε e) ty e (h_cost e) hν
      fun i j ↦ hν_eq i e j
  choose r hr hr₀ hr₁ using hrows
  -- The rows `o v(δ v) e_v`, the `ν i`, and the rows `∑_e q e r e (i e) k`.
  let M (i : ∀ e, Fin (n e)) : Matrix (W ⊕ ι₀ ⊕ ι) (W ⊕ ι₀ ⊕ ι) (MvPolynomial J O)[G] :=
    Matrix.of (Sum.elim (fun v ↦ Pi.single (Sum.inl v)
      (Polynomial.aeval (single (δ v) (1 : MvPolynomial J O)) (o v)))
      (Sum.elim ν fun k ↦ ∑ e, q e • r e (i e) k))
  refine ⟨n, w, B, M, Γ, ζ, fun i k ↦ ?_, fun i e ↦ ?_, hsum, hζ, hΓ⟩
  · rcases k with v | i₀ | k
    · exact MonoidAlgebra.single_mem_tiedRows_iff.mpr (mem_tieIdeal_of_forall_eq_zero (ho v))
    · exact hν i₀
    · exact sum_mem fun e _ ↦ N.smul_mem _ (hr e (i e) k)
  · have hsum_map (k : ι) (j : W ⊕ ι₀ ⊕ ι) :
        η e (M i (Sum.inr (Sum.inr k)) j) = MvPolynomial.C C * η e (r e (i e) k j) := by
      simp [M, Finset.sum_apply, hq]
    rw [det_eq_prod_mul_pow_mul_det _ (fun v ↦ MvPolynomial.C ((o v).eval 1)) (MvPolynomial.C C)
      (B e (i e)) (fun v ↦ ?_) (fun i₀ j ↦ by simpa [M] using hν_eq i₀ e j)
      (fun k j ↦ by simp [hsum_map, hr₀]) (fun k l ↦ by simp [hsum_map, hr₁]), map_mul, map_pow,
      map_prod]
    ext j
    by_cases hj : j = Sum.inl v
    · subst hj
      simp [M, map_aeval_single (hη e), hδ]
    · simp [M, hj]

end CharacterRows

end TauCeti
