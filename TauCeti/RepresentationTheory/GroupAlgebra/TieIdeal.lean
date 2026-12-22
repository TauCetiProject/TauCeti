/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import TauCeti.Algebra.Algebra.Hom.Sub
public import TauCeti.Algebra.MonoidAlgebra.RelationModule.TiedRows

/-!
# The tie ideal and the tied normalizer

Ribet's method to first order works in the group algebra `R_J[G]` of a monoid `G` over the
polynomial ring `R_J = O[X_j : j ∈ J]`. A family of representations `u_x` of `G`, indexed by any
type, is extended to `R_J`-algebra maps `u_x : R_J[G] → A`, and auxiliary elements
`τ_k, φ_k ∈ G` are *tied* to a variable `X_{κ(k)}`: the relation
`τ_k - 1 = X_{κ(k)} ε_{κ(k)}(φ_k) (φ_k - 1)` is imposed, for a polynomial `ε_j ∈ O[X]`. With
`I` the augmentation ideal of `R_J[G]`, `p ∈ O` and `ρ₀ ∈ R_J[G]`, the **tie ideal**
(`TauCeti.tieIdeal`) is the left ideal of `R_J[G]` spanned by

* the elements killed by every `u_x`,
* `p I`,
* the ties `τ_k - 1 - X_{κ(k)} ε_{κ(k)}(φ_k) (φ_k - 1)`, and
* `I ρ₀`.

The tied rows of Ribet's method are the rows tied modulo the tie ideal
(`TauCeti.MonoidAlgebra.tiedRows`): the rows `r` with `∑_i r_i (gen_i - 1)` in the tie ideal, so
that a square matrix `B` of tied rows has every entry of `B y` in the tie ideal, for `y` the column
of the `gen_i - 1`. The relation rows are tied modulo every left ideal, and the cocycle and
generator rows modulo any left ideal modulo which the `z g` are coordinates of the `g - 1`.
Moreover `p` times any row is tied for the tie ideal, and so are the rows given by the ties when
the `z g` are coordinates modulo the tie ideal (`TauCeti.smul_mem_tiedRows_tieIdeal`,
`TauCeti.sub_X_smul_mem_tiedRows_tieIdeal`).

For `γ, a ∈ G` and `c₁ ∈ O`, the **tied normalizer** is `ρ₀ = n + (1 - n)(a - 1)`,
`n = c₁ (γ - 1)` (`TauCeti.tiedNormalizer`), in `R[G]` for any `O`-algebra `R`. When `z γ` and
`z a` are coordinates of `γ - 1` and `a - 1` modulo a left ideal, its row `c₁ z γ + (1 - n) z a`
(`TauCeti.tiedNormalizerRow`) gives coordinates of `ρ₀` modulo that ideal. When they are
coordinates modulo the tie ideal for this `ρ₀`, every multiple of that row by an element of the
augmentation ideal, such as `g - 1`, is tied for that tie ideal. The tied normalizer acts as `1`
on a representation in which `n` acts as `1`, for instance where `γ` acts by a scalar `y` with
`c₁ (y - 1) = 1`, and as `χ(a) - 1` on a character `χ` trivial on `γ`; in particular it lies in
the augmentation ideal.

## Main definitions

* `TauCeti.tieIdeal u p κ τ φ ε ρ₀`: the tie ideal.
* `TauCeti.tiedNormalizer γ a c₁`: the element `n + (1 - n)(a - 1)`, `n = c₁ (γ - 1)`.
* `TauCeti.tiedNormalizerRow z γ a c₁`: its row `c₁ z γ + (1 - n) z a`.

## Main results

* `TauCeti.tieIdeal_le_iff`: the universal property of the tie ideal, with its four introduction
  rules `TauCeti.iInf_ker_le_tieIdeal`, `TauCeti.smul_mem_tieIdeal`, `TauCeti.tie_mem_tieIdeal`
  and `TauCeti.mul_mem_tieIdeal`, and `TauCeti.mem_tieIdeal_of_forall_eq_zero`.
* `TauCeti.linearCombination_mem_tieIdeal`: the scalar relations among the `u_x(g) - 1` give
  elements of the tie ideal.
* `TauCeti.mem_tieIdeal_iff`: an element lies in the tie ideal for `ρ₀` exactly when it differs
  by some `r ρ₀`, `r ∈ I`, from an element of the tie ideal for `0`.
* `TauCeti.smul_mem_tiedRows_tieIdeal`, `TauCeti.sub_X_smul_mem_tiedRows_tieIdeal`: `p` times any
  row and the tie rows are tied for the tie ideal.
* `TauCeti.sum_tiedNormalizerRow_mul_sub_mem`: the row of the tied normalizer gives coordinates of
  the tied normalizer.
* `TauCeti.smul_tiedNormalizerRow_mem_tiedRows`,
  `TauCeti.smul_tiedNormalizerRow_mem_tiedRows_tieIdeal`: the multiples of the normalizer row by
  the `c` with `c ρ₀` in the ideal, such as the elements of `I` for the tie ideal, are tied.
* `AlgHom.map_tiedNormalizer_of_map_smul_eq_one`, `AlgHom.map_tiedNormalizer_of_eq_algebraMap`,
  `AlgHom.map_tiedNormalizer_of_eq_one`, `TauCeti.augmentation_tiedNormalizer`: the values of the
  tied normalizer.
* `AlgHom.map_sub_one_mul_tiedNormalizerRow`: where `n` acts as `1`, the entries of
  `(γ - 1)` times the normalizer row have the images of the entries of `z γ`. That row is tied by
  `TauCeti.smul_tiedNormalizerRow_mem_tiedRows_tieIdeal`, under its coordinate hypotheses.
* `AlgHom.map_sub_one_mul_tiedNormalizerRow_of_map_single_eq_one`: where `γ` acts trivially, the
  entries of `(g - 1)` times the normalizer row have the images
  `(f g - 1) (c₁ f (z γ i) + f (z a i))`.

## Provenance

The tie ideal, the tied normalizer and its row, and the tied relations, are adapted from
grh-lean (https://github.com/lsernau/grh-lean, file
`src/New/Congruences/FirstOrder/RibetMatrices.lean`, Apache 2.0, Copyright 2026 Anthropic, PBC):
`New.Selmer.tieIdeal`, `New.Selmer.tiedNormaliser`, `New.Selmer.normaliserRow` and the lemmas
`New.Selmer.coordRows_tau_sub_mem_tiedRows`, `New.Selmer.sub_one_smul_normaliserRow_mem_tiedRows`
and `New.Selmer.exists_mem_tiedRows_polyActionAtZero_eq`; the value of `(g - 1)` times the row of
the tied normalizer on a character trivial at `γ` is the computation in the proof of
`New.Selmer.isCharacterCocycle_of_tiedRows`. Here the representations enter only
through their extensions to the group algebra, and coordinates are taken modulo an arbitrary left
ideal.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), for Ribet's method.
-/

public section

open MonoidAlgebra

namespace TauCeti

/-! ### The tie ideal -/

section TieIdeal

variable {O G J K Y A : Type*} [CommRing O] [Monoid G] [Semiring A] [Algebra (MvPolynomial J O) A]

/-- The **tie ideal** of Ribet's method to first order, in the group algebra `R_J[G]` of `G` over
`R_J = O[X_j : j ∈ J]`. For `R_J`-algebra maps `u x : R_J[G] → A` (the representations), `p ∈ O`,
elements `τ k, φ k ∈ G` tied to the variables `X (κ k)`, polynomials `ε j ∈ O[X]` and
`ρ₀ ∈ R_J[G]`, it is the left ideal spanned by the elements that every `u x` kills, by `p I`, by
the ties `τ k - 1 - X (κ k) • (ε (κ k))(φ k) (φ k - 1)` and by `I ρ₀`, where `I` is the
augmentation ideal. -/
noncomputable def tieIdeal (u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A) (p : O)
    (κ : K → J) (τ φ : K → G) (ε : J → Polynomial O) (ρ₀ : (MvPolynomial J O)[G]) :
    Ideal (MvPolynomial J O)[G] :=
  (⨅ x, RingHom.ker (u x : (MvPolynomial J O)[G] →+* A)) ⊔
    Submodule.map (LinearMap.mulRight _ (algebraMap O (MvPolynomial J O)[G] p))
      (RingHom.ker (augmentation (MvPolynomial J O) G)) ⊔
    Submodule.span _ (Set.range fun k ↦ single (τ k) 1 - 1 -
      (MvPolynomial.X (κ k) : MvPolynomial J O) •
        (Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) *
          (single (φ k) 1 - 1))) ⊔
    Submodule.map (LinearMap.mulRight _ ρ₀) (RingHom.ker (augmentation (MvPolynomial J O) G))

variable {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {κ : K → J} {τ φ : K → G}
  {ε : J → Polynomial O} {ρ₀ : (MvPolynomial J O)[G]}

/-- The tie ideal is the smallest left ideal that contains the elements every `u x` kills, the
`p r` and `r ρ₀` for `r` in the augmentation ideal, and the ties. -/
theorem tieIdeal_le_iff {𝔟 : Ideal (MvPolynomial J O)[G]} :
    tieIdeal u p κ τ φ ε ρ₀ ≤ 𝔟 ↔
      (⨅ x, RingHom.ker (u x : (MvPolynomial J O)[G] →+* A)) ≤ 𝔟 ∧
      (∀ r ∈ RingHom.ker (augmentation (MvPolynomial J O) G), p • r ∈ 𝔟) ∧
      (∀ k, single (τ k) 1 - 1 - (MvPolynomial.X (κ k) : MvPolynomial J O) •
        (Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) *
          (single (φ k) 1 - 1)) ∈ 𝔟) ∧
      ∀ r ∈ RingHom.ker (augmentation (MvPolynomial J O) G), r * ρ₀ ∈ 𝔟 := by
  simp only [tieIdeal, sup_le_iff, Submodule.map_le_iff_le_comap, Submodule.span_le,
    Set.range_subset_iff, SetLike.mem_coe, IsMemLE.le_iff_mem_imp_mem (S := RingHom.ker _),
    Submodule.mem_comap, LinearMap.mulRight_apply, ← Algebra.commutes, ← Algebra.smul_def,
    and_assoc]

/-- The elements that every `u x` kills lie in the tie ideal. -/
theorem iInf_ker_le_tieIdeal :
    (⨅ x, RingHom.ker (u x : (MvPolynomial J O)[G] →+* A)) ≤ tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).1

/-- `p` times an element of the augmentation ideal lies in the tie ideal. -/
theorem smul_mem_tieIdeal {r : (MvPolynomial J O)[G]}
    (hr : r ∈ RingHom.ker (augmentation (MvPolynomial J O) G)) :
    p • r ∈ tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).2.1 r hr

/-- The tie `τ k - 1 - X (κ k) • (ε (κ k))(φ k) (φ k - 1)` lies in the tie ideal. -/
theorem tie_mem_tieIdeal (k : K) :
    single (τ k) 1 - 1 - (MvPolynomial.X (κ k) : MvPolynomial J O) •
      (Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) * (single (φ k) 1 - 1)) ∈
      tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).2.2.1 k

/-- An element of the augmentation ideal times `ρ₀` lies in the tie ideal. -/
theorem mul_mem_tieIdeal {r : (MvPolynomial J O)[G]}
    (hr : r ∈ RingHom.ker (augmentation (MvPolynomial J O) G)) :
    r * ρ₀ ∈ tieIdeal u p κ τ φ ε ρ₀ :=
  (tieIdeal_le_iff.mp le_rfl).2.2.2 r hr

/-- An element that every `u x` kills lies in the tie ideal. In particular, if the images
`u x (z g i)` of one fixed row `z g` of `R_J[G]` give, for every `x`, coordinates of `u x g - 1` in
the `u x (gen i) - 1`, then `z g` gives coordinates of `g - 1` modulo the tie ideal; coordinates
chosen separately in each target do not suffice. -/
theorem mem_tieIdeal_of_forall_eq_zero {a : (MvPolynomial J O)[G]} (h : ∀ x, u x a = 0) :
    a ∈ tieIdeal u p κ τ φ ε ρ₀ :=
  iInf_ker_le_tieIdeal (Submodule.mem_iInf _ |>.mpr fun x ↦ RingHom.mem_ker.mpr (h x))

/-- The tie ideal for `ρ₀` is generated by the tie ideal for `0` and the `r ρ₀`, `r ∈ I`. -/
theorem tieIdeal_eq_sup :
    tieIdeal u p κ τ φ ε ρ₀ = tieIdeal u p κ τ φ ε 0 ⊔
      Submodule.map (LinearMap.mulRight _ ρ₀)
        (RingHom.ker (augmentation (MvPolynomial J O) G)) := by
  simp [tieIdeal]

/-- An element lies in the tie ideal for `ρ₀` exactly when it differs from an element of the tie
ideal for `0` by `r ρ₀` for some `r` in the augmentation ideal. -/
theorem mem_tieIdeal_iff {w : (MvPolynomial J O)[G]} :
    w ∈ tieIdeal u p κ τ φ ε ρ₀ ↔ ∃ r ∈ RingHom.ker (augmentation (MvPolynomial J O) G),
      w - r * ρ₀ ∈ tieIdeal u p κ τ φ ε 0 := by
  rw [tieIdeal_eq_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, _, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, by simpa using hy⟩
  · rintro ⟨r, hr, h⟩
    exact ⟨_, h, _, ⟨r, hr, rfl⟩, sub_add_cancel w _⟩

variable {ι : Type*} [Fintype ι] {gen : ι → G}

/-- `p` times any row is tied for the tie ideal. -/
theorem smul_mem_tiedRows_tieIdeal (r : ι → (MvPolynomial J O)[G]) :
    p • r ∈ MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε ρ₀) := by
  rw [MonoidAlgebra.tiedRows_def, Submodule.mem_comap, LinearMap.map_smul_of_tower]
  exact smul_mem_tieIdeal
    (MonoidAlgebra.range_linearCombination_le_ker_augmentation gen (LinearMap.mem_range_self _ r))

variable {z : G → ι → (MvPolynomial J O)[G]}

/-- The ties. If the rows `z (τ k)` and `z (φ k)` are coordinates of the `τ k - 1` and `φ k - 1`
in the `gen i - 1` modulo the tie ideal, then the row `z (τ k) - X (κ k) • (ε (κ k))(φ k) z (φ k)`
is tied for the tie ideal. -/
theorem sub_X_smul_mem_tiedRows_tieIdeal {k : K}
    (hτ : ∑ i, z (τ k) i * (single (gen i) 1 - 1) - (single (τ k) 1 - 1) ∈
      tieIdeal u p κ τ φ ε ρ₀)
    (hφ : ∑ i, z (φ k) i * (single (gen i) 1 - 1) - (single (φ k) 1 - 1) ∈
      tieIdeal u p κ τ φ ε ρ₀) :
    z (τ k) - (MvPolynomial.X (κ k) : MvPolynomial J O) •
      Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k)) • z (φ k) ∈
      MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε ρ₀) := by
  classical
  set c := Polynomial.aeval (single (φ k) (1 : MvPolynomial J O)) (ε (κ k))
  have h := MonoidAlgebra.linearCombination_mem_tiedRows (gen := gen) (z := z)
    (Finsupp.single (τ k) 1 - Finsupp.single (φ k) ((MvPolynomial.X (κ k) : MvPolynomial J O) • c))
    (s := {τ k} ∪ {φ k})
    (Finsupp.support_sub.trans <|
      Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
    (by simpa only [Finset.forall_mem_union, Finset.mem_singleton, forall_eq] using ⟨hτ, hφ⟩)
    (by simpa [smul_mul_assoc] using tie_mem_tieIdeal k)
  simpa [smul_assoc] using h

end TieIdeal

section ScalarRelation

variable {O G J K Y A : Type*} [CommRing O] [Monoid G] [Ring A] [Algebra (MvPolynomial J O) A]
  [Module O A] [IsScalarTower O (MvPolynomial J O) A]
  {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O} {κ : K → J} {τ φ : K → G}
  {ε : J → Polynomial O} {ρ₀ : (MvPolynomial J O)[G]}

/-- A scalar relation `∑_g θ_g (u x g - 1) = 0`, holding for every `x`, puts `∑_g θ_g (g - 1)` in
the tie ideal. -/
theorem linearCombination_mem_tieIdeal {θ : G →₀ O}
    (hθ : Finsupp.linearCombination O
      (fun g x ↦ u x (single g (1 : MvPolynomial J O)) - 1 : G → Y → A) θ = 0) :
    Finsupp.linearCombination O (fun g ↦ single g (1 : MvPolynomial J O) - 1) θ ∈
      tieIdeal u p κ τ φ ε ρ₀ :=
  mem_tieIdeal_of_forall_eq_zero fun x ↦ by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, AlgHom.map_smul_of_tower]
      using congrFun hθ x

end ScalarRelation

/-! ### The tied normalizer -/

section TiedNormalizer

variable {O R G : Type*} [CommRing O] [Ring R] [Algebra O R] [Monoid G]

/-- The **tied normalizer** `ρ₀ = n + (1 - n)(a - 1)` with `n = c₁ (γ - 1)`, in the group algebra
`R[G]` over an `O`-algebra `R`. -/
noncomputable def tiedNormalizer (γ a : G) (c₁ : O) : R[G] :=
  c₁ • (single γ 1 - 1) + (1 - c₁ • (single γ 1 - 1)) * (single a 1 - 1)

/-- The defining formula of the tied normalizer. -/
theorem tiedNormalizer_def (γ a : G) (c₁ : O) :
    (tiedNormalizer γ a c₁ : R[G]) =
      c₁ • (single γ 1 - 1) + (1 - c₁ • (single γ 1 - 1)) * (single a 1 - 1) :=
  (rfl)

/-- The row `c₁ z γ + (1 - n) z a`, `n = c₁ (γ - 1)`, of the tied normalizer: when the rows `z γ`
and `z a` are coordinates of `γ - 1` and `a - 1` modulo a left ideal, it gives coordinates of the
tied normalizer modulo the same left ideal (`TauCeti.sum_tiedNormalizerRow_mul_sub_mem`). -/
noncomputable def tiedNormalizerRow {ι : Type*} (z : G → ι → R[G]) (γ a : G) (c₁ : O) : ι → R[G] :=
  c₁ • z γ + (1 - c₁ • (single γ (1 : R) - 1)) • z a

/-- The entries of the row of the tied normalizer. -/
@[simp]
theorem tiedNormalizerRow_apply {ι : Type*} (z : G → ι → R[G]) (γ a : G) (c₁ : O) (i : ι) :
    tiedNormalizerRow z γ a c₁ i = c₁ • z γ i + (1 - c₁ • (single γ (1 : R) - 1)) * z a i := by
  simp [tiedNormalizerRow]

/-- The tied normalizer lies in the augmentation ideal. -/
@[simp]
theorem augmentation_tiedNormalizer (γ a : G) (c₁ : O) :
    augmentation R G (tiedNormalizer γ a c₁) = 0 := by
  simp [tiedNormalizer_def, Algebra.smul_def]

variable {ι : Type*} [Fintype ι] {gen : ι → G} {𝔞 : Ideal R[G]} {z : G → ι → R[G]} {γ a : G}

/-- If the rows `z γ` and `z a` are coordinates of `γ - 1` and `a - 1` in the `gen i - 1` modulo
`𝔞`, then the row of the tied normalizer gives coordinates of the tied normalizer modulo `𝔞`. -/
theorem sum_tiedNormalizerRow_mul_sub_mem (c₁ : O)
    (hγ : ∑ i, z γ i * (single (gen i) 1 - 1) - (single γ 1 - 1) ∈ 𝔞)
    (ha : ∑ i, z a i * (single (gen i) 1 - 1) - (single a 1 - 1) ∈ 𝔞) :
    ∑ i, tiedNormalizerRow z γ a c₁ i * (single (gen i) 1 - 1) - tiedNormalizer γ a c₁ ∈ 𝔞 := by
  classical
  set θ := Finsupp.single γ (c₁ • 1) + Finsupp.single a (1 - c₁ • (single γ (1 : R) - 1))
  have hz : Finsupp.linearCombination R[G] z θ = tiedNormalizerRow z γ a c₁ := by
    simp only [θ, map_add, Finsupp.linearCombination_single, smul_one_smul, tiedNormalizerRow]
  have hρ₀ : Finsupp.linearCombination R[G] (fun g ↦ single g (1 : R) - 1) θ =
      tiedNormalizer γ a c₁ := by
    simp only [θ, map_add, Finsupp.linearCombination_single, smul_one_mul, smul_eq_mul,
      tiedNormalizer_def]
  rw [← hz, ← hρ₀]
  exact MonoidAlgebra.sum_linearCombination_mul_sub_mem θ (s := {γ} ∪ {a})
    (Finsupp.support_add.trans <|
      Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
    (by simpa only [Finset.forall_mem_union, Finset.mem_singleton, forall_eq] using ⟨hγ, ha⟩)

/-- If the rows `z γ` and `z a` are coordinates of `γ - 1` and `a - 1` in the `gen i - 1` modulo
`𝔞`, and `c` times the tied normalizer lies in `𝔞`, then `c` times the row of the tied normalizer
is tied modulo `𝔞`. -/
theorem smul_tiedNormalizerRow_mem_tiedRows {c₁ : O}
    (hγ : ∑ i, z γ i * (single (gen i) 1 - 1) - (single γ 1 - 1) ∈ 𝔞)
    (ha : ∑ i, z a i * (single (gen i) 1 - 1) - (single a 1 - 1) ∈ 𝔞) {c : R[G]}
    (hc : c * tiedNormalizer γ a c₁ ∈ 𝔞) :
    c • tiedNormalizerRow z γ a c₁ ∈ MonoidAlgebra.tiedRows gen 𝔞 := by
  rw [MonoidAlgebra.tiedRows_def, Submodule.mem_comap, map_smul, smul_eq_mul,
    Fintype.linearCombination_apply]
  have h := add_mem (Ideal.mul_mem_left 𝔞 c (sum_tiedNormalizerRow_mul_sub_mem c₁ hγ ha)) hc
  simpa only [← mul_add, sub_add_cancel, smul_eq_mul] using h

/-- If the rows `z γ` and `z a` are coordinates of `γ - 1` and `a - 1` in the `gen i - 1` modulo
the tie ideal for the tied normalizer `ρ₀` of `(γ, a, c₁)`, then every multiple of the row of `ρ₀`
by an element of the augmentation ideal is tied for that tie ideal. -/
theorem smul_tiedNormalizerRow_mem_tiedRows_tieIdeal {J Y A K : Type*} [Semiring A]
    [Algebra (MvPolynomial J O) A] {u : Y → (MvPolynomial J O)[G] →ₐ[MvPolynomial J O] A} {p : O}
    {κ : K → J} {τ φ : K → G} {ε : J → Polynomial O} {z : G → ι → (MvPolynomial J O)[G]}
    {c₁ : O}
    (hγ : ∑ i, z γ i * (single (gen i) 1 - 1) - (single γ 1 - 1) ∈
      tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁))
    (ha : ∑ i, z a i * (single (gen i) 1 - 1) - (single a 1 - 1) ∈
      tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁)) {r : (MvPolynomial J O)[G]}
    (hr : r ∈ RingHom.ker (augmentation (MvPolynomial J O) G)) :
    r • tiedNormalizerRow z γ a c₁ ∈
      MonoidAlgebra.tiedRows gen (tieIdeal u p κ τ φ ε (tiedNormalizer γ a c₁)) :=
  smul_tiedNormalizerRow_mem_tiedRows hγ ha (mul_mem_tieIdeal hr)

end TiedNormalizer

end TauCeti

/-! ### Values of the tied normalizer -/

namespace AlgHom

open TauCeti

variable {O R G B : Type*} [CommRing O] [Ring R] [Algebra O R] [Monoid G] [Semiring B]
  [Algebra O B] (f : R[G] →ₐ[O] B) {γ : G} {c₁ : O}

/-- Where `γ` acts by a scalar `y` with `c₁ (y - 1) = 1`, `n = c₁ (γ - 1)` acts as `1`. -/
theorem map_smul_single_sub_one_of_eq_algebraMap {y : O} (hγ : f (single γ 1) = algebraMap O B y)
    (hc₁ : c₁ * (y - 1) = 1) : f (c₁ • (single γ 1 - 1)) = 1 := by
  rw [map_smul, f.map_sub_of_eq_algebraMap hγ (c := 1) (by simp), Algebra.smul_def, ← map_mul, hc₁,
    map_one]

/-- Where `n = c₁ (γ - 1)` acts as `1`, `1 - n` acts as `0`. -/
private theorem map_one_sub_smul_single_sub_one (hn : f (c₁ • (single γ 1 - 1)) = 1) :
    f (1 - c₁ • (single γ 1 - 1)) = 0 := by
  rw [f.map_sub_of_eq_algebraMap (y := 1) (c := 1) (by simp) (by simp [hn]), sub_self, map_zero]

/-- Where `n = c₁ (γ - 1)` acts as `1`, the tied normalizer acts as `1`. -/
theorem map_tiedNormalizer_of_map_smul_eq_one (hn : f (c₁ • (single γ 1 - 1)) = 1) (a : G) :
    f (tiedNormalizer γ a c₁) = 1 := by
  simp [tiedNormalizer_def, hn, f.map_one_sub_smul_single_sub_one hn]

/-- If `γ` acts by a scalar `y` with `c₁ (y - 1) = 1`, the tied normalizer acts as `1`. -/
theorem map_tiedNormalizer_of_eq_algebraMap {y : O} (hγ : f (single γ 1) = algebraMap O B y)
    (hc₁ : c₁ * (y - 1) = 1) (a : G) : f (tiedNormalizer γ a c₁) = 1 :=
  f.map_tiedNormalizer_of_map_smul_eq_one (f.map_smul_single_sub_one_of_eq_algebraMap hγ hc₁) a

/-- If `γ` acts trivially, the tied normalizer acts as `a - 1`. -/
theorem map_tiedNormalizer_of_eq_one {C : Type*} [Ring C] [Algebra O C] (f : R[G] →ₐ[O] C)
    (hγ : f (single γ 1) = 1) (a : G) (c₁ : O) :
    f (tiedNormalizer γ a c₁) = f (single a 1) - 1 := by
  simp [tiedNormalizer_def, hγ]

/-- Where `n = c₁ (γ - 1)` acts as `1`, the entries of `(γ - 1)` times the row of the tied
normalizer have the images of the entries of `z γ`. This is an identity of images; that row is
tied by `TauCeti.smul_tiedNormalizerRow_mem_tiedRows_tieIdeal`, under its coordinate
hypotheses. -/
theorem map_sub_one_mul_tiedNormalizerRow {ι : Type*} {z : G → ι → R[G]}
    (hn : f (c₁ • (single γ 1 - 1)) = 1) (a : G) (i : ι) :
    f ((single γ 1 - 1) * tiedNormalizerRow z γ a c₁ i) = f (z γ i) := by
  have h : (single γ 1 - 1) * tiedNormalizerRow z γ a c₁ i =
      c₁ • (single γ 1 - 1) * z γ i + (single γ 1 - 1) * (1 - c₁ • (single γ 1 - 1)) * z a i := by
    rw [tiedNormalizerRow_apply, mul_add, mul_smul_comm, smul_mul_assoc, mul_assoc]
  simp only [h, map_add, map_mul, hn, f.map_one_sub_smul_single_sub_one hn, one_mul, mul_zero,
    zero_mul, add_zero]

/-- Where `γ` acts trivially, the entries of `g - 1` times the row of the tied normalizer have
the images `(f g - 1) (c₁ f (z γ i) + f (z a i))`. For a character `f` trivial on `γ`, these are
the relations that make the functions of tied rows character cocycles
(`TauCeti.isCharacterCocycle_of_mem_functionModule`). -/
theorem map_sub_one_mul_tiedNormalizerRow_of_map_single_eq_one {C : Type*} [Ring C]
    [Algebra O C] (f : R[G] →ₐ[O] C) {ι : Type*} {z : G → ι → R[G]} (hγ : f (single γ 1) = 1)
    (g a : G) (c₁ : O) (i : ι) :
    f ((single g 1 - 1) * tiedNormalizerRow z γ a c₁ i) =
      (f (single g 1) - 1) * (c₁ • f (z γ i) + f (z a i)) := by
  simp [hγ]

end AlgHom
