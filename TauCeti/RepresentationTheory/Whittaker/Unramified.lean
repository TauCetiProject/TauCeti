/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.Whittaker.Function
public import TauCeti.RepresentationTheory.Whittaker.Spherical
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.UnitriangularCosets
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RingTheory.MvPolynomial.Symmetric.Defs
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Whittaker functions invariant under `GLₙ(𝒪)`

Let `F` be a nonarchimedean local field with ring of integers `𝒪` and uniformizer `π`, and let `ψ`
be an additive character of `F` that is trivial on `𝒪` and nontrivial on `π⁻¹ 𝒪`. By the Iwasawa
decomposition, a Whittaker function `W` for `ψ` on `GLₙ₊₁(F)` that is right invariant under
`GLₙ₊₁(𝒪)` is determined by its values at the matrices `π^a = diag(π^{a₀}, …, π^{aₙ})`. These values
vanish unless `a` is weakly decreasing, and are arbitrary for the weakly decreasing `a`, the
dominant weights. These statements are proved for a discrete valuation ring and its fraction field.

For the spherical vector `v` of an irreducible unramified generic representation with Satake
parameters `z₀, …, zₙ`, Shintani's formula says that the Whittaker function `W_v` has the values
`W_v(π^λ) = q ^ (∑ᵢ (i - n / 2) λᵢ) (z₀ ⋯ zₙ)^m s_μ(z) W_v(1)` for the dominant weights `λ`, where
`q` is the order of the residue field, `m = λₙ` the last entry of `λ`, and `s_μ` the Schur
polynomial of the Young diagram `μ` with rows `λᵢ - m`. If `λ` has nonnegative entries, then
`(z₀ ⋯ zₙ)^m s_μ(z) = s_λ(z)`. The predicate `TauCeti.IsUnramifiedWhittakerFunction` collects these
properties of a function, without a representation. If `ψ` is nontrivial on `π⁻¹ 𝒪`, then such a
function is determined by `z` and its value at `1`.

## Main definitions

* `TauCeti.IsUnramifiedWhittakerFunction π ψ z W`: `W` is a `GLₙ₊₁(𝒪)`-invariant Whittaker function
  for `ψ` whose values at `π^λ`, for all dominant weights `λ`, are those of Shintani's formula for
  the parameters `z`.

## Main results

* `TauCeti.IsWhittakerFunction.apply_diagonal_zpow_eq_zero`: `W(π^a) = 0` unless `a` is weakly
  decreasing.
* `TauCeti.exists_isWhittakerFunction_apply_diagonal_zpow`: for every function `c` on the dominant
  weights there is such a `W` with `W(π^λ) = c(λ)`.
* `TauCeti.IsWhittakerFunction.eq_of_apply_diagonal_zpow_eq`: `W` is determined by its values at
  `π^λ` for the dominant weights `λ`.
* `TauCeti.isUnramifiedWhittakerFunction_comp_perm_iff`: the order of the parameters does not
  matter.
* `TauCeti.isUnramifiedWhittakerFunction_congr_of_valuation_eq`: the choice of the uniformizer does
  not matter.
* `TauCeti.exists_isUnramifiedWhittakerFunction`: for all parameters `z` there is a function `W` as
  above with `W(1) = 1`.
* `TauCeti.IsUnramifiedWhittakerFunction.eq_of_apply_one_eq`: `W` is determined by `z` and `W(1)`.
* `TauCeti.isUnramifiedWhittakerFunction_whittakerMap`,
  `TauCeti.isUnramifiedWhittakerFunction_inv_whittakerMap`: the Whittaker function `W_v` of a
  spherical vector `v` with Satake parameters `z` is unramified with parameters `z`.

## References

* T. Shintani, *On an explicit formula for class-1 Whittaker functions on `GLₙ` over `𝔓`-adic
  fields*, Proc. Japan Acad. 52 (1976), 180–182.
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 7.
-/

public section

open HeckeRing.GLn Matrix MvPolynomial ValuativeRel

namespace TauCeti

variable {n : ℕ}

section DiscreteValuationRing

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] {ϖ : R} {π : Kˣ} {ψ : AddChar K ℂ}
  {W : GL (Fin (n + 1)) K → ℂ}

/-- **The support on the torus of a `GLₙ₊₁(R)`-invariant Whittaker function.** If `ψ` is nontrivial
on `π⁻¹ R`, then `W(π^a) = 0` unless `a` is weakly decreasing. -/
theorem IsWhittakerFunction.apply_diagonal_zpow_eq_zero (hW : IsWhittakerFunction ψ W)
    (hπ : algebraMap R K ϖ = π) (hψ : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1)
    (hK : ∀ g, ∀ k ∈ integralGL R K (Fin (n + 1)), W (g * k) = W g) {a : Fin (n + 1) → ℤ}
    (ha : ¬ Antitone a) : W (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) = 0 := by
  obtain ⟨φ, ℓ, w, rfl, hw, hℓ⟩ := hW.exists_whittakerMap_eq
  obtain ⟨x, hx⟩ := hψ
  rw [← hℓ]
  refine Representation.whittakerMap_apply_diagonal_zpow_eq_zero hπ
    ⟨x, fun h ↦ hx (by simpa using h)⟩ ℓ
    (Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k hk ↦
      Subtype.ext (funext fun g ↦ ?_)) ha
  simpa [hw] using hK g k hk

/-- If `ψ` is trivial on `R` and `a` is weakly decreasing, then the character of `N` attached to `ψ`
is trivial on `N ∩ π^a GLₙ₊₁(R) π^{-a}`. -/
private theorem adjacentChar_eq_one_of_mul_diagonal_eq (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1) {a : Fin (n + 1) → ℤ} (ha : Antitone a)
    {u : upperUnitriangularGroup (Fin (n + 1)) K} {k : GL (Fin (n + 1)) K}
    (hk : k ∈ integralGL R K (Fin (n + 1)))
    (h : u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) =
      GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) :
    UpperUnitriangularGroup.adjacentChar ψ 1 u = 1 := by
  obtain ⟨k, rfl⟩ := hk
  rw [UpperUnitriangularGroup.adjacentChar_apply, eq_mul_inv_of_mul_eq h]
  simp only [Pi.one_apply, one_mul, diagGL_mul_mul_inv_apply, GeneralLinearGroup.map_apply]
  rw [sum_zpow_mul_algebraMap_mul_zpow_inv hπ ha, hψ]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

/-- **Existence of `GLₙ₊₁(R)`-invariant Whittaker functions**: if `ψ` is trivial on `R`, then for
every function `c` on the dominant weights there is a right `GLₙ₊₁(R)`-invariant Whittaker function
`W` for `ψ` with `W(π^λ) = c(λ)` for every dominant weight `λ`. -/
theorem exists_isWhittakerFunction_apply_diagonal_zpow (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    (hψ : ∀ x : R, ψ (algebraMap R K x) = 1) (c : DominantWeight (n + 1) → ℂ) :
    ∃ W : GL (Fin (n + 1)) K → ℂ, IsWhittakerFunction ψ W ∧
      (∀ g, ∀ k ∈ integralGL R K (Fin (n + 1)), W (g * k) = W g) ∧
      ∀ l : DominantWeight (n + 1), W (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) = c l := by
  classical
  let T (a : Fin (n + 1) → ℤ) : ℂ := if ha : Antitone a then c ⟨a, ha⟩ else 0
  have hdec (g : GL (Fin (n + 1)) K) : ∃ (u : upperUnitriangularGroup (Fin (n + 1)) K)
      (a : Fin (n + 1) → ℤ), ∃ k ∈ integralGL R K (Fin (n + 1)),
        g = u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k :=
    let ⟨u, hu, h⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ g
    ⟨⟨u, hu⟩, h⟩
  choose u a k hk hg using hdec
  let W (g : GL (Fin (n + 1)) K) : ℂ := UpperUnitriangularGroup.adjacentChar ψ 1 (u g) * T (a g)
  -- The value of `W` does not depend on the choice of the decomposition.
  have hW (v : upperUnitriangularGroup (Fin (n + 1)) K) (b : Fin (n + 1) → ℤ)
      {j : GL (Fin (n + 1)) K} (hj : j ∈ integralGL R K (Fin (n + 1))) :
      W (v * GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * j) =
        UpperUnitriangularGroup.adjacentChar ψ 1 v * T b := by
    set g : GL (Fin (n + 1)) K := v * GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * j with hgdef
    have hab : a g = b := eq_of_mul_diagonal_zpow_mul_eq hϖ.not_isUnit hπ (u g).property v.property
      (hk g) hj ((hg g).symm.trans hgdef)
    by_cases hb : Antitone b
    · have h1 := adjacentChar_eq_one_of_mul_diagonal_eq hπ hψ hb (u := v⁻¹ * u g)
        (mul_mem hj (inv_mem (hk g))) (by
          have h := hg g
          rw [hab, ← mul_inv_eq_iff_eq_mul] at h
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← h, hgdef]
          group)
      simp only [W, hab]
      rw [← mul_inv_cancel_left v (u g), map_mul, h1, mul_one]
    · simp [W, hab, T, hb]
  refine ⟨W, isWhittakerFunction_iff.2 fun v g ↦ ?_, fun g j hj ↦ ?_, fun l ↦ ?_⟩
  · have h := hW (v * u g) (a g) (hk g)
    rw [Subgroup.coe_mul, mul_assoc (v : GL (Fin (n + 1)) K), mul_assoc (v : GL (Fin (n + 1)) K),
      ← hg g, map_mul, mul_assoc] at h
    exact h
  · have h := hW (u g) (a g) (mul_mem (hk g) hj)
    rwa [← mul_assoc, ← hg g] at h
  · have h := hW 1 l.val (one_mem _)
    rw [map_one, one_mul, OneMemClass.coe_one, one_mul, mul_one] at h
    simpa [T, l.antitone] using h

/-- **Uniqueness of `GLₙ₊₁(R)`-invariant Whittaker functions**: if `ψ` is nontrivial on `π⁻¹ R`,
then two right `GLₙ₊₁(R)`-invariant Whittaker functions for `ψ` are equal if they agree at `π^λ` for
every dominant weight `λ`. -/
theorem IsWhittakerFunction.eq_of_apply_diagonal_zpow_eq {W' : GL (Fin (n + 1)) K → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ W') (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π)
    (hψ : ∃ x : R, ψ ((π : K)⁻¹ * algebraMap R K x) ≠ 1)
    (hK : ∀ g, ∀ k ∈ integralGL R K (Fin (n + 1)), W (g * k) = W g)
    (hK' : ∀ g, ∀ k ∈ integralGL R K (Fin (n + 1)), W' (g * k) = W' g)
    (h : ∀ l : DominantWeight (n + 1), W (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) =
      W' (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i)) : W = W' := by
  funext g
  obtain ⟨u, hu, a, k, hk, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hπ g
  rw [hK _ k hk, hK' _ k hk, isWhittakerFunction_iff.1 hW ⟨u, hu⟩,
    isWhittakerFunction_iff.1 hW' ⟨u, hu⟩]
  congr 1
  by_cases ha : Antitone a
  · exact h ⟨a, ha⟩
  · rw [hW.apply_diagonal_zpow_eq_zero hπ hψ hK ha, hW'.apply_diagonal_zpow_eq_zero hπ hψ hK' ha]

end DiscreteValuationRing

/-! ### The values of Shintani's formula -/

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ : AddChar F ℂ} {π : Fˣ} {W : GL (Fin (n + 1)) F → ℂ}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The condition that `ψ` is nontrivial on `c 𝒪`, for the elements of `𝒪` as a ring. -/
private theorem exists_apply_mul_algebraMap_ne_one {M : Type*} [Monoid M] {ψ : AddChar F M} {c : F}
    (hψ : ∃ x ∈ 𝒪[F], ψ (c * x) ≠ 1) : ∃ x : 𝒪[F], ψ (c * algebraMap 𝒪[F] F x) ≠ 1 := by
  simpa [Algebra.algebraMap_ofSubring] using hψ

/-- `W` is an *unramified Whittaker function* on `GLₙ₊₁(F)` with parameters `z₀, …, zₙ`: it is a
right `GLₙ₊₁(𝒪)`-invariant Whittaker function for `ψ` whose values at `π^λ` are those of Shintani's
formula, for all dominant weights `λ`. The factor `q ^ (∑ᵢ (i - n / 2) λᵢ)`, the square root of the
modular character of the Borel subgroup, is written as a power of `√q`. There is no normalization
of `W 1`, which can be zero. -/
structure IsUnramifiedWhittakerFunction (π : Fˣ) (ψ : AddChar F ℂ) (z : Fin (n + 1) → ℂˣ)
    (W : GL (Fin (n + 1)) F → ℂ) : Prop where
  /-- `W` is a Whittaker function. -/
  isWhittakerFunction : IsWhittakerFunction ψ W
  /-- `W` is right invariant under `GLₙ₊₁(𝒪)`. -/
  apply_mul_of_mem (g : GL (Fin (n + 1)) F) {k : GL (Fin (n + 1)) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin (n + 1))) : W (g * k) = W g
  /-- Shintani's formula. For `λ` with nonnegative entries, the product of the power of `∏ᵢ zᵢ` and
  the value of the Schur polynomial is the value of the Schur polynomial of `λ`, see
  `TauCeti.IsUnramifiedWhittakerFunction.apply_diagonal_zpow_of_isPolynomial`. -/
  apply_diagonal_zpow (l : DominantWeight (n + 1)) :
    W (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) =
      ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) *
        (((∏ i, z i) ^ l.detShift : ℂˣ) *
          eval (fun i ↦ (z i : ℂ)) (diagramSchurPoly (n + 1) ℂ l.detShiftShape)) * W 1

/-- Shintani's formula for an unramified Whittaker function at the dominant weights `λ` with
nonnegative entries, in terms of the Schur polynomial `s_λ`. -/
theorem IsUnramifiedWhittakerFunction.apply_diagonal_zpow_of_isPolynomial {z : Fin (n + 1) → ℂˣ}
    (hW : IsUnramifiedWhittakerFunction π ψ z W) {l : DominantWeight (n + 1)}
    (hl : l.IsPolynomial) :
    W (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) =
      ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) *
        eval (fun i ↦ (z i : ℂ)) (diagramSchurPoly (n + 1) ℂ l.shape) * W 1 := by
  rw [hW.apply_diagonal_zpow, eval_diagramSchurPoly_shape hl]

/-- The parameters of an unramified Whittaker function are unordered: a permutation of them does not
change the condition. -/
@[simp]
theorem isUnramifiedWhittakerFunction_comp_perm_iff {z : Fin (n + 1) → ℂˣ}
    (σ : Equiv.Perm (Fin (n + 1))) :
    IsUnramifiedWhittakerFunction π ψ (z ∘ σ) W ↔ IsUnramifiedWhittakerFunction π ψ z W := by
  have hprod : ∏ i, (z ∘ σ) i = ∏ i, z i := Equiv.prod_comp σ z
  have heval (μ : YoungDiagram) : eval (fun i ↦ ((z ∘ σ) i : ℂ)) (diagramSchurPoly (n + 1) ℂ μ) =
      eval (fun i ↦ (z i : ℂ)) (diagramSchurPoly (n + 1) ℂ μ) := by
    rw [← eval₂_id, ← eval₂_id]
    exact (isSymmetric_diagramSchurPoly (n + 1) ℂ μ).eval₂_comp_perm _ σ fun i ↦ (z i : ℂ)
  refine ⟨fun h ↦ ⟨h.isWhittakerFunction, h.apply_mul_of_mem, fun l ↦ ?_⟩,
    fun h ↦ ⟨h.isWhittakerFunction, h.apply_mul_of_mem, fun l ↦ ?_⟩⟩
  · rw [h.apply_diagonal_zpow, hprod, heval]
  · rw [h.apply_diagonal_zpow, hprod, heval]

/-- Whether `W` is an unramified Whittaker function with parameters `z` depends on `π` only through
its valuation. In particular, the choice of the uniformizer does not matter. -/
theorem isUnramifiedWhittakerFunction_congr_of_valuation_eq {π' : Fˣ} {z : Fin (n + 1) → ℂˣ}
    (h : valuation F (π : F) = valuation F (π' : F)) :
    IsUnramifiedWhittakerFunction π ψ z W ↔ IsUnramifiedWhittakerFunction π' ψ z W := by
  -- For a unit `u` of `𝒪`, the matrix `(π u)^λ` is the product of `π^λ` and a matrix in `GLₙ₊₁(𝒪)`.
  have key {ϖ ϖ' : Fˣ} (h : valuation F (ϖ : F) = valuation F (ϖ' : F))
      (hW : IsUnramifiedWhittakerFunction ϖ ψ z W) : IsUnramifiedWhittakerFunction ϖ' ψ z W := by
    refine ⟨hW.isWhittakerFunction, hW.apply_mul_of_mem, fun l ↦ ?_⟩
    have hk : GeneralLinearGroup.diagonal (fun i ↦ (ϖ⁻¹ * ϖ') ^ l.val i) ∈
        integralGL 𝒪[F] F (Fin (n + 1)) :=
      diagGL_mem_integralGL_integer_iff.2 fun i ↦ by simp [← h]
    rw [← hW.apply_diagonal_zpow,
      ← hW.apply_mul_of_mem (GeneralLinearGroup.diagonal fun i ↦ ϖ ^ l.val i) hk, ← map_mul]
    congr 2
    ext i
    simp [mul_zpow]
  exact ⟨key h, key h.symm⟩

/-- Unramified Whittaker functions with the same parameters can be added. -/
theorem IsUnramifiedWhittakerFunction.add {z : Fin (n + 1) → ℂˣ} {W' : GL (Fin (n + 1)) F → ℂ}
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hW' : IsUnramifiedWhittakerFunction π ψ z W') :
    IsUnramifiedWhittakerFunction π ψ z (W + W') where
  isWhittakerFunction := hW.isWhittakerFunction.add hW'.isWhittakerFunction
  apply_mul_of_mem g k hk := by
    rw [Pi.add_apply, Pi.add_apply, hW.apply_mul_of_mem g hk, hW'.apply_mul_of_mem g hk]
  apply_diagonal_zpow l := by
    rw [Pi.add_apply, Pi.add_apply, hW.apply_diagonal_zpow l, hW'.apply_diagonal_zpow l, mul_add]

/-- Unramified Whittaker functions with given parameters can be multiplied by scalars. -/
theorem IsUnramifiedWhittakerFunction.const_smul {z : Fin (n + 1) → ℂˣ}
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (c : ℂ) :
    IsUnramifiedWhittakerFunction π ψ z (c • W) where
  isWhittakerFunction := hW.isWhittakerFunction.const_smul c
  apply_mul_of_mem g k hk := by rw [Pi.smul_apply, Pi.smul_apply, hW.apply_mul_of_mem g hk]
  apply_diagonal_zpow l := by
    rw [Pi.smul_apply, Pi.smul_apply, hW.apply_diagonal_zpow l, mul_smul_comm]

/-- An unramified Whittaker function vanishes at `π^a` unless `a` is weakly decreasing, if `ψ` is
nontrivial on `π⁻¹ 𝒪`. -/
theorem IsUnramifiedWhittakerFunction.apply_diagonal_zpow_eq_zero {z : Fin (n + 1) → ℂˣ}
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hπ : IsUniformizer F π)
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1) {a : Fin (n + 1) → ℤ} (ha : ¬ Antitone a) :
    W (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) = 0 :=
  let ⟨_, _, hϖπ⟩ := hπ.exists_irreducible_algebraMap_eq
  hW.isWhittakerFunction.apply_diagonal_zpow_eq_zero hϖπ
    (exists_apply_mul_algebraMap_ne_one hψ) (fun g _ hk ↦ hW.apply_mul_of_mem g hk) ha

/-- **Uniqueness of unramified Whittaker functions**: if `ψ` is nontrivial on `π⁻¹ 𝒪`, then two
unramified Whittaker functions for `ψ` with the same parameters are equal if they agree at `1`. -/
theorem IsUnramifiedWhittakerFunction.eq_of_apply_one_eq {z : Fin (n + 1) → ℂˣ}
    {W' : GL (Fin (n + 1)) F → ℂ} (hW : IsUnramifiedWhittakerFunction π ψ z W)
    (hW' : IsUnramifiedWhittakerFunction π ψ z W') (hπ : IsUniformizer F π)
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1) (h : W 1 = W' 1) : W = W' := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := hπ.exists_irreducible_algebraMap_eq
  exact hW.isWhittakerFunction.eq_of_apply_diagonal_zpow_eq hW'.isWhittakerFunction hϖ hϖπ
    (exists_apply_mul_algebraMap_ne_one hψ)
    (fun g _ hk ↦ hW.apply_mul_of_mem g hk) (fun g _ hk ↦ hW'.apply_mul_of_mem g hk)
    fun l ↦ by rw [hW.apply_diagonal_zpow, hW'.apply_diagonal_zpow, h]

/-- **Existence of unramified Whittaker functions**: if `ψ` is trivial on `𝒪`, then for all
parameters `z` there is an unramified Whittaker function `W` with `W(1) = 1`. -/
theorem exists_isUnramifiedWhittakerFunction (hπ : IsUniformizer F π) (hψ : ∀ x ∈ 𝒪[F], ψ x = 1)
    (z : Fin (n + 1) → ℂˣ) : ∃ W, IsUnramifiedWhittakerFunction π ψ z W ∧ W 1 = 1 := by
  obtain ⟨ϖ, hϖ, hϖπ⟩ := hπ.exists_irreducible_algebraMap_eq
  obtain ⟨W, hW, hK, hc⟩ := exists_isWhittakerFunction_apply_diagonal_zpow hϖ hϖπ
    (fun x ↦ hψ _ (by simp [Algebra.algebraMap_ofSubring]))
    fun l ↦ ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) *
      (((∏ i, z i) ^ l.detShift : ℂˣ) *
        eval (fun i ↦ (z i : ℂ)) (diagramSchurPoly (n + 1) ℂ l.detShiftShape))
  have h1 : W 1 = 1 := by
    have h := hc 0
    simp only [DominantWeight.zero_apply, zpow_zero, mul_zero, Finset.sum_const_zero, one_mul,
      DominantWeight.detShift_zero, DominantWeight.detShiftShape_zero, diagramSchurPoly_bot,
      map_one, Units.val_one] at h
    rwa [← Pi.one_def, map_one] at h
  exact ⟨W, ⟨hW, fun g k hk ↦ hK g k hk, fun l ↦ by rw [hc l, h1, mul_one]⟩, h1⟩

/-! ### Spherical vectors -/

section Spherical

open _root_.Representation Finset

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GL (Fin (n + 1)) F) V}
  {z : Fin (n + 1) → ℂˣ} {v : V}

/-- **The Whittaker function of a spherical vector is unramified.** Let `ℓ` be a Whittaker
functional of a representation `ρ` for a character `ψ` that is trivial on `𝒪` and not on `π⁻¹ 𝒪`,
and `v` a vector fixed by `K = GLₙ₊₁(𝒪)` on which the Hecke operators
`[K diag(π, …, π, 1, …, 1) K]`, with `j` entries `π`, act by `q ^ (j (n + 1 - j) / 2) eⱼ(z)`, so
that `z` is the tuple of Satake parameters of `v`. Then `g ↦ ℓ (ρ g v)` is an unramified Whittaker
function with parameters `z`. Its value at `1` is `ℓ v`. -/
theorem isUnramifiedWhittakerFunction_whittakerMap (hπ : IsUniformizer F π) {ψ : AddChar F ℂˣ}
    (hψ : ∀ x ∈ 𝒪[F], ψ x = 1) (hψ' : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (ℓ : ρ.whittakerFunctionals ψ) (hv : ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)), ρ k v = v)
    (hT : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL 𝒪[F] F (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v = (((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (j * (n + 1 - j)) *
        (univ.val.map fun i ↦ (z i : ℂ)).esymm j) • v) :
    IsUnramifiedWhittakerFunction π ((Units.coeHom ℂ).compAddChar ψ) z
      (whittakerMap ℓ v).val where
  isWhittakerFunction := isWhittakerFunction_whittakerMap ℓ v
  apply_mul_of_mem g k hk := by rw [whittakerMap_apply_mul_right, hv k hk]
  apply_diagonal_zpow l := by
    obtain ⟨ϖ, hϖ, hϖπ⟩ := hπ.exists_irreducible_algebraMap_eq
    have hq : (0 : ℝ) < Nat.card 𝓀[F] := natCard_residueField_pos
    let s : ℂˣ := .mk0 ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) (Complex.ofReal_sqrt_ne_zero hq)
    have hs : (s : ℂ) = ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) := Units.val_mk0 _
    have h := whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly hϖ hϖπ
      (fun x ↦ hψ _ (by simp [Algebra.algebraMap_ofSubring]))
      (exists_apply_mul_algebraMap_ne_one hψ') ℓ
      (mem_weightSpace_comp_subgroup_subtype_one_iff.2 hv) (s := s)
      (by rw [hs, Complex.sq_ofReal_sqrt hq.le, Complex.ofReal_natCast]) z
      (by simpa only [hs] using hT) l
    rw [h, Units.val_mul, Units.val_zpow_eq_zpow_val s, hs, mul_assoc (_ ^ _),
      whittakerMap_apply_apply, map_one, one_apply_eq_self]

/-- If `φ ∘ ψ` is trivial on `𝒪` and not on `π⁻¹ 𝒪`, then the Whittaker function `g ↦ ℓ (ρ g v)` of
a spherical vector `v` with Satake parameters `z`, for a Whittaker functional `ℓ` for `φ ∘ ψ⁻¹`, is
an unramified Whittaker function with parameters `z` for the inverse of `φ ∘ ψ` as a character with
values in `ℂ`. As in `TauCeti.isUnramifiedWhittakerFunction_whittakerMap`, the Satake parameters are
given by the eigenvalues of the Hecke operators on `v`. Here `ψ` has values in a commutative monoid
`M` with a homomorphism `φ` to `ℂˣ`, as in `TauCeti.isWhittakerFunction_inv_whittakerMap`. This is
the form of the second function in a Rankin–Selberg integral. -/
theorem isUnramifiedWhittakerFunction_inv_whittakerMap (hπ : IsUniformizer F π) {M : Type*}
    [CommMonoid M] {φ : M →* ℂˣ} {ψ : AddChar F M} (hψ : ∀ x ∈ 𝒪[F], φ (ψ x) = 1)
    (hψ' : ∃ x ∈ 𝒪[F], φ (ψ ((π : F)⁻¹ * x)) ≠ 1)
    (ℓ : ρ.whittakerFunctionals (φ.compAddChar ψ⁻¹))
    (hv : ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)), ρ k v = v)
    (hT : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL 𝒪[F] F (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v = (((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (j * (n + 1 - j)) *
        (univ.val.map fun i ↦ (z i : ℂ)).esymm j) • v) :
    IsUnramifiedWhittakerFunction π ((Units.coeHom ℂ).compAddChar (φ.compAddChar ψ))⁻¹ z
      (whittakerMap ℓ v).val := by
  obtain ⟨x, hx, hψx⟩ := hψ'
  convert isUnramifiedWhittakerFunction_whittakerMap hπ (ψ := φ.compAddChar ψ⁻¹)
    (fun y hy ↦ by simpa [AddChar.inv_apply] using hψ _ (neg_mem hy))
    ⟨-x, neg_mem hx, by simpa [AddChar.inv_apply] using hψx⟩ ℓ hv hT using 1
  ext y
  simp [AddChar.inv_apply]

end Spherical

end TauCeti
