/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
public import TauCeti.NumberTheory.LocalField.Uniformizer
public import TauCeti.RepresentationTheory.ClassicalGroups.DominantWeight
public import TauCeti.RepresentationTheory.Whittaker.Function
public import TauCeti.RepresentationTheory.Whittaker.Spherical
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring

/-!
# Whittaker functions invariant under `GLₙ(𝒪)`

Let `F` be a nonarchimedean local field with ring of integers `𝒪` and uniformizer `π`, and let `ψ`
be an additive character of `F` that is trivial on `𝒪` and nontrivial on `π⁻¹ 𝒪`. By the Iwasawa
decomposition, a Whittaker function `W` for `ψ` on `GLₙ₊₁(F)` that is right invariant under
`GLₙ₊₁(𝒪)` is determined by its values at the matrices `π^a = diag(π^{a₀}, …, π^{aₙ})`. These values
vanish unless `a` is weakly decreasing, and are arbitrary for the weakly decreasing `a`, the
dominant weights.

For the spherical vector `v` of an irreducible unramified generic representation with Satake
parameters `z₀, …, zₙ`, Shintani's formula says that the Whittaker function `W_v` has the values
`W_v(π^λ) = q ^ (∑ᵢ (i - n / 2) λᵢ) s_λ(z) W_v(1)`, where `q` is the order of the residue field and
`s_λ` the Schur polynomial. The predicate `TauCeti.IsUnramifiedWhittakerFunction` collects these
properties of a function, without a representation.

## Main definitions

* `TauCeti.IsUnramifiedWhittakerFunction π ψ z W`: `W` is a `GLₙ₊₁(𝒪)`-invariant Whittaker function
  for `ψ` with the values of Shintani's formula for the parameters `z`.

## Main results

* `TauCeti.IsWhittakerFunction.apply_diagonal_zpow_eq_zero`: `W(π^a) = 0` unless `a` is weakly
  decreasing.
* `TauCeti.exists_isWhittakerFunction_apply_diagonal_zpow`: for every function `c` on the dominant
  weights there is such a `W` with `W(π^λ) = c(λ)`.
* `TauCeti.IsWhittakerFunction.eq_of_apply_diagonal_zpow_eq`: `W` is determined by its values at
  `π^λ` for the dominant weights `λ`.
* `TauCeti.exists_isUnramifiedWhittakerFunction`: for all parameters `z` there is a function `W` as
  above with `W(1) = 1`.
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

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {ψ : AddChar F ℂ} {π : Fˣ} {W : GL (Fin (n + 1)) F → ℂ}

/-- **The support on the torus of a `GLₙ₊₁(𝒪)`-invariant Whittaker function.** If `ψ` is nontrivial
on `π⁻¹ 𝒪`, then `W(π^a) = 0` unless `a` is weakly decreasing. -/
theorem IsWhittakerFunction.apply_diagonal_zpow_eq_zero (hW : IsWhittakerFunction ψ W)
    (hπ : IsUniformizer F π) (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hK : ∀ g, ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)), W (g * k) = W g) {a : Fin (n + 1) → ℤ}
    (ha : ¬ Antitone a) : W (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) = 0 := by
  obtain ⟨x, hx, hψx⟩ := hψ
  simp only [Fin.antitone_iff_succ_le, not_forall, not_le] at ha
  obtain ⟨i, hi⟩ := ha
  -- Conjugation by `π^a` turns the transvection with entry `c` into the one with entry `π⁻¹ x`.
  have hc : ((π ^ (a i.succ - a i.castSucc - 1) : Fˣ) : F) * x ∈ 𝒪[F] :=
    mul_mem (hπ.zpow_mem_integer_iff.2 (by omega)) hx
  refine hW.apply_diagonal_eq_zero (i := i)
    (x := ((π ^ (a i.succ - a i.castSucc - 1) : Fˣ) : F) * x) (hK _ _ ?_) ?_
  · exact ⟨transvectionUnit i.castSucc_lt_succ.ne (⟨_, hc⟩ : 𝒪[F]), map_transvectionUnit ..⟩
  · convert hψx using 2
    simp only [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, zpow_sub₀ π.ne_zero, zpow_one]
    field_simp

/-- If `ψ` is trivial on `𝒪` and `a` is weakly decreasing, then the character of `N` attached to `ψ`
is trivial on `N ∩ π^a GLₙ₊₁(𝒪) π^{-a}`. -/
private theorem adjacentChar_eq_one_of_mul_diagonal_eq (hπ : IsUniformizer F π)
    (hψ : ∀ x ∈ 𝒪[F], ψ x = 1) {a : Fin (n + 1) → ℤ} (ha : Antitone a)
    {u : upperUnitriangularGroup (Fin (n + 1)) F} {k : GL (Fin (n + 1)) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin (n + 1)))
    (h : u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) =
      GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k) :
    UpperUnitriangularGroup.adjacentChar ψ 1 u = 1 := by
  rw [UpperUnitriangularGroup.adjacentChar_apply]
  refine hψ _ (sum_mem fun i _ ↦ ?_)
  have hent := congrArg (fun g : GL (Fin (n + 1)) F ↦ g i.castSucc i.succ) h
  simp only [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply, mul_diagonal, diagonal_mul]
    at hent
  have hu : (u : GL (Fin (n + 1)) F) i.castSucc i.succ =
      ((π ^ (a i.castSucc - a i.succ) : Fˣ) : F) * k i.castSucc i.succ := by
    rw [← mul_left_inj' (π ^ a i.succ).ne_zero, hent, mul_right_comm, ← Units.val_mul,
      ← _root_.zpow_add, sub_add_cancel]
  rw [Pi.one_apply, one_mul, hu]
  exact mul_mem (hπ.zpow_mem_integer_iff.2 (sub_nonneg.2 (ha i.castSucc_lt_succ.le)))
    ((mem_integralGL_integer_iff.1 hk).1 _ _)

/-- The exponents `a` of a matrix `u π^a k` are unique. -/
private theorem eq_of_mul_diagonal_zpow_mul_eq (hπ : IsUniformizer F π)
    {u v : upperUnitriangularGroup (Fin (n + 1)) F} {a b : Fin (n + 1) → ℤ}
    {k j : GL (Fin (n + 1)) F} (hk : k ∈ integralGL 𝒪[F] F (Fin (n + 1)))
    (hj : j ∈ integralGL 𝒪[F] F (Fin (n + 1)))
    (h : u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k =
      v * GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * j) : a = b := by
  funext i
  have hv := (valuation F).map_eq_of_mul_diagGL_mul_eq u.property v.property hk hj h i
  simpa [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ)] using
    (toAdd_normalizedValuation_eq_iff_valuation_eq _ _).2 hv

/-- **Existence of `GLₙ₊₁(𝒪)`-invariant Whittaker functions**: if `ψ` is trivial on `𝒪`, then for
every function `c` on the dominant weights there is a right `GLₙ₊₁(𝒪)`-invariant Whittaker function
`W` for `ψ` with `W(π^λ) = c(λ)` for every dominant weight `λ`. -/
theorem exists_isWhittakerFunction_apply_diagonal_zpow (hπ : IsUniformizer F π)
    (hψ : ∀ x ∈ 𝒪[F], ψ x = 1) (c : DominantWeight (n + 1) → ℂ) :
    ∃ W : GL (Fin (n + 1)) F → ℂ, IsWhittakerFunction ψ W ∧
      (∀ g, ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)), W (g * k) = W g) ∧
      ∀ l : DominantWeight (n + 1), W (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) = c l := by
  classical
  let T (a : Fin (n + 1) → ℤ) : ℂ := if ha : Antitone a then c ⟨a, ha⟩ else 0
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (isUniformizer_iff_exists_irreducible F π).1 hπ
  have hdec (g : GL (Fin (n + 1)) F) : ∃ (u : upperUnitriangularGroup (Fin (n + 1)) F)
      (a : Fin (n + 1) → ℤ), ∃ k ∈ integralGL 𝒪[F] F (Fin (n + 1)),
        g = u * GeneralLinearGroup.diagonal (fun i ↦ π ^ a i) * k :=
    let ⟨u, hu, h⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hϖπ g
    ⟨⟨u, hu⟩, h⟩
  choose u a k hk hg using hdec
  let W (g : GL (Fin (n + 1)) F) : ℂ := UpperUnitriangularGroup.adjacentChar ψ 1 (u g) * T (a g)
  -- The value of `W` does not depend on the choice of the decomposition.
  have hW (v : upperUnitriangularGroup (Fin (n + 1)) F) (b : Fin (n + 1) → ℤ)
      {j : GL (Fin (n + 1)) F} (hj : j ∈ integralGL 𝒪[F] F (Fin (n + 1))) :
      W (v * GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * j) =
        UpperUnitriangularGroup.adjacentChar ψ 1 v * T b := by
    set g : GL (Fin (n + 1)) F := v * GeneralLinearGroup.diagonal (fun i ↦ π ^ b i) * j with hgdef
    have hab : a g = b := eq_of_mul_diagonal_zpow_mul_eq hπ (hk g) hj ((hg g).symm.trans hgdef)
    by_cases hb : Antitone b
    · have h1 := adjacentChar_eq_one_of_mul_diagonal_eq hπ hψ hb (u := v⁻¹ * u g)
        (mul_mem hj (inv_mem (hk g))) (by
          have h := hg g
          rw [hab, hgdef] at h
          rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_eq_iff_eq_mul, ← mul_assoc,
            ← mul_assoc, eq_mul_inv_iff_mul_eq, ← h])
      simp only [W, hab]
      rw [← mul_inv_cancel_left v (u g), map_mul, h1, mul_one]
    · simp [W, hab, T, hb]
  refine ⟨W, isWhittakerFunction_iff.2 fun v g ↦ ?_, fun g j hj ↦ ?_, fun l ↦ ?_⟩
  · have h := hW (v * u g) (a g) (hk g)
    rw [Subgroup.coe_mul, mul_assoc (v : GL (Fin (n + 1)) F), mul_assoc (v : GL (Fin (n + 1)) F),
      ← hg g, map_mul, mul_assoc] at h
    exact h
  · have h := hW (u g) (a g) (mul_mem (hk g) hj)
    rwa [← mul_assoc, ← hg g] at h
  · have h := hW 1 l.val (one_mem _)
    rw [map_one, one_mul, OneMemClass.coe_one, one_mul, mul_one] at h
    simpa [T, l.antitone] using h

/-- **Uniqueness of `GLₙ₊₁(𝒪)`-invariant Whittaker functions**: if `ψ` is nontrivial on `π⁻¹ 𝒪`,
then two right `GLₙ₊₁(𝒪)`-invariant Whittaker functions for `ψ` are equal if they agree at `π^λ` for
every dominant weight `λ`. -/
theorem IsWhittakerFunction.eq_of_apply_diagonal_zpow_eq {W' : GL (Fin (n + 1)) F → ℂ}
    (hW : IsWhittakerFunction ψ W) (hW' : IsWhittakerFunction ψ W') (hπ : IsUniformizer F π)
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (hK : ∀ g, ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)), W (g * k) = W g)
    (hK' : ∀ g, ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)), W' (g * k) = W' g)
    (h : ∀ l : DominantWeight (n + 1), W (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) =
      W' (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i)) : W = W' := by
  funext g
  obtain ⟨ϖ, hϖ, hϖπ⟩ := (isUniformizer_iff_exists_irreducible F π).1 hπ
  obtain ⟨u, hu, a, k, hk, rfl⟩ := exists_eq_mul_diagonal_zpow_mul hϖ hϖπ g
  rw [hK _ k hk, hK' _ k hk, isWhittakerFunction_iff.1 hW ⟨u, hu⟩,
    isWhittakerFunction_iff.1 hW' ⟨u, hu⟩]
  congr 1
  by_cases ha : Antitone a
  · exact h ⟨a, ha⟩
  · rw [hW.apply_diagonal_zpow_eq_zero hπ hψ hK ha, hW'.apply_diagonal_zpow_eq_zero hπ hψ hK' ha]

/-! ### The values of Shintani's formula -/

/-- `W` is an *unramified Whittaker function* on `GLₙ₊₁(F)` with parameters `z₀, …, zₙ`: it is a
right `GLₙ₊₁(𝒪)`-invariant Whittaker function for `ψ` whose values at `π^λ` are those of Shintani's
formula, for the dominant weights `λ` with nonnegative entries. The other dominant weights are not
mentioned, since `s_λ` is then not a polynomial. The factor `q ^ (∑ᵢ (i - n / 2) λᵢ)`, the square
root of the modular character of the Borel subgroup, is written as a power of `√q`. There is no
normalization of `W 1`, which can be zero. -/
structure IsUnramifiedWhittakerFunction (π : Fˣ) (ψ : AddChar F ℂ) (z : Fin (n + 1) → ℂ)
    (W : GL (Fin (n + 1)) F → ℂ) : Prop where
  /-- `W` is a Whittaker function. -/
  isWhittakerFunction : IsWhittakerFunction ψ W
  /-- `W` is right invariant under `GLₙ₊₁(𝒪)`. -/
  apply_mul_of_mem (g : GL (Fin (n + 1)) F) {k : GL (Fin (n + 1)) F}
    (hk : k ∈ integralGL 𝒪[F] F (Fin (n + 1))) : W (g * k) = W g
  /-- Shintani's formula. -/
  apply_diagonal_zpow {l : DominantWeight (n + 1)} (hl : l.IsPolynomial) :
    W (GeneralLinearGroup.diagonal fun i ↦ π ^ l.val i) =
      ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) *
        eval z (diagramSchurPoly (n + 1) ℂ l.shape) * W 1

/-- Unramified Whittaker functions with given parameters can be multiplied by scalars. -/
theorem IsUnramifiedWhittakerFunction.const_smul {z : Fin (n + 1) → ℂ}
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (c : ℂ) :
    IsUnramifiedWhittakerFunction π ψ z (c • W) where
  isWhittakerFunction := hW.isWhittakerFunction.const_smul c
  apply_mul_of_mem g k hk := by rw [Pi.smul_apply, Pi.smul_apply, hW.apply_mul_of_mem g hk]
  apply_diagonal_zpow hl := by
    rw [Pi.smul_apply, Pi.smul_apply, hW.apply_diagonal_zpow hl, mul_smul_comm]

/-- An unramified Whittaker function vanishes at `π^a` unless `a` is weakly decreasing, if `ψ` is
nontrivial on `π⁻¹ 𝒪`. -/
theorem IsUnramifiedWhittakerFunction.apply_diagonal_zpow_eq_zero {z : Fin (n + 1) → ℂ}
    (hW : IsUnramifiedWhittakerFunction π ψ z W) (hπ : IsUniformizer F π)
    (hψ : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1) {a : Fin (n + 1) → ℤ} (ha : ¬ Antitone a) :
    W (GeneralLinearGroup.diagonal fun i ↦ π ^ a i) = 0 :=
  hW.isWhittakerFunction.apply_diagonal_zpow_eq_zero hπ hψ (fun g _ hk ↦ hW.apply_mul_of_mem g hk)
    ha

/-- **Existence of unramified Whittaker functions**: if `ψ` is trivial on `𝒪`, then for all
parameters `z` there is an unramified Whittaker function `W` with `W(1) = 1`. -/
theorem exists_isUnramifiedWhittakerFunction (hπ : IsUniformizer F π) (hψ : ∀ x ∈ 𝒪[F], ψ x = 1)
    (z : Fin (n + 1) → ℂ) : ∃ W, IsUnramifiedWhittakerFunction π ψ z W ∧ W 1 = 1 := by
  obtain ⟨W, hW, hK, hc⟩ := exists_isWhittakerFunction_apply_diagonal_zpow hπ hψ
    fun l ↦ ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (∑ i : Fin (n + 1), (2 * (i : ℤ) - n) * l.val i) *
      eval z (diagramSchurPoly (n + 1) ℂ l.shape)
  have h1 : W 1 = 1 := by
    have h := hc 0
    simp only [DominantWeight.zero_apply, zpow_zero, mul_zero, Finset.sum_const_zero, one_mul,
      DominantWeight.shape_zero, diagramSchurPoly_bot, map_one] at h
    rwa [← Pi.one_def, map_one] at h
  exact ⟨W, ⟨hW, fun g k hk ↦ hK g k hk, fun {l} _ ↦ by rw [hc l, h1, mul_one]⟩, h1⟩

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
    IsUnramifiedWhittakerFunction π ((Units.coeHom ℂ).compAddChar ψ) (fun i ↦ z i)
      (whittakerMap ℓ v).val where
  isWhittakerFunction := isWhittakerFunction_whittakerMap ℓ v
  apply_mul_of_mem g k hk := by rw [whittakerMap_apply_mul_right, hv k hk]
  apply_diagonal_zpow {l} hl := by
    obtain ⟨ϖ, hϖ, hϖπ⟩ := (isUniformizer_iff_exists_irreducible F π).1 hπ
    obtain ⟨x, hx, hψx⟩ := hψ'
    have hq : (0 : ℝ) < Nat.card 𝓀[F] := by exact_mod_cast Nat.card_pos
    let s : ℂˣ := .mk0 ((√(Nat.card 𝓀[F]) : ℝ) : ℂ) (by exact_mod_cast (Real.sqrt_pos.2 hq).ne')
    have h := whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly_shape hϖ hϖπ
      (fun x ↦ hψ x x.property) ⟨⟨x, hx⟩, hψx⟩ ℓ
      (mem_weightSpace_comp_subgroup_subtype_one_iff.2 hv) (s := s)
      (by rw [Units.val_mk0]; exact_mod_cast Real.sq_sqrt hq.le) z hT hl
    rw [h, Units.val_zpow_eq_zpow_val, whittakerMap_apply_apply, map_one, one_apply_eq_self]
    rfl

/-- The Whittaker function `g ↦ ℓ (ρ g v)` of a spherical vector `v` with Satake parameters `z`, for
a Whittaker functional `ℓ` for `ψ⁻¹`, is an unramified Whittaker function for the inverse of `ψ` as
a character with values in `ℂ`. This is the form of the second function in a Rankin–Selberg
integral. -/
theorem isUnramifiedWhittakerFunction_inv_whittakerMap (hπ : IsUniformizer F π) {ψ : AddChar F ℂˣ}
    (hψ : ∀ x ∈ 𝒪[F], ψ x = 1) (hψ' : ∃ x ∈ 𝒪[F], ψ ((π : F)⁻¹ * x) ≠ 1)
    (ℓ : ρ.whittakerFunctionals ψ⁻¹) (hv : ∀ k ∈ integralGL 𝒪[F] F (Fin (n + 1)), ρ k v = v)
    (hT : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL 𝒪[F] F (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v = (((√(Nat.card 𝓀[F]) : ℝ) : ℂ) ^ (j * (n + 1 - j)) *
        (univ.val.map fun i ↦ (z i : ℂ)).esymm j) • v) :
    IsUnramifiedWhittakerFunction π ((Units.coeHom ℂ).compAddChar ψ)⁻¹ (fun i ↦ z i)
      (whittakerMap ℓ v).val := by
  obtain ⟨x, hx, hψx⟩ := hψ'
  convert isUnramifiedWhittakerFunction_whittakerMap hπ (ψ := ψ⁻¹)
    (fun y hy ↦ by rw [AddChar.inv_apply, hψ _ (neg_mem hy)])
    ⟨-x, neg_mem hx, by rwa [AddChar.inv_apply, mul_neg, neg_neg]⟩ ℓ hv hT using 1
  ext y
  simp [AddChar.inv_apply]

end Spherical

end TauCeti
