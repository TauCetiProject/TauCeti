/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.GL2Coefficient.Basis
public import TauCeti.RepresentationTheory.GL2.Classification.Isomorphism
public import TauCeti.RepresentationTheory.GL2.CompactWeight.Rational
import TauCeti.Data.ZMod.IntUnitsPower
import TauCeti.RepresentationTheory.ClassicalGroups.GL2Coefficient.Differential

/-!
# The finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules as twisted symmetric powers

For integers `a ≥ b` and `s : ℂ`, the representation `V_(a,b) ⊗ |det|^s` of `GL₂(ℝ)`, with
`V_(a,b) = Sym^{a-b}(Std) ⊗ det^b` (`TauCeti.gl2CoefficientRep`), has the `(𝔤𝔩₂(ℂ), O(2))`-module
`TauCeti.IsRationalRep.gkModule`. This file identifies it with the irreducible finite-dimensional
module `TauCeti.gl2FiniteGKModule n δ μ` in compact weights, for

`n = a - b`, `δ = a mod 2`, `μ = a + b + 2s`.

Every triple `(n, δ, μ)` arises, so the irreducible finite-dimensional compatible
`(𝔤𝔩₂(ℂ), O(2))`-modules are, up to isomorphism, the symmetric powers of the standard
representation twisted by `det^b` and `|det|^s`.

## The isomorphism

Let `u = (1, i)` and `w = (1, -i)` be the columns of the Cayley matrix `C`, the eigenvectors of the
rotations, and `n = a - b`. The vectors `(-1)^i u^i w^{n-i} ⊗ 1`, up to the common scalar
`det(C)^b`, are the images under `C` of the signed monomials `(-1)^i x^i y^{n-i} ⊗ 1`. They form the
basis `TauCeti.gl2CoefficientCompactBasis a b`, of compact weights `2i - n`. The raising operator
satisfies `X_c w = u` and `X_c u = 0`, and the reflection `A = diag(1, -1)` exchanges `u` and `w`
and has determinant `-1`. So they satisfy the relations of the weight vectors `v_{2i-n}`, with the
sign `(-1)^{n+b} = (-1)^a` for `A`. The sign `δ` is thus the parity of the highest weight `a`, and
not that of the exponent `b` of the determinant.

## Main definitions

* `TauCeti.gl2CoefficientGKModule a b s`: the `(𝔤𝔩₂(ℂ), O(2))`-module of `V_(a,b) ⊗ |det|^s`, on
  the space `TauCeti.GL2CoefficientGKSpace a b s`.
* `TauCeti.gl2CoefficientCompactBasis a b`: the basis of compact weight vectors of `V_(a,b)`.

## Main results

* `TauCeti.exists_bijective_gl2FiniteGKModuleHom_gl2CoefficientGKModule`: the isomorphism from
  `TauCeti.gl2FiniteGKModule (a - b) a (a + b + 2s)` to the `(𝔤𝔩₂(ℂ), O(2))`-module of
  `V_(a,b) ⊗ |det|^s`, mapping the weight vectors to this basis.
* `TauCeti.exists_bijective_gl2CoefficientGKModuleHom_iff`: the modules of `V_(a,b) ⊗ |det|^s`
  and `V_(a',b') ⊗ |det|^s'` are isomorphic exactly when `a - b = a' - b'`, `a ≡ a' mod 2` and
  `a + b + 2s = a' + b' + 2s'`.
* `TauCeti.GKModule.IsIrreducible.exists_bijective_gl2CoefficientGKModuleHom`,
  `TauCeti.GKModule.IsCompatible.exists_bijective_gl2CoefficientGKModuleHom`: every irreducible
  finite-dimensional compatible `(𝔤𝔩₂(ℂ), O(2))`-module is that of some `V_(a,b) ⊗ |det|^s`.

## References

* A. W. Knapp, *Local Langlands correspondence: the Archimedean case*, in *Motives*, Proc. Sympos.
  Pure Math. 55, part 2, Amer. Math. Soc., 1994, pp. 393–410, §2, pp. 398–400.
-/

public section

noncomputable section

open Complex Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open CompactWeightModule GKModule

variable {a b : ℤ}

variable (a b) in
/-- The carrier of `TauCeti.gl2CoefficientGKModule a b s`, a copy of that of `V_(a,b)`. -/
abbrev GL2CoefficientGKSpace (s : ℂ) : Type :=
  IsRationalRep.GKSpace (W := GL2CoefficientSpace ℂ a b) (isRationalRep_gl2CoefficientRep a b) s

variable (a b) in
/-- The `(𝔤𝔩₂(ℂ), O(2))`-module of the representation `V_(a,b) ⊗ |det|^s` of `GL₂(ℝ)`, where
`V_(a,b) = Sym^{a-b}(Std) ⊗ det^b` for integers `a ≥ b`. -/
abbrev gl2CoefficientGKModule (s : ℂ) :
    GKModule (orthogonalAd (Fin 2)) (GL2CoefficientGKSpace a b s) :=
  (isRationalRep_gl2CoefficientRep a b).gkModule s

/-! ### The basis of compact weight vectors -/

variable (a b) in
/-- **The basis of compact weight vectors of `V_(a,b)`**: the vector `i` is the image under the
Cayley matrix `C` of the signed monomial `(-1)^i x^i y^{a-b-i} ⊗ 1`. -/
def gl2CoefficientCompactBasis :
    Basis (Fin ((a - b).toNat + 1)) ℂ (GL2CoefficientSpace ℂ a b) :=
  ((gl2CoefficientBasis ℂ a b).map
    (LinearEquiv.ofBijective _ ((gl2CoefficientRep ℂ a b).apply_bijective gl2Cayley))).unitsSMul
      fun i ↦ (-1) ^ (i : ℕ)

/-- The vector `i` of the basis of compact weight vectors of `V_(a,b)` is the image under the Cayley
matrix `C` of `(-1)^i x^i y^{a-b-i} ⊗ 1`. -/
theorem gl2CoefficientCompactBasis_apply (i : Fin ((a - b).toNat + 1)) :
    gl2CoefficientCompactBasis a b i =
      (-1 : ℂ) ^ (i : ℕ) • gl2CoefficientRep ℂ a b gl2Cayley (gl2CoefficientBasis ℂ a b i) := by
  simp [gl2CoefficientCompactBasis, Basis.unitsSMul_apply, Units.smul_def]

/-- The vector `i` of the basis `TauCeti.gl2CoefficientCompactBasis a b` has compact weight
`2i - (a - b)`. -/
theorem gl2CoefficientCompactBasis_mem_compactWeightSpace (hab : b ≤ a)
    (i : Fin ((a - b).toNat + 1)) :
    gl2CoefficientCompactBasis a b i ∈
      compactWeightSpace (W := GL2CoefficientSpace ℂ a b) (gl2CoefficientRep ℂ a b)
        (2 * i - (a - b)) := by
  rw [gl2CoefficientCompactBasis_apply]
  have h := map_weightSpace_le_compactWeightSpace (W := GL2CoefficientSpace ℂ a b)
    (gl2CoefficientRep ℂ a b) _
    (Submodule.mem_map_of_mem (gl2CoefficientBasis_mem_weightSpace (k := ℂ) hab i))
  refine Submodule.smul_mem _ _ ?_
  convert h using 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring_nf

/-- **The raising operator on the compact weight vectors of `V_(a,b)`**: `X_c` sends the vector `i`
to `i - (a - b)` times the vector `i + 1`. At `i = a - b` the coefficient vanishes. -/
theorem differential_compactCartanX_gl2CoefficientCompactBasis
    (h : IsRationalRep (gl2CoefficientRep ℂ a b)) (i : Fin ((a - b).toNat + 1)) :
    h.differential compactCartanX (gl2CoefficientCompactBasis a b i) =
      (((i : ℕ) : ℂ) - (a - b).toNat) • gl2CoefficientCompactBasis a b (i + 1) := by
  have hX : (gl2Cayley : Matrix (Fin 2) (Fin 2) ℂ) * single 0 1 1 *
      ((gl2Cayley⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) = compactCartanX := by
    rw [coe_units_inv, coe_gl2Cayley, compactCayley_conj_single_zero_one]
  -- The Cayley matrix conjugates `E₁₂` to `X_c`.
  have hconj (v : GL2CoefficientSpace ℂ a b) :
      h.differential compactCartanX (gl2CoefficientRep ℂ a b gl2Cayley v) =
        gl2CoefficientRep ℂ a b gl2Cayley (h.differential (single 0 1 1) v) := by
    rw [← hX, ← h.apply_differential_apply]
  simp only [gl2CoefficientCompactBasis_apply, map_smul, hconj,
    differential_single_zero_one_gl2CoefficientBasis, smul_smul]
  congr 1
  rw [Nat.cast_sub i.is_le]
  rcases i.is_le.eq_or_lt with hi | hi
  · simp [hi]
  · rw [Fin.val_add_one_of_lt (Fin.lt_def.2 hi)]
    ring

/-- **The reflection on the compact weight vectors of `V_(a,b)`**: `A = diag(1, -1)` sends the
vector `i` to `(-1)^a` times the vector `a - b - i`. -/
theorem gl2CoefficientRep_orthogonalDiagonalReflection_gl2CoefficientCompactBasis (hab : b ≤ a)
    (i : Fin ((a - b).toNat + 1)) :
    gl2CoefficientRep ℂ a b
        (Unitary.toUnits (orthogonalComplexMatrix (orthogonalDiagonalReflection ℝ 1)))
        (gl2CoefficientCompactBasis a b i) =
      (-1 : ℂ) ^ a • gl2CoefficientCompactBasis a b i.rev := by
  have hsign : (-1 : ℂ) ^ (i : ℕ) * (-1) ^ b = (-1) ^ a * (-1) ^ (i.rev : ℕ) := by
    have hne : (-1 : ℂ) ≠ 0 := by norm_num
    have hi := i.is_le
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hne, ← zpow_add₀ hne, Fin.val_rev,
      neg_one_zpow_eq_ite, neg_one_zpow_eq_ite]
    congr 1
    simp only [Int.even_iff, eq_iff_iff]
    omega
  -- The Cayley matrix conjugates the reflection to the permutation matrix.
  have hconj (v : GL2CoefficientSpace ℂ a b) : gl2CoefficientRep ℂ a b
      (Unitary.toUnits (orthogonalComplexMatrix (orthogonalDiagonalReflection ℝ 1)))
        (gl2CoefficientRep ℂ a b gl2Cayley v) =
      gl2CoefficientRep ℂ a b gl2Cayley
        (gl2CoefficientRep ℂ a b (permutationGL (Equiv.swap 0 1)) v) := by
    simp only [← mul_apply_eq_comp, ← map_mul,
      toUnits_orthogonalComplexMatrix_orthogonalDiagonalReflection_mul_gl2Cayley]
  simp only [gl2CoefficientCompactBasis_apply, map_smul, hconj,
    gl2CoefficientRep_permutationGL_swap_apply_basis, smul_smul, ← hsign]
  simp

/-! ### The isomorphism -/

/-- The compact weight vectors of `V_(a,b)`, as a family indexed by the weights. Only the values at
the weights `2i - (a - b)` matter. -/
private def compactFamily (a b : ℤ) (ℓ : ℤ) : GL2CoefficientSpace ℂ a b :=
  gl2CoefficientCompactBasis a b (Fin.ofNat _ ((ℓ + (a - b).toNat) / 2).toNat)

private theorem compactFamily_of_eq {ℓ : ℤ} (i : Fin ((a - b).toNat + 1))
    (hℓ : ℓ = 2 * i - (a - b).toNat) :
    compactFamily a b ℓ = gl2CoefficientCompactBasis a b i := by
  have h : ((ℓ + (a - b).toNat) / 2).toNat = i := by omega
  rw [compactFamily, h, Fin.ofNat_val_eq_self]

/-- The compact weight vectors of `V_(a,b)` satisfy the relations of the weight vectors of
`TauCeti.gl2FiniteGKModule (a - b) a (a + b + 2s)`. -/
private theorem isWeightFamily_compactFamily (hab : b ≤ a) (s : ℂ) :
    IsWeightFamily (gl2CoefficientGKModule a b s)
      (gl2FiniteWeights (a - b).toNat) (a : ZMod 2) (-((a - b).toNat : ℂ))
      fun ℓ ↦ ((isRationalRep_gl2CoefficientRep a b).gkSpaceEquiv s).symm
        (compactFamily a b ℓ) where
  mem {ℓ} hℓ := by
    obtain ⟨i, hi⟩ := mem_gl2FiniteWeights_iff_exists_fin.1 hℓ
    rw [IsRationalRep.compactWeightSpace_gkModule, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, compactFamily_of_eq i hi, hi, Int.toNat_sub_of_le hab]
    exact gl2CoefficientCompactBasis_mem_compactWeightSpace hab i
  raise {ℓ} hℓ := by
    obtain ⟨i, hi⟩ := mem_gl2FiniteWeights_iff_exists_fin.1 hℓ
    have htr : compactCartanX.trace = 0 := by
      rw [compactCartanX_def, trace_fin_two_of]
      ring
    have hc : (-((a - b).toNat : ℂ) + ℓ) / 2 = ((i : ℕ) : ℂ) - (a - b).toNat := by
      rw [hi]
      push_cast
      ring
    refine ((isRationalRep_gl2CoefficientRep a b).gkSpaceEquiv s).injective ?_
    rw [IsRationalRep.gkSpaceEquiv_lie, htr, mul_zero, zero_smul, add_zero, map_smul,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, compactFamily_of_eq i hi,
      differential_compactCartanX_gl2CoefficientCompactBasis, hc]
    rcases i.is_le.eq_or_lt with hn | hn
    · simp [hn]
    · rw [compactFamily_of_eq (i + 1)]
      rw [Fin.val_add_one_of_lt (Fin.lt_def.2 hn)]
      push_cast
      omega
  reflect {ℓ} hℓ := by
    obtain ⟨i, hi⟩ := mem_gl2FiniteWeights_iff_exists_fin.1 hℓ
    have hsign : (-1 : ℂ) ^ (a : ZMod 2).val = (-1) ^ a := by
      rw [← Int.cast_negOnePow, ← uzpow_intCast_eq_negOnePow, coe_neg_one_uzpow]
      simp
    have hrev : -ℓ = 2 * (i.rev : ℕ) - (a - b).toNat := by
      have := i.is_le
      rw [Fin.val_rev]
      omega
    refine ((isRationalRep_gl2CoefficientRep a b).gkSpaceEquiv s).injective ?_
    rw [IsRationalRep.gkSpaceEquiv_gkModule_ρ_apply, map_smul, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, compactFamily_of_eq i hi, compactFamily_of_eq i.rev hrev,
      gl2CoefficientRep_orthogonalDiagonalReflection_gl2CoefficientCompactBasis hab,
      hsign]

/-- **The finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules are twisted symmetric powers**: for integers
`a ≥ b`, the `(𝔤𝔩₂(ℂ), O(2))`-module of `V_(a,b) ⊗ |det|^s`, `V_(a,b) = Sym^{a-b}(Std) ⊗ det^b`, is
isomorphic to `TauCeti.gl2FiniteGKModule n δ μ` with `n = a - b`, `δ = a mod 2` and
`μ = a + b + 2s`. The isomorphism maps the weight vector `v_{2i-n}` to the vector `i` of the basis
`TauCeti.gl2CoefficientCompactBasis a b`. -/
theorem exists_bijective_gl2FiniteGKModuleHom_gl2CoefficientGKModule (hab : b ≤ a) (s : ℂ) :
    ∃ φ : Hom (gl2FiniteGKModule (a - b).toNat (a : ZMod 2) (a + b + 2 * s))
        (gl2CoefficientGKModule a b s),
      Function.Bijective φ ∧ ∀ i : Fin ((a - b).toNat + 1),
        φ ⟨weightVector _ _ (2 * i - (a - b).toNat), weightVector_mem_gl2FiniteModule
          (mem_gl2FiniteWeights_iff_exists_fin.2 ⟨i, rfl⟩)⟩ =
            ((isRationalRep_gl2CoefficientRep a b).gkSpaceEquiv s).symm
              (gl2CoefficientCompactBasis a b i) := by
  let h := isRationalRep_gl2CoefficientRep a b
  have hone (v : GL2CoefficientGKSpace a b s) : ⁅(1 : Matrix (Fin 2) (Fin 2) ℂ), v⁆ =
      ((a : ℂ) + b + 2 * s) • v := (h.gkSpaceEquiv s).injective <| by
    rw [IsRationalRep.gkSpaceEquiv_lie, differential_one_gl2CoefficientRep hab, map_smul, trace_one,
      Fintype.card_fin, ← add_smul]
    congr 1
    push_cast
    ring
  obtain ⟨φ, hφ⟩ := exists_hom_of_isWeightFamily
    (P := gl2FiniteGKModule (a - b).toNat (a : ZMod 2) (a + b + 2 * s))
    (fun _ hx ↦ mem_gl2FiniteModule_iff.1 hx) gl2FiniteGKModule_ρ_apply_coe
    (h.isCompatible_gkModule s).hasCompactWeights (isWeightFamily_compactFamily hab s)
    (fun _ ↦ neg_mem_gl2FiniteWeights_iff) gl2FiniteWeights_raise hone
  have happly (i : Fin ((a - b).toNat + 1)) :
      φ ⟨weightVector _ _ (2 * i - (a - b).toNat), weightVector_mem_gl2FiniteModule
        (mem_gl2FiniteWeights_iff_exists_fin.2 ⟨i, rfl⟩)⟩ =
          (h.gkSpaceEquiv s).symm (gl2CoefficientCompactBasis a b i) := by
    rw [hφ, constr_weightVector, compactFamily_of_eq i rfl]
  refine ⟨φ, ?_, happly⟩
  let B : Basis (Fin ((a - b).toNat + 1)) ℂ (GL2CoefficientGKSpace a b s) :=
    (gl2CoefficientCompactBasis a b).map
      (IsRationalRep.gkSpaceEquiv (W := GL2CoefficientSpace ℂ a b) h s).symm
  have hsurj : Function.Surjective φ.toLieModuleHom.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← B.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (happly i).trans (Basis.map_apply _ _ _).symm⟩
  have hdim : finrank ℂ (gl2FiniteModule (a - b).toNat ((a : ℂ) + b + 2 * s)) =
      finrank ℂ (GL2CoefficientGKSpace a b s) := by
    rw [finrank_gl2FiniteModule, finrank_eq_card_basis B, Fintype.card_fin]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩

/-! ### Parameters and classification -/

/-- **Isomorphisms between the twisted symmetric powers**: for `a ≥ b` and `a' ≥ b'`, the
`(𝔤𝔩₂(ℂ), O(2))`-modules of `V_(a,b) ⊗ |det|^s` and `V_(a',b') ⊗ |det|^s'` are isomorphic exactly
when `a - b = a' - b'`, `a ≡ a' mod 2` and `a + b + 2s = a' + b' + 2s'`. -/
theorem exists_bijective_gl2CoefficientGKModuleHom_iff {a' b' : ℤ} (hab : b ≤ a)
    (hab' : b' ≤ a') {s s' : ℂ} :
    (∃ φ : Hom (gl2CoefficientGKModule a b s)
      (gl2CoefficientGKModule a' b' s'), Function.Bijective φ) ↔
      a - b = a' - b' ∧ (a : ZMod 2) = a' ∧ (a : ℂ) + b + 2 * s = a' + b' + 2 * s' := by
  obtain ⟨φ, hφ, -⟩ := exists_bijective_gl2FiniteGKModuleHom_gl2CoefficientGKModule hab s
  obtain ⟨φ', hφ', -⟩ := exists_bijective_gl2FiniteGKModuleHom_gl2CoefficientGKModule hab' s'
  have hn : (a - b).toNat = (a' - b').toNat ↔ a - b = a' - b' := by omega
  rw [← hn, ← exists_bijective_gl2FiniteGKModuleHom_iff]
  constructor
  · rintro ⟨ψ, hψ⟩
    exact ⟨((φ'.inverse hφ').comp ψ).comp φ, by
      simpa using ((φ'.inverse_bijective hφ').comp hψ).comp hφ⟩
  · rintro ⟨ψ, hψ⟩
    exact ⟨(φ'.comp ψ).comp (φ.inverse hφ), by
      simpa using (hφ'.comp hψ).comp (φ.inverse_bijective hφ)⟩

namespace GKModule

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix (Fin 2) (Fin 2) ℂ) V]
  [LieModule ℂ (Matrix (Fin 2) (Fin 2) ℂ) V] [FiniteDimensional ℂ V]
  {M : GKModule (orthogonalAd (Fin 2)) V}

/-- **The irreducible finite-dimensional `(𝔤𝔩₂(ℂ), O(2))`-modules** with compact weights are the
modules of the twisted symmetric powers `V_(a,b) ⊗ |det|^s`, `a ≥ b`. The parameters are determined
up to the relation of `TauCeti.exists_bijective_gl2CoefficientGKModuleHom_iff`. -/
theorem IsIrreducible.exists_bijective_gl2CoefficientGKModuleHom (hM : M.IsIrreducible)
    (h : M.HasCompactWeights) :
    ∃ (a b : ℤ) (_ : b ≤ a) (s : ℂ),
      ∃ φ : Hom (gl2CoefficientGKModule a b s) M, Function.Bijective φ := by
  obtain ⟨n, δ, μ, ψ, hψ⟩ := hM.exists_bijective_gl2FiniteGKModuleHom h
  -- The triple `(n, δ, μ)` is that of `a = 2n + δ`, `b = n + δ` and `s = (μ - a - b) / 2`.
  obtain ⟨a, b, hab, rfl, rfl⟩ : ∃ a b : ℤ, b ≤ a ∧ (a - b).toNat = n ∧ (a : ZMod 2) = δ := by
    have h2 : (2 : ZMod 2) = 0 := by decide
    exact ⟨2 * n + δ.val, n + δ.val, by omega, by omega, by simp [h2]⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, (a : ℂ) + b + 2 * s = μ := ⟨(μ - a - b) / 2, by ring⟩
  obtain ⟨φ, hφ, -⟩ := exists_bijective_gl2FiniteGKModuleHom_gl2CoefficientGKModule hab s
  exact ⟨a, b, hab, s, ψ.comp (φ.inverse hφ), by
    simpa using hψ.comp (φ.inverse_bijective hφ)⟩

open scoped Matrix.Norms.Operator in
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
  Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar in
/-- **The irreducible finite-dimensional compatible `(𝔤𝔩₂(ℂ), O(2))`-modules** are the modules of
the twisted symmetric powers `V_(a,b) ⊗ |det|^s`, `a ≥ b`. -/
theorem IsCompatible.exists_bijective_gl2CoefficientGKModuleHom
    (hcomp : M.IsCompatible (orthogonalLieInclusion (Fin 2))) (hM : M.IsIrreducible) :
    ∃ (a b : ℤ) (_ : b ≤ a) (s : ℂ),
      ∃ φ : Hom (gl2CoefficientGKModule a b s) M, Function.Bijective φ :=
  hM.exists_bijective_gl2CoefficientGKModuleHom hcomp.hasCompactWeights

end GKModule

end TauCeti
