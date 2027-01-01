/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Analysis.InnerProductSpace.PairingSpace
public import TauCeti.RepresentationTheory.InvariantForm.Hermitian
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Basic
public import TauCeti.RepresentationTheory.Whittaker.Model
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.MvPolynomial.CompleteHomogeneous
import TauCeti.Analysis.RCLike.SesquilinearForm
import TauCeti.Combinatorics.Young.Rect.Basic
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.NumberTheory.LocalField.AddChar.Conductor
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Langlands.SatakeParameter.Unitary
import TauCeti.RepresentationTheory.Smooth.Irreducible
import TauCeti.RepresentationTheory.Whittaker.LocalField
import TauCeti.RepresentationTheory.Whittaker.Spherical
import TauCeti.RepresentationTheory.Whittaker.StableForm
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Complete

/-!
# The Jacquet–Shalika bound for Satake parameters

Let `F` be a nonarchimedean local field with residue field of `q` elements, and `ρ` an irreducible
unitary representation of `GLₙ₊₁(F)` which is generic and unramified, with Satake parameter `t`.
Jacquet and Shalika proved that every eigenvalue `α` of `t` satisfies
`q ^ (-1/2) < |α| < q ^ (1/2)`. Here unitarity means that `ρ` preserves a positive definite
Hermitian form; no completeness is needed.

## The proof

For a representation of `GLₙ₊₂(F)`, let `H` be the inner product on the Whittaker model of
`TauCeti.RepresentationTheory.Whittaker.StableForm`, and `v` the spherical vector. Then
`w ↦ H (v, w)` is a Whittaker functional, so by Shintani's formula its value at `ρ(dₘ) v`, where
`dₘ = diag(ϖ ^ m, 1, …, 1)`, is `q ^ (-m (n + 1) / 2) hₘ(z) H (v, v)`. Here the `zᵢ` are the
eigenvalues of `t` and `hₘ` is the complete homogeneous symmetric polynomial. By the
Cauchy–Schwarz inequality,

`q ^ (-m) |hₘ(z)| ² H (v, v) ≤ q ^ (m n) H (ρ(dₘ) v, ρ(dₘ) v)`,

and the right-hand side is summable over `m`. So `hₘ(z) = o(q ^ (m / 2))`, which forces
`|zᵢ| < q ^ (1/2)` for every `i` (`TauCeti.norm_lt_of_eval_hsymm_isLittleO`). The lower bound
follows, as the eigenvalues of `t` are stable under `α ↦ (conj α)⁻¹`
(`Representation.HasSatakeParameter.isRoot_charpoly_inv_conj`).

The original argument uses the local Rankin–Selberg integral of `ρ` and its conjugate; the sum over
the matrices `dₘ` is the only part of it that is needed.

## Main results

* `Representation.HasSatakeParameter.norm_mem_Ioo_of_isWhittakerGeneric`: the bound.

## References

* H. Jacquet, J. A. Shalika, *On Euler products and the classification of automorphic
  representations I*, Amer. J. Math. 103 (1981), 499–558, Corollary 2.5.
* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 7.
-/

public section

open ComplexConjugate Filter HeckeRing.GLn IsLocalRing Matrix TauCeti Topology ValuativeRel

open scoped ComplexOrder

namespace Representation

variable {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- **Shintani's formula for the matrices `diag(π ^ m, 1, …, 1)`**: a one-row weight gives a
complete homogeneous symmetric polynomial. -/
private theorem whittakerMap_apply_diagonal_mulSingle_pow
    {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} {ψ : AddChar F ℂˣ} {ϖ : 𝒪[F]} {π : Fˣ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap 𝒪[F] F ϖ = π)
    (hψ : ∀ x : 𝒪[F], ψ (algebraMap 𝒪[F] F x) = 1)
    (hψ' : ∃ x : 𝒪[F], ψ ((π : F)⁻¹ * algebraMap 𝒪[F] F x) ≠ 1) (ℓ : ρ.whittakerFunctionals ψ)
    {v : V} (hv : v ∈ weightSpace (ρ.comp (integralGL 𝒪[F] F (Fin (n + 1))).subtype) 1)
    {s : ℂˣ} (hs : (s : ℂ) ^ 2 = Nat.card 𝓀[F]) (z : Fin (n + 1) → ℂˣ)
    (hT : ∀ j ≤ n + 1, ρ.doubleCosetOperator (integralGL 𝒪[F] F (Fin (n + 1)))
      (minusculeDiag π (n + 1) j) v =
        ((s : ℂ) ^ (j * (n + 1 - j)) * (Finset.univ.val.map fun i ↦ (z i : ℂ)).esymm j) • v)
    (m : ℕ) :
    (s : ℂ) ^ (n * m) * ℓ.val (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (π ^ m))) v) =
      MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.hsymm (Fin (n + 1)) ℂ m) * ℓ.val v := by
  set μ := YoungDiagram.rect 1 m
  have hμ : μ.colLen 0 ≤ 1 := by
    rw [YoungDiagram.colLen_rect]
    split_ifs <;> lia
  have hl (i : Fin (n + 1)) :
      (weightOfShape (n + 1) μ).val i = if i = 0 then (m : ℤ) else 0 := by
    rw [weightOfShape_apply, YoungDiagram.rowLen_rect, Nat.cast_ite, Nat.cast_zero]
    exact if_congr (by rw [Nat.lt_one_iff, Fin.val_eq_zero_iff]) rfl rfl
  have hd : (fun i ↦ π ^ (weightOfShape (n + 1) μ).val i) =
      Pi.mulSingle 0 (π ^ m) := by
    funext i
    rw [hl, Pi.mulSingle_apply]
    split_ifs <;> simp
  have h := whittakerMap_apply_diagonal_zpow_eq_diagramSchurPoly_shape hϖ hπ hψ hψ' ℓ hv hs z hT
    (isPolynomial_weightOfShape (n + 1) μ)
  rw [whittakerMap_apply_apply, hd, shape_weightOfShape (by lia),
    diagramSchurPoly_eq_hsymm_of_colLen_le_one hμ, YoungDiagram.card_rect, one_mul] at h
  have hsum : ∑ i : Fin (n + 1), (2 * ((i : ℕ) : ℤ) - n) *
      (weightOfShape (n + 1) μ).val i = -((n * m : ℕ) : ℤ) := by
    simp only [hl]
    simp
  rw [h, hsum, _root_.zpow_neg, zpow_natCast, ← mul_assoc, ← mul_assoc, ← Units.val_pow_eq_pow_val,
    Units.mul_inv, one_mul]

/-- The upper bound for a representation of `GLₙ₊₂(F)` whose form is only invariant under the
matrices `[[a, x], [0, 1]]`, for an additive character of conductor exponent `0`. -/
private theorem norm_lt_sqrt_of_apply_ne_zero
    {ρ : Representation ℂ (GL (Fin (n + 2)) F) V} [ρ.IsSmooth] {ψ : AddChar F Circle}
    {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} {ϖ : 𝒪[F]} {π : Fˣ} (hϖ : Irreducible ϖ)
    (hπ : algebraMap 𝒪[F] F ϖ = π)
    (hψ : ∀ x : 𝒪[F], Circle.toUnits.compAddChar ψ (algebraMap 𝒪[F] F x) = 1)
    (hψ' : ∃ x : 𝒪[F], Circle.toUnits.compAddChar ψ ((π : F)⁻¹ * algebraMap 𝒪[F] F x) ≠ 1)
    (hBs : B.IsPosSemidef)
    (hB : ∀ (a : GL (Fin (n + 1)) F) (x : Fin (n + 1) → F) (v w : V),
      B (ρ (leftCornerGL a x) v) (ρ (leftCornerGL a x) w) = B v w)
    {φ : Module.Dual ℂ V} (hφ : φ ∈ ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (hφB : ∀ v, B v v = 0 → φ v = 0) {v : V} (hφv : φ v ≠ 0)
    (hv : v ∈ weightSpace (ρ.comp (integralGL 𝒪[F] F (Fin (n + 2))).subtype) 1)
    (z : Fin (n + 2) → ℂˣ)
    (hT : ∀ j ≤ n + 2, ρ.doubleCosetOperator (integralGL 𝒪[F] F (Fin (n + 2)))
      (minusculeDiag π (n + 2) j) v = ((√(Nat.card 𝓀[F]) : ℂ) ^ (j * (n + 2 - j)) *
        (Finset.univ.val.map fun i ↦ (z i : ℂ)).esymm j) • v) (i : Fin (n + 2)) :
    ‖(z i : ℂ)‖ < √(Nat.card 𝓀[F]) := by
  have hq : (0 : ℝ) < Nat.card 𝓀[F] := Nat.cast_pos.2 Nat.card_pos
  have hr := Real.sqrt_pos.2 hq
  have hψ1 : ψ ≠ 1 := by
    rintro rfl
    simp at hψ'
  obtain ⟨H, hHs, hHψ, -, hHφ, hsum⟩ := exists_isPosSemidef_mem_whittakerFunctionals_summable
    hψ1 ((isUniformizer_iff_exists_irreducible F π).2 ⟨ϖ, hϖ, hπ⟩) hBs hB
  have hHv : 0 < (H v v).re := by
    have h0 : H v v ≠ 0 := fun h ↦ hφv (hHφ φ hφ hφB v h)
    exact (Complex.pos_iff.1 ((hHs.nonneg v).lt_of_ne' h0)).1
  set s : ℂˣ := Units.mk0 (√(Nat.card 𝓀[F]) : ℂ) (Complex.ofReal_ne_zero.2 hr.ne')
  have hs : (s : ℂ) ^ 2 = Nat.card 𝓀[F] := by
    simp only [s, Units.val_mk0]
    rw [Complex.sq_ofReal_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  set a : ℕ → ℂ := fun m ↦
    MvPolynomial.eval (fun i ↦ (z i : ℂ)) (MvPolynomial.hsymm (Fin (n + 2)) ℂ m)
  refine norm_lt_of_eval_hsymm_isLittleO (z := fun i ↦ (z i : ℂ)) hr ?_ i
  have hlim := (hsum v (mem_weightSpace_comp_subgroup_subtype_one_iff.1
    hv)).tendsto_atTop_zero.div_const (H v v).re
  rw [zero_div] at hlim
  -- the Cauchy–Schwarz inequality bounds `hₘ(z) / q ^ (m / 2)`
  have hle (m : ℕ) : (‖a m‖ / √(Nat.card 𝓀[F]) ^ m) ^ 2 ≤ (Nat.card 𝓀[F] : ℝ) ^ (m * n) *
      (H (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (π ^ m))) v)
        (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (π ^ m))) v)).re / (H v v).re := by
    have hSh := congrArg (‖·‖ ^ 2) <| whittakerMap_apply_diagonal_mulSingle_pow hϖ hπ
      hψ hψ' ⟨H v, hHψ v⟩ hv hs z hT m
    have hCS := H.norm_apply_sq_le_re_apply_self_mul (fun u w ↦ (hHs.isSymm.eq w u).symm)
      (fun u ↦ (Complex.nonneg_iff.1 (hHs.nonneg u)).1) v
      (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (π ^ m))) v)
    have hre : (H v v).re ^ 2 ≤ ‖H v v‖ ^ 2 :=
      pow_le_pow_left₀ hHv.le (Complex.re_le_norm _) 2
    simp only [norm_mul, mul_pow, norm_pow, s, Units.val_mk0, Complex.norm_real,
      Real.norm_of_nonneg hr.le] at hSh
    rw [← pow_mul, mul_comm _ 2, pow_mul, Real.sq_sqrt hq.le] at hSh
    rw [div_pow, ← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt hq.le, div_le_div_iff₀
      (pow_pos hq m) hHv]
    refine le_of_mul_le_mul_right ?_ hHv
    calc ‖a m‖ ^ 2 * (H v v).re * (H v v).re = ‖a m‖ ^ 2 * (H v v).re ^ 2 := by ring
      _ ≤ ‖a m‖ ^ 2 * ‖H v v‖ ^ 2 := by gcongr
      _ ≤ (Nat.card 𝓀[F] : ℝ) ^ ((n + 1) * m) * ((H v v).re *
          (H (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (π ^ m))) v)
            (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle 0 (π ^ m))) v)).re) :=
        hSh.symm.trans_le (mul_le_mul_of_nonneg_left hCS (pow_pos hq _).le)
      _ = _ := by ring
  have hsq : Tendsto (fun m ↦ (‖a m‖ / √(Nat.card 𝓀[F]) ^ m) ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun m ↦ sq_nonneg _) hle hlim
  refine .of_norm_left <| (Asymptotics.isLittleO_iff_tendsto fun m h ↦
    absurd h (pow_ne_zero m hr.ne')).2 ?_
  refine ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hsq).congr fun m ↦ ?_
  exact Real.sqrt_sq (div_nonneg (norm_nonneg _) (pow_pos hr m).le)

/-- A nontrivial continuous additive character has a shift that is trivial on `𝒪` and nontrivial
on `π⁻¹ 𝒪`. -/
private theorem exists_mulShift_eq_one_and_ne_one {ψ : AddChar F Circle} (hψ : Continuous ψ)
    (hψ1 : ψ ≠ 1) {π : Fˣ} (hπ : IsUniformizer F π) :
    ∃ ψ₀ : AddChar F Circle, Continuous ψ₀ ∧ ψ₀ ≠ 1 ∧
      (∀ x : 𝒪[F], Circle.toUnits.compAddChar ψ₀ (algebraMap 𝒪[F] F x) = 1) ∧
        ∃ x : 𝒪[F], Circle.toUnits.compAddChar ψ₀ ((π : F)⁻¹ * algebraMap 𝒪[F] F x) ≠ 1 := by
  obtain ⟨b, hb⟩ := ψ.exists_conductorExponent_mulShift_eq_zero
  have hc : Continuous (ψ.mulShift (b : F)) := AddChar.continuous_mulShift hψ _
  have h1 : ψ.mulShift (b : F) ≠ 1 := (ψ.mulShift_unit_eq_one_iff b.isUnit).not.2 hψ1
  have h0 := AddChar.setOf_eq_one_mem_nhds_zero hc
  refine ⟨ψ.mulShift (b : F), hc, h1, fun x ↦ ?_, ?_⟩
  · rw [MonoidHom.coe_compAddChar, Function.comp_apply, AddChar.eq_one_of_valuation_le h0 h1,
      map_one]
    rw [hb, neg_zero, zpow_zero]
    exact x.property
  · obtain ⟨x, hx, hx1⟩ := AddChar.exists_valuation_le_ne_one h0 h1
    have hπx := (valuation_mul_le_uniformizer_zpow_iff π x _).2 hx
    rw [hb, (isUniformizer_def π).1 hπ, toAdd_ofAdd, neg_zero, zero_sub, neg_add_cancel,
      zpow_zero] at hπx
    refine ⟨⟨π * x, hπx⟩, fun h ↦ hx1 (Circle.ext ?_)⟩
    -- the inclusion `𝒪 → F` is the algebra map by definition
    change Circle.toUnits (ψ.mulShift (b : F) ((π : F)⁻¹ * (π * x))) = 1 at h
    rw [inv_mul_cancel_left₀ π.ne_zero] at h
    exact congrArg Units.val h

/-- The upper bound for a representation of `GLₙ₊₂(F)` and a diagonal Satake parameter. -/
private theorem norm_lt_sqrt_of_isWhittakerGeneric
    {ρ : Representation ℂ (GL (Fin (n + 2)) F) V} [ρ.IsIrreducible] {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    [B.IsPosDef] {ψ : AddChar F Circle} {z : Fin (n + 2) → ℂˣ}
    (hz : ρ.HasSatakeParameter 𝒪[F] (GeneralLinearGroup.diagonal z))
    (hB : ρ.IsInvariantSesqForm B) (hψ1 : ψ ≠ 1)
    (hρ : ρ.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ)) (i : Fin (n + 2)) :
    ‖(z i : ℂ)‖ < √(Nat.card 𝓀[F]) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit 𝒪[F] F
  obtain ⟨v, hv, hv0⟩ := hz.exists_mem_weightSpace_ne_zero
  have : ρ.IsSmooth := IsIrreducible.isSmooth_of_isOpen_stabilizer ‹_› hv0
    (Subgroup.isOpen_mono (mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv)
      (isOpen_integralGL_integer F _))
  have hψ := hρ.continuous
  obtain ⟨ψ₀, hc, h1, hψ₀, hψ₀'⟩ := exists_mulShift_eq_one_and_ne_one hψ hψ1
    ((isUniformizer_iff_exists_irreducible F π).2 ⟨ϖ, hϖ, hπ⟩)
  obtain ⟨φ, hφ, hφ0⟩ := isWhittakerGeneric_iff_exists.1
    ((isWhittakerGeneric_iff_of_continuous ρ hψ hψ1 hc h1).1 hρ)
  have hT (j : ℕ) (hj : j ≤ n + 2) := hz.doubleCosetOperator_minusculeDiag_apply hϖ hπ hj hv
  refine norm_lt_sqrt_of_apply_ne_zero hϖ hπ hψ₀ hψ₀' (B := B) LinearMap.IsPosDef.isPosSemidef
    (fun a x ↦ hB.apply _) hφ (fun w hw ↦ ?_)
    (whittakerFunctionals_apply_ne_zero (ℓ := ⟨φ, hφ⟩) hϖ hπ hψ₀ hψ₀' (by simpa using hφ0) hv0 hv
      fun j hj ↦ ⟨_, hT j hj⟩) hv z hT i
  rw [not_imp_not.1 LinearMap.IsPosDef.apply_self_ne_zero hw, map_zero]

/-- **The Jacquet–Shalika bound for the Satake parameters.** Let `ρ` be an irreducible
representation of `GLₙ₊₁(F)` that is generic for a nontrivial additive character and unitary, in the
sense that it preserves the positive definite Hermitian form `B`. If `t` is a Satake parameter of
`ρ`, then every eigenvalue `α` of `t` satisfies `q ^ (-1/2) < |α| < q ^ (1/2)`, where `q` is the
number of elements of the residue field. -/
theorem HasSatakeParameter.norm_mem_Ioo_of_isWhittakerGeneric
    {ρ : Representation ℂ (GL (Fin (n + 1)) F) V} [ρ.IsIrreducible] {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}
    [B.IsPosDef] {ψ : AddChar F Circle} {t : GL (Fin (n + 1)) ℂ} {α : ℂ}
    (ht : ρ.HasSatakeParameter 𝒪[F] t) (hB : ρ.IsInvariantSesqForm B) (hψ1 : ψ ≠ 1)
    (hρ : ρ.IsWhittakerGeneric (Circle.toUnits.compAddChar ψ))
    (hα : t.val.charpoly.IsRoot α) :
    ‖α‖ ∈ Set.Ioo (√(Nat.card 𝓀[F]))⁻¹ √(Nat.card 𝓀[F]) := by
  have hr : (1 : ℝ) < √(Nat.card 𝓀[F]) := Real.lt_sqrt_of_sq_lt (by
    simpa using one_lt_natCard_residueField (K := F) (R := ℝ))
  have hsymm {β : ℂ} (hβ : t.val.charpoly.IsRoot β) : t.val.charpoly.IsRoot (conj β)⁻¹ :=
    ht.isRoot_charpoly_inv_conj hB (fun v ↦ by
      contrapose!
      exact LinearMap.IsPosDef.apply_self_ne_zero) hβ
  obtain ⟨z, hz, hzt⟩ := ht.exists_diagonal
  have hroot {β : ℂ} (hβ : t.val.charpoly.IsRoot β) : ∃ i, β = z i := by
    rw [hzt, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hβ
    obtain ⟨i, -, hi⟩ := hβ
    exact ⟨i, by simpa [sub_eq_zero] using hi⟩
  have hα0 : 0 < ‖α‖ := by
    obtain ⟨i, rfl⟩ := hroot hα
    exact norm_pos_iff.2 (z i).ne_zero
  -- by symmetry, the upper bound suffices
  suffices h : ∀ i, ‖(z i : ℂ)‖ < √(Nat.card 𝓀[F]) by
    obtain ⟨i, hi⟩ := hroot hα
    obtain ⟨k, hk⟩ := hroot (hsymm hα)
    have hk' := h k
    rw [← hk, norm_inv, RCLike.norm_conj] at hk'
    exact ⟨inv_lt_of_inv_lt₀ hα0 hk', hi ▸ h i⟩
  cases n with
  | zero =>
    intro i
    obtain ⟨k, hk⟩ := hroot (hsymm (β := z i) (by
      rw [hzt, Polynomial.IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
      simp))
    obtain rfl : i = k := Subsingleton.elim (α := Fin 1) i k
    have h1 : ‖(z i : ℂ)‖ * ‖(z i : ℂ)‖ = 1 := by
      have h := congrArg (‖·‖) hk
      rw [norm_inv, RCLike.norm_conj] at h
      nth_rw 1 [← h]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.2 (z i).ne_zero)
    nlinarith [norm_nonneg (z i : ℂ)]
  | succ n => exact norm_lt_sqrt_of_isWhittakerGeneric hz hB hψ1 hρ

end Representation
