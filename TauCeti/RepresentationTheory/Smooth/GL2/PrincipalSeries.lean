/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.NumberTheory.LocalField.QuasiCharacter
public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized.GeneralLinear
import Mathlib.Topology.Algebra.Group.Matrix
import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.LocalField
import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized.GL2
import TauCeti.RepresentationTheory.Smooth.GL2.BorelFunctional
import TauCeti.RepresentationTheory.Smooth.Dual.Annihilator
import TauCeti.RepresentationTheory.Smooth.Dual.Induction.GeneralLinear
import TauCeti.RepresentationTheory.Smooth.Dual.Twist
import TauCeti.RepresentationTheory.Smooth.Induction.Admissible
import TauCeti.RepresentationTheory.Simple.Basic
import TauCeti.RepresentationTheory.Subrepresentation.Eigenvector

/-!
# Irreducibility of the principal series of `GL₂` over a local field

Let `F` be a nonarchimedean local field with residue field of order `q`, of any characteristic, and
`r` a complex number with `r² = q`. A smooth character `χ` of the diagonal matrices of `GL₂(F)` has
the form `diag(a, d) ↦ χ₁(a) χ₂(d)`. The normalized parabolic induction of `χ` from the upper
triangular matrices is the principal series representation `I(χ₁, χ₂)`. This file proves that it is
irreducible exactly when `χ₁ / χ₂` is neither `|·|` nor `|·|⁻¹`.

The characters `χ₁` and `χ₂` enter the statements through the hypothesis
`χ (!![a, 0; 0, d]) = χ₁ a * χ₂ d`. It holds for the restriction of the character
`TauCeti.GL2Borel.linearChar χ₁ χ₂` of the upper triangular matrices.

Evaluation at `1` is a linear form on `I(χ₁, χ₂)` on which the upper triangular matrices act by the
character `η₁ ⊗ η₂`, for `η₁ = χ₁ |·|^{1/2}` and `η₂ = χ₂ |·|^{-1/2}`. Here `|·|^{1/2}` is the
character `x ↦ r ^ (-v(x))`. So the irreducibility is a case of
`Representation.isIrreducible_of_borelFunctional`. If `χ₁ / χ₂ = |·|⁻¹`, then `η₁ = η₂`, and the
function `η₁ ∘ det` spans a stable line. This is not the whole space, because the Jacquet module of
`I(χ₁, χ₂)` has dimension two. The case `χ₁ / χ₂ = |·|` follows, since the smooth dual of
`I(χ₁, χ₂)` is `I(χ₁⁻¹, χ₂⁻¹)`.

The field `F` is in the lowest universe, because the line of a complex character lies there.

## Main results

* `TauCeti.SmoothRep.isIrreducible_normalizedParabolicIndGL_fin_two_iff`: the criterion for the
  irreducibility of `I(χ₁, χ₂)`.
* `TauCeti.SmoothRep.isIrreducible_normalizedParabolicIndGL_fin_two_of_norm_eq`: `I(χ₁, χ₂)` is
  irreducible if `|χ₁| = |χ₂|`, for instance for `χ₁ = χ₂`, for unitary characters and if `χ₁ / χ₂`
  has finite order.
* `TauCeti.SmoothRep.normalizedParabolicIndGL_fin_two_ρ_scalar_apply`: the central character of
  `I(χ₁, χ₂)` is `χ₁ χ₂`.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.
-/

public section

open CategoryTheory Matrix Representation ValuativeRel

namespace TauCeti.SmoothRep

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {χ : leviSubgroup (id : Fin 2 → Fin 2) F →* ℂˣ} {χ₁ χ₂ : Fˣ →* ℂˣ} {r : ℂˣ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The value of `χ` at the diagonal part of an upper triangular matrix. -/
private theorem apply_leviProjection_mk
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    (a d : Fˣ) (b : F) (hp : GL2Borel.mk a d b ∈ blockTriangularGroup F (id : Fin 2 → Fin 2)) :
    χ (leviProjection id F ⟨_, hp⟩) = χ₁ a * χ₂ d := by
  have ht : (leviProjection id F ⟨_, hp⟩ : GL (Fin 2) F) = GL2Borel.mk a d 0 := by
    ext i j
    rw [coe_leviProjection]
    fin_cases i <;> fin_cases j <;> simp
  rw [← h a d (ht ▸ (leviProjection id F ⟨_, hp⟩).property)]
  exact congrArg χ (Subtype.ext ht)

/-- The vectors of `I(χ₁, χ₂)` as functions on `GL₂(F)` with values in `ℂ`. -/
private def toFun (hχ : IsSmoothCharacter χ) (r : ℂˣ) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj →ₗ[ℂ]
      GL (Fin 2) F → ℂ where
  toFun f := f.val.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (hχ : IsSmoothCharacter χ)

/-- A vector of `I(χ₁, χ₂)` is determined by its function. -/
private theorem toFun_injective : Function.Injective (toFun hχ r) :=
  fun _ _ h ↦ indFunctor_obj_ext (congrFun h)

/-- The group acts by right translation. -/
private theorem toFun_ρ_apply
    (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj)
    (g x : GL (Fin 2) F) :
    toFun hχ r (((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ g f) x =
      toFun hχ r f (x * g) :=
  indFunctor_obj_ρ_apply_val_val _ g f x

/-- The square root of the modulus character is `!![a, b; 0, d] ↦ |a|^{1/2} |d|^{-1/2}`. -/
private theorem blockModulusChar_mk (a d : Fˣ) (b : F)
    (hp : GL2Borel.mk a d b ∈ blockTriangularGroup F (id : Fin 2 → Fin 2)) :
    blockModulusChar F id r ⟨_, hp⟩ =
      unramifiedCharacter F r⁻¹ a * (unramifiedCharacter F r⁻¹ d)⁻¹ := by
  refine (Units.blockModulusChar_id r ⟨_, GL2Borel.mk_mem a d b⟩).trans ?_
  have hm : (UpperTriangularGroup.diag ⟨_, GL2Borel.mk_mem a d b⟩ : Fin 2 → Fˣ) = ![a, d] := by
    ext i; fin_cases i <;> simp
  simp [hm, borelModulusChar_apply, Finset.prod_filter, Fintype.prod_prod_type, zpowersHom_apply]

/-- The covariance of the functions in `I(χ₁, χ₂)` under the upper triangular matrices. -/
private theorem toFun_mk_mul
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj)
    (a d : Fˣ) (b : F) (g : GL (Fin 2) F) :
    toFun hχ r f (GL2Borel.mk a d b * g) =
      (χ₁ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ)) a *
        (χ₂ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ)⁻¹) d * toFun hχ r f g := by
  have hp := upperTriangularGroup_le_blockTriangularGroup (monotone_id (α := Fin 2))
    (GL2Borel.mk_mem a d b)
  refine (normalizedParabolicIndGL_obj_apply_mul.{0, 0, 0, 0} r _ f ⟨_, hp⟩ g).trans ?_
  refine (congrArg (_ • ·) (ofLinearCharacter_apply _ _ _)).trans ?_
  -- The twists and restrictions keep the line `ℂ`, and a unit of `ℂ` acts by multiplication.
  change (blockModulusChar F id r ⟨_, hp⟩ : ℂ) *
    ((χ (leviProjection id F ⟨_, hp⟩) : ℂ) * toFun hχ r f g) = _
  rw [apply_leviProjection_mk h, blockModulusChar_mk]
  simp only [mul_apply, inv_apply, Units.val_mul]
  -- The coercion to a monoid homomorphism does not change the values of a character.
  change _ = (χ₁ a : ℂ) * (unramifiedCharacter F r⁻¹ a : ℂˣ) *
    (χ₂ d * ((unramifiedCharacter F r⁻¹ d)⁻¹ : ℂˣ)) * _
  ring

/-- The criterion for the irreducibility of a space of functions on `GL₂(F)` with the covariance of
`I(χ₁, χ₂)`, for a square root `μ` of `|·|`. -/
private theorem isIrreducible_of_model {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {ρ : Representation ℂ (GL (Fin 2) F) V} [IsSmooth ρ] {μ : Fˣ →* ℂˣ}
    (hμ : μ ^ 2 = normalizedAbsCpowCharacter F 1) (Φ : V →ₗ[ℂ] GL (Fin 2) F → ℂ)
    (hΦ : Function.Injective Φ) (hρ : ∀ v g x, Φ (ρ g v) x = Φ v (x * g))
    (hΦm : ∀ v a d b g, Φ v (GL2Borel.mk a d b * g) = (χ₁ * μ) a * (χ₂ * μ⁻¹) d * Φ v g)
    (h₁ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ))
    (h₂ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) : ρ.IsIrreducible := by
  refine isIrreducible_of_borelFunctional (l := LinearMap.proj 1 ∘ₗ Φ) (η₁ := χ₁ * μ)
    (η₂ := χ₂ * μ⁻¹) (fun a d b v ↦ ?_) (fun v hv ↦ hΦ (funext fun g ↦ ?_)) (fun he ↦ h₂ ?_) ?_
  · simpa [hρ] using hΦm v a d b 1
  · simpa [hρ] using hv g
  · rw [← hμ]
    refine MonoidHom.ext fun x ↦ ?_
    have := DFunLike.congr_fun he x
    simp only [mul_apply, inv_apply] at this
    rw [div_apply, inv_apply, pow_apply, div_eq_iff_eq_mul, sq, mul_inv, mul_comm, ← mul_assoc,
      ← this, mul_inv_cancel_right]
  · rw [← hμ] at h₁ ⊢
    refine fun he ↦ h₁ (div_eq_iff_eq_mul'.2 (mul_right_cancel (b := μ) (he.trans ?_)))
    refine MonoidHom.ext fun x ↦ ?_
    simp only [mul_apply, inv_apply, pow_apply]
    group

/-- The space of `I(χ₁, χ₂)` has dimension at least two, since its Jacquet module has. -/
private theorem two_le_finrank (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) [Module.Finite ℂ
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj] :
    2 ≤ Module.finrank ℂ
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj := by
  have : Module.Finite ℂ ((resBlockTriangular ℂ id).obj
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep)).obj :=
    inferInstanceAs (Module.Finite ℂ
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj)
  exact (finrank_normalizedJacquetFunctorGL_normalizedParabolicIndGL_fin_two_smoothRep.{0, 0}
    (r := r) (hr ▸ r.isUnit.pow 2) hχ).symm.le.trans <|
      LinearMap.finrank_le_finrank_of_surjective (Coinvariants.mk_surjective
        ((((resBlockTriangular ℂ (id : Fin 2 → Fin 2)).obj
          ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep)).obj.ρ.comp
            ((unitriangularSubgroup (id : Fin 2 → Fin 2) F).subgroupOf
              (blockTriangularGroup F id)).subtype)))

/-- The space of `I(χ₁, χ₂)` is not zero. -/
private theorem nontrivial_obj (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) : Nontrivial
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have h2 := two_le_finrank hχ hr
  rw [Module.finrank_zero_of_subsingleton] at h2
  exact absurd h2 (by decide)

/-- The character `x ↦ r ^ (-v(x))` is a square root of `|·|`. -/
private theorem sq_unramifiedCharacter (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) :
    (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ) ^ 2 = normalizedAbsCpowCharacter F 1 := by
  refine MonoidHom.ext fun x ↦ Units.ext ?_
  rw [pow_apply, Units.val_pow_eq_pow_val]
  refine .trans ?_ (coe_normalizedAbsCpowCharacter_apply_eq_zpow 1 x).symm
  rw [Complex.cpow_neg, Complex.cpow_one, ← hr]
  refine (congrArg (Units.val · ^ 2) (unramifiedCharacter_apply r⁻¹ x)).trans ?_
  rw [Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, ← inv_pow, ← zpow_natCast,
    ← zpow_natCast, zpow_comm]

/-- The irreducible case of `isIrreducible_normalizedParabolicIndGL_fin_two_iff`. -/
private theorem isIrreducible_normalizedParabolicIndGL_fin_two (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    (h₁ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ))
    (h₂ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible := by
  have := nontrivial_obj hχ hr
  exact isIrreducible_of_model (sq_unramifiedCharacter hr) (toFun hχ r) (toFun_injective hχ)
    (toFun_ρ_apply hχ) (toFun_mk_mul hχ h) h₁ h₂

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
include hχ in
/-- The component `χ₁` of a smooth character `χ` is smooth. -/
private theorem isSmoothCharacter_left
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d) :
    IsSmoothCharacter χ₁ := by
  have ht (a : Fˣ) : GL2Borel.mk a 1 0 ∈ leviSubgroup (id : Fin 2 → Fin 2) F := by
    rw [mem_leviSubgroup]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  let t : Fˣ →* leviSubgroup (id : Fin 2 → Fin 2) F :=
    { toFun a := ⟨_, ht a⟩
      map_one' := Subtype.ext GL2Borel.mk_one_one_zero
      map_mul' a b := Subtype.ext (by simp [GL2Borel.mk_mul_mk]) }
  have hinv : Continuous fun a : Fˣ ↦ (a : F)⁻¹ := by
    simpa using Units.continuous_iff.1 (continuous_id (X := Fˣ)) |>.2
  have hc : Continuous t := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [Units.continuous_val, continuous_const]
    · refine continuous_matrix fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [GL2Borel.inv_mk, hinv, continuous_const]
  have : χ₁ = χ.comp t := MonoidHom.ext fun a ↦ by simp [t, h]
  exact this ▸ hχ.comp hc

/-- If `χ₁ / χ₂ = |·|⁻¹`, then `ψ = (χ₁ |·|^{1/2}) ∘ det` spans a stable line in `I(χ₁, χ₂)`. -/
private theorem not_isIrreducible_of_div_eq_inv (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    (h' : χ₁ / χ₂ = (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) :
    ¬ ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible := by
  let μ : Fˣ →* ℂˣ := unramifiedCharacter F r⁻¹
  have hμ : χ₁ * μ = χ₂ * μ⁻¹ := MonoidHom.ext fun x ↦ by
    have hx := DFunLike.congr_fun (h'.trans (congrArg _ (sq_unramifiedCharacter hr).symm)) x
    simp only [div_apply, inv_apply, pow_apply] at hx
    rw [mul_apply, mul_apply, inv_apply, div_eq_iff_eq_mul'.1 hx]
    simp only [μ]
    group
  let ψ : GL (Fin 2) F →* ℂˣ := (χ₁ * μ).comp GeneralLinearGroup.det
  have hψ : IsSmoothCharacter ψ :=
    ((isSmoothCharacter_left hχ h).mul (isSmoothCharacter_unramifiedCharacter F r⁻¹)).comp
      GeneralLinearGroup.continuous_det
  intro hirr
  have hf (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) (g : GL (Fin 2) F) :
      (ψ (p * g) : ℂ) =
        (blockModulusChar F id r p : ℂ) * ((χ (leviProjection id F p) : ℂ) * (ψ g : ℂ)) := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.1
      ((blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le hp)
    rw [apply_leviProjection_mk h, blockModulusChar_mk, map_mul]
    have : ψ (GL2Borel.mk a d b) = χ₁ a * μ a * (χ₂ d * (μ d)⁻¹) := by
      rw [MonoidHom.comp_apply, GL2Borel.det_mk, map_mul]
      exact congrArg (_ * ·) (DFunLike.congr_fun hμ d)
    rw [this]
    simp only [Units.val_mul, μ, MonoidHom.coe_ofClass]
    ring
  let f : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj
      hχ.smoothRep).obj :=
    ⟨⟨fun g ↦ (ψ g : ℂ), mem_coindV.2 fun p g ↦ by
        refine (hf p g).trans ?_
        rw [Units.blockModulusChar_def, ← continuousLeviProjection_apply,
          ← ofLinearCharacter_apply χ]
        exact (twist_obj_obj_ρ_apply _ _
          ((resFunctor ℂ (continuousLeviProjection id F)).obj hχ.smoothRep) p (ψ g : ℂ)).symm⟩,
      mem_smoothVectors_iff_exists_openSubgroup.2 ⟨⟨ψ.ker, isSmoothCharacter_iff.1 hψ⟩,
        fun k hk ↦ mem_stabilizer.2 (Subtype.ext (funext fun x ↦ by
          have hk : ψ k = 1 := hk
          rw [coe_coind_apply]
          simp [hk]))⟩⟩
  have hf0 : f ≠ 0 := fun h ↦ (ψ 1).ne_zero (congrFun (congrArg (toFun hχ r) h) 1)
  have h1 := hirr.finrank_eq_one_of_forall_exists_apply_eq_smul hf0 fun g ↦
    ⟨ψ g, toFun_injective hχ <| funext fun x ↦ by
      rw [toFun_ρ_apply, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      exact (congrArg Units.val (map_mul ψ x g)).trans (Units.val_mul _ _)⟩
  have := Module.finite_of_finrank_eq_succ h1
  exact absurd ((two_le_finrank hχ hr).trans h1.le) (by decide)

/-- **The irreducibility of the principal series of `GL₂`.** Let `χ` be a smooth character of the
diagonal matrices, with `χ (!![a, 0; 0, d]) = χ₁(a) χ₂(d)`. The normalized parabolic induction
`I(χ₁, χ₂)` of `χ` is irreducible if and only if `χ₁ / χ₂` is neither `|·|` nor `|·|⁻¹`. -/
theorem isIrreducible_normalizedParabolicIndGL_fin_two_iff (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible ↔
      χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ) ∧
        χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹ := by
  refine ⟨fun hirr ↦ ⟨fun h' ↦ ?_, fun h' ↦ not_isIrreducible_of_div_eq_inv hχ hr h h' hirr⟩,
    fun ⟨h₁, h₂⟩ ↦ isIrreducible_normalizedParabolicIndGL_fin_two hχ hr h h₁ h₂⟩
  have hG : HasCofinalUnitProOrder ℂ (GL (Fin 2) F) :=
    GeneralLinear.hasCofinalUnitProOrder_of_charZero F (Fin 2)
  obtain ⟨U₀, hU₀, hA, -⟩ := hasCofinalUnitProOrder_iff.1 hG Set.univ Filter.univ_mem
  have : IsAdmissible ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ :=
    have : IsAdmissible hχ.smoothRep.obj.ρ := by
      have := isSmooth_ofLinearCharacter_iff.2 hχ
      exact inferInstanceAs (IsAdmissible (ofLinearCharacter χ))
    isAdmissible_twistedParabolicInd_obj.{0, 0, 0, 0} _ isClosed_blockTriangularGroup
      isOpenQuotientMap_continuousLeviProjection.isOpenMap _
  let e := smoothDualNormalizedParabolicIndGLIso.{0} hU₀ hA (id : Fin 2 → Fin 2) hr hχ.smoothRep ≪≫
    (normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).mapIso hχ.smoothDualSmoothRepIso
  refine not_isIrreducible_of_div_eq_inv (χ₁ := χ₁⁻¹) (χ₂ := χ₂⁻¹) hχ.inv hr (fun a d ht ↦ ?_) ?_ ?_
  · rw [inv_apply, h, mul_inv, inv_apply, inv_apply]
  · rw [← h']
    refine MonoidHom.ext fun x ↦ ?_
    simp only [div_apply, inv_apply, inv_div_inv, inv_div]
  · have : Simple ((SmoothRep.ι ℂ _).obj (smoothDualObj.{0}
        ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep))) :=
      (Rep.simple_iff_isIrreducible _).2 ((IsAdmissible.isIrreducible_smoothDual_iff hG).2 hirr)
    exact (Rep.simple_iff_isIrreducible _).1 (Simple.of_iso ((SmoothRep.ι ℂ _).mapIso e.symm))

/-- **The principal series `I(χ₁, χ₂)` is irreducible if `|χ₁| = |χ₂|`**, for instance if `χ₁ = χ₂`,
if both characters are unitary, or if `χ₁ / χ₂` has finite order. -/
theorem isIrreducible_normalizedParabolicIndGL_fin_two_of_norm_eq
    (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    (hn : ∀ x, ‖(χ₁ x : ℂ)‖ = ‖(χ₂ x : ℂ)‖) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible := by
  obtain ⟨ϖ, hϖ⟩ := exists_isUniformizer F
  have h1 : ‖((χ₁ / χ₂) ϖ : ℂ)‖ = 1 := by
    rw [div_apply, Units.val_div_eq_div_val, norm_div, hn,
      div_self (norm_ne_zero_iff.2 (Units.ne_zero _))]
  have hν : ‖((normalizedAbsCpowCharacter F 1 ϖ : ℂˣ) : ℂ)‖ ≠ 1 := by
    rw [coe_normalizedAbsCpowCharacter_apply_of_isUniformizer 1 hϖ, Complex.cpow_neg,
      Complex.cpow_one, norm_inv, Complex.norm_natCast, ne_eq, inv_eq_one, Nat.cast_eq_one]
    exact one_lt_natCard_residueField.ne'
  refine (isIrreducible_normalizedParabolicIndGL_fin_two_iff hχ hr h).2
    ⟨fun h' ↦ hν ?_, fun h' ↦ hν ?_⟩
  · rw [h'] at h1
    exact h1
  · rw [h', inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one] at h1
    exact h1

/-- **The central character of the principal series `I(χ₁, χ₂)` is `χ₁ χ₂`.** -/
theorem normalizedParabolicIndGL_fin_two_ρ_scalar_apply
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d) (z : Fˣ)
    (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ
      (GeneralLinearGroup.scalar (Fin 2) z) f = ((χ₁ * χ₂) z : ℂ) • f := by
  have hz : GeneralLinearGroup.scalar (Fin 2) z = GL2Borel.mk z z 0 :=
    GeneralLinearGroup.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  refine toFun_injective hχ (funext fun g ↦ ?_)
  rw [toFun_ρ_apply, ← GeneralLinearGroup.scalar_commute, hz, toFun_mk_mul hχ h, map_smul,
    Pi.smul_apply, smul_eq_mul]
  simp only [mul_apply, inv_apply, ← Units.val_mul]
  rw [mul_mul_mul_comm, mul_inv_cancel, mul_one]

end TauCeti.SmoothRep
