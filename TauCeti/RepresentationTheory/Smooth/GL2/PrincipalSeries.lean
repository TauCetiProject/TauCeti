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
import TauCeti.RepresentationTheory.Smooth.GL2.BorelEigenfunctional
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
`Representation.isIrreducible_of_borelEigenfunctional`. If `χ₁ / χ₂ = |·|⁻¹`, then `η₁ = η₂`, and the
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

private theorem toFun_apply
    (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj)
    (g : GL (Fin 2) F) : toFun hχ r f g = f.val.val g := rfl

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
  rw [Units.blockModulusChar_gl2BorelMk]
  simp [_root_.zpow_sub, mul_comm]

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
  -- The lemma is on vectors of the twisted line. It is stated here in `ℂ`, which is that line by
  -- definition, because `rw` does not see through the twist.
  have hf : toFun hχ r f (GL2Borel.mk a d b * g) = blockModulusChar F id r ⟨_, hp⟩ •
      ofLinearCharacter χ (leviProjection id F ⟨_, hp⟩) (toFun hχ r f g) :=
    normalizedParabolicIndGL_obj_apply_mul.{0, 0, 0, 0} r _ f ⟨_, hp⟩ g
  rw [hf, ofLinearCharacter_apply, apply_leviProjection_mk h, blockModulusChar_mk, Units.smul_def,
    smul_eq_mul]
  simp only [mul_apply, inv_apply, Units.val_mul, MonoidHom.coe_ofClass]
  ring

/-- A smooth character `ψ` of `GL₂(F)` with the covariance of `I(χ₁, χ₂)` is a vector of
`I(χ₁, χ₂)`. -/
private theorem exists_toFun_eq
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    {ψ : GL (Fin 2) F →* ℂˣ} (hψ : IsSmoothCharacter ψ)
    (hψB : ∀ a d b, ψ (GL2Borel.mk a d b) = (χ₁ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ)) a *
      (χ₂ * (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ)⁻¹) d) :
    ∃ f, ∀ g, toFun hχ r f g = ψ g := by
  have hf (p : blockTriangularGroup F (id : Fin 2 → Fin 2)) (g : GL (Fin 2) F) :
      (ψ (p * g) : ℂ) =
        (blockModulusChar F id r p : ℂ) * ((χ (leviProjection id F p) : ℂ) * (ψ g : ℂ)) := by
    obtain ⟨p, hp⟩ := p
    obtain ⟨a, d, b, rfl⟩ := GL2Borel.mem_iff_exists_mk.1
      ((blockTriangularGroup_eq_upperTriangularGroup_of_strictMono strictMono_id).le hp)
    rw [apply_leviProjection_mk h, blockModulusChar_mk, map_mul, hψB]
    simp only [mul_apply, inv_apply, Units.val_mul, MonoidHom.coe_ofClass]
    ring
  refine ⟨⟨⟨fun g ↦ (ψ g : ℂ), mem_coindV.2 fun p g ↦ ?_⟩,
    mem_smoothVectors_iff_exists_openSubgroup.2 ⟨⟨ψ.ker, isSmoothCharacter_iff.1 hψ⟩,
      fun k hk ↦ mem_stabilizer.2 (Subtype.ext (funext fun x ↦ ?_))⟩⟩, fun _ ↦ rfl⟩
  · refine (hf p g).trans ?_
    rw [Units.blockModulusChar_def, ← continuousLeviProjection_apply, ← ofLinearCharacter_apply χ]
    exact (twist_obj_obj_ρ_apply _ _
      ((resFunctor ℂ (continuousLeviProjection id F)).obj hχ.smoothRep) p (ψ g : ℂ)).symm
  · have hk : ψ k = 1 := MonoidHom.mem_ker.1 hk
    rw [coe_coind_apply]
    simp [hk]

private theorem mul_eq_mul_inv_iff {G : Type*} [CommGroup G] {a b m : G} :
    a * m = b * m⁻¹ ↔ a / b = (m ^ 2)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq, eq_inv_iff_mul_eq_one, div_mul_eq_mul_div, div_eq_one, sq, mul_assoc]

private theorem div_eq_sq_of_mul_eq {G : Type*} [CommGroup G] {a b m : G}
    (h : a * m = b * m⁻¹ * (m ^ 2) ^ 2) : a / b = m ^ 2 :=
  div_eq_iff_eq_mul'.2 (mul_right_cancel (b := m) (h.trans (by group)))

/-- The criterion for the irreducibility of a space of functions on `GL₂(F)` with the covariance of
`I(χ₁, χ₂)`, for a square root `μ` of `|·|`. -/
private theorem isIrreducible_of_model {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {ρ : Representation ℂ (GL (Fin 2) F) V} [IsSmooth ρ] {μ : Fˣ →* ℂˣ}
    (hμ : μ ^ 2 = normalizedAbsCpowCharacter F 1) (Φ : V →ₗ[ℂ] GL (Fin 2) F → ℂ)
    (hΦ : Function.Injective Φ) (hρ : ∀ v g x, Φ (ρ g v) x = Φ v (x * g))
    (hΦm : ∀ v a d b g, Φ v (GL2Borel.mk a d b * g) = (χ₁ * μ) a * (χ₂ * μ⁻¹) d * Φ v g)
    (h₁ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ))
    (h₂ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) : ρ.IsIrreducible := by
  refine ρ.isIrreducible_of_borelEigenfunctional (l := LinearMap.proj 1 ∘ₗ Φ) (η₁ := χ₁ * μ)
    (η₂ := χ₂ * μ⁻¹) (fun a d b v ↦ ?_) (fun v hv ↦ hΦ (funext fun g ↦ ?_))
    (fun he ↦ h₂ (hμ ▸ (mul_eq_mul_inv_iff (G := Fˣ →* ℂˣ)).1 he))
    fun he ↦ h₁ (hμ ▸ div_eq_sq_of_mul_eq (G := Fˣ →* ℂˣ) (hμ ▸ he))
  · simpa [hρ] using hΦm v a d b 1
  · simpa [hρ] using hv g

/-- The space of `I(χ₁, χ₂)` has dimension at least two, since its Jacquet module has. -/
private theorem two_le_finrank (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F]) [Module.Finite ℂ
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj] :
    2 ≤ Module.finrank ℂ
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep).obj := by
  have : Module.Finite ℂ ((resBlockTriangular ℂ id).obj
      ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ (id : Fin 2 → Fin 2) r).obj hχ.smoothRep)).obj :=
    -- The restriction to the upper triangular matrices has the same space.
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
    (unramifiedCharacter F r⁻¹ : Fˣ →* ℂˣ) ^ 2 = normalizedAbsCpowCharacter F 1 :=
  MonoidHom.ext fun x ↦ by
    rw [← unramifiedCharacter_inv_sq_eq_normalizedAbsCpowCharacter_one hr, sq, sq]
    simp

/-- The irreducible case of `isIrreducible_normalizedParabolicIndGL_fin_two_iff`. -/
private theorem isIrreducible_normalizedParabolicIndGL_fin_two (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    (h₁ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ))
    (h₂ : χ₁ / χ₂ ≠ (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible := by
  have := nontrivial_obj hχ hr
  exact isIrreducible_of_model (sq_unramifiedCharacter hr) (toFun hχ r) (toFun_injective hχ)
    (toFun_ρ_apply hχ) (toFun_mk_mul hχ h) h₁ h₂

/-- If `χ₁ / χ₂ = |·|⁻¹`, then `I(χ₁, χ₂)` is not irreducible. -/
private theorem not_isIrreducible_of_div_eq_inv (hr : (r : ℂ) ^ 2 = Nat.card 𝓀[F])
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d)
    (h' : χ₁ / χ₂ = (normalizedAbsCpowCharacter F 1 : Fˣ →* ℂˣ)⁻¹) :
    ¬ ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ.IsIrreducible := by
  intro hirr
  let μ : Fˣ →* ℂˣ := unramifiedCharacter F r⁻¹
  have hμ : χ₁ * μ = χ₂ * μ⁻¹ :=
    (mul_eq_mul_inv_iff (G := Fˣ →* ℂˣ)).2 (sq_unramifiedCharacter hr ▸ h')
  -- The character `ψ = (χ₁ |·|^{1/2}) ∘ det` spans a stable line.
  let ψ : GL (Fin 2) F →* ℂˣ := (χ₁ * μ).comp GeneralLinearGroup.det
  have hψ : IsSmoothCharacter ψ :=
    (((isSmoothCharacter_leviSubgroup_fin_two_iff h).1 hχ).1.mul
      (isSmoothCharacter_unramifiedCharacter F r⁻¹)).comp GeneralLinearGroup.continuous_det
  obtain ⟨f, hf⟩ := exists_toFun_eq hχ h hψ fun a d b ↦ by
    rw [MonoidHom.comp_apply, GL2Borel.det_mk, map_mul]
    exact congrArg (_ * ·) (DFunLike.congr_fun hμ d)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact (ψ 1).ne_zero ((hf 1).symm.trans (by rw [map_zero, Pi.zero_apply]))
  have h1 := hirr.finrank_eq_one_of_forall_exists_apply_eq_smul hf0 fun g ↦
    ⟨ψ g, toFun_injective hχ <| funext fun x ↦ by
      rw [toFun_ρ_apply, map_smul, Pi.smul_apply, hf, hf, map_mul, Units.val_mul, smul_eq_mul,
        mul_comm]⟩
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
      rw [hχ.smoothRep_obj_ρ]
      infer_instance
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
    have hq : Nat.card 𝓀[F] ≠ 1 := one_lt_natCard_residueField.ne'
    simpa [coe_normalizedAbsCpowCharacter_apply_of_isUniformizer 1 hϖ, Complex.cpow_neg] using hq
  refine (isIrreducible_normalizedParabolicIndGL_fin_two_iff hχ hr h).2
    ⟨fun h' ↦ hν ?_, fun h' ↦ hν ?_⟩
  · simpa only [h', MonoidHom.coe_ofClass] using h1
  · simpa only [h', inv_apply, Units.val_inv_eq_inv_val, norm_inv, inv_eq_one,
      MonoidHom.coe_ofClass] using h1

/-- **The central character of the principal series `I(χ₁, χ₂)` is `χ₁ χ₂`.** -/
theorem normalizedParabolicIndGL_fin_two_ρ_scalar_apply
    (h : ∀ a d (ht : GL2Borel.mk a d 0 ∈ leviSubgroup id F), χ ⟨_, ht⟩ = χ₁ a * χ₂ d) (z : Fˣ)
    (f : ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj) :
    ((normalizedParabolicIndGL.{0, 0, 0, 0} ℂ id r).obj hχ.smoothRep).obj.ρ
      (GeneralLinearGroup.scalar (Fin 2) z) f = ((χ₁ * χ₂) z : ℂ) • f := by
  have hz : GeneralLinearGroup.scalar (Fin 2) z = GL2Borel.mk z z 0 :=
    GeneralLinearGroup.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp
  have hm : GeneralLinearGroup.scalar (Fin 2) z ∈ leviSubgroup (id : Fin 2 → Fin 2) F :=
    diagGL_const (ι := Fin 2) z ▸ diagGL_mem_leviSubgroup id _
  have hχz : χ ⟨_, hm⟩ = (χ₁ * χ₂) z :=
    (congrArg χ (Subtype.ext hz)).trans (h z z (hz ▸ hm))
  exact normalizedParabolicIndGL_obj_ρ_scalar_apply.{0, 0, 0, 0} r hχ.smoothRep z hm
    (fun w ↦ (ofLinearCharacter_apply χ _ w).trans (by rw [hχz, smul_eq_mul])) f

end TauCeti.SmoothRep
