/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.RingTheory.Derivation.ToSquareZero
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.LocalRing.Module

/-!
# The number of equations from tangent and obstruction spaces

Let `I` be an ideal of an `R`-algebra `P`, and let `L` be a local `P`-algebra with residue field
`κ`, for example a localization of `P`. This file bounds the number of generators of `I L` by
deformation theory. A space `T` of derivations `P → κ` that vanish on `I` is a space of tangent
vectors of `P ⧸ I`. A linear form `φ` on `I L` defines the small extension `L ⧸ ker φ` of
`L ⧸ I L`. If a linear map `o` to a space `O` detects the linear forms for which the point lifts to
the small extension, and if `I L` is finitely generated, then `I L` has at most
`dim Der_R(P, κ) - dim T + dim O` generators. (For an ideal that is not finitely generated,
`Submodule.spanFinrank` is `0` by convention, and the theorem says only `dim T ≤ dim Der + dim O`.)

For a lift, the difference of the two maps `P → L ⧸ ker φ` is a derivation with values in `κ`, and
it restricts to `φ` on `I`. Hence each form in the kernel of `o` comes from a derivation of `P`.

## Main results

* `Ideal.exists_derivation_residueField_of_lift`: the derivation of a lift to a small extension.
* `Ideal.finrank_add_spanFinrank_map_le`: the bound for the number of equations.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, proof of Theorem VIII.1.3.
* B. Mazur, *Deforming Galois representations*, in: Galois Groups over ℚ, MSRI Publications 16
  (1989), Section 1.6.
-/

public section

open IsLocalRing Module

namespace Ideal

variable {R P L : Type*} [CommRing R] [CommRing P] [CommRing L] [IsLocalRing L]
  [Algebra R P] [Algebra R L] [Algebra P L] [IsScalarTower R P L]

local notation "κ" => IsLocalRing.ResidueField L

/-- The ideal `J ⧸ ker φ` of the small extension `L ⧸ ker φ` has square zero. -/
private theorem map_mk_ker_sq {J : Ideal L} (hJ : J ≤ maximalIdeal L)
    (φ : J →ₗ[L] κ) :
    J.map (Ideal.Quotient.mk ((LinearMap.ker φ).map J.subtype)) ^ 2 = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, pow_two, Ideal.mul_le]
  refine fun x hx y hy ↦ Submodule.mem_map.mpr ⟨x • ⟨y, hy⟩, ?_, rfl⟩
  rw [LinearMap.mem_ker, map_smul, Algebra.smul_def, IsLocalRing.ResidueField.algebraMap_eq,
    (residue_eq_zero_iff x).mpr (hJ hx), zero_mul]

/-- A linear form `φ` on `J` factors through the ideal `J ⧸ ker φ` of `L ⧸ ker φ`. -/
private theorem exists_linearMap_map_mk_ker {J : Ideal L} (φ : J →ₗ[L] κ) :
    ∃ ψ : J.map (Ideal.Quotient.mk ((LinearMap.ker φ).map J.subtype)) →ₗ[L] κ,
      ∀ (x : L) (hx : x ∈ J), ψ ⟨_, Ideal.mem_map_of_mem _ hx⟩ = φ ⟨x, hx⟩ := by
  let H := (LinearMap.ker φ).map J.subtype
  let q : J →ₗ[L] J.map (Ideal.Quotient.mk H) :=
    { toFun := fun x ↦ ⟨_, Ideal.mem_map_of_mem _ x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add (Ideal.Quotient.mk H) x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_mul (Ideal.Quotient.mk H) r x.val) }
  have hq : Function.Surjective q := fun ⟨z, hz⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hz
    exact ⟨⟨x, hx⟩, rfl⟩
  have hk : LinearMap.ker q ≤ LinearMap.ker φ := fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val (LinearMap.mem_ker.mp hx)))
    rwa [← Subtype.ext hyx]
  refine ⟨((LinearMap.ker q).liftQ φ hk).comp (q.quotKerEquivOfSurjective hq).symm.toLinearMap,
    fun x hx ↦ ?_⟩
  have h := LinearMap.quotKerEquivOfSurjective_symm_apply q hq ⟨x, hx⟩
  exact congrArg ((LinearMap.ker q).liftQ φ hk) h

/-- Let `J` be a proper ideal of a local `P`-algebra `L`, and let `φ : J → κ` be linear, with
values in the residue field. If the map `P → L ⧸ J` has a lift `w` to the small extension
`L ⧸ ker φ`, then the difference of the given map `P → L ⧸ ker φ` and `w` is a derivation of `P`
with values in `κ`. At an element `x` with image in `J` and with `w x = 0`, it has the value `φ x`.
-/
theorem exists_derivation_residueField_of_lift {J : Ideal L} (hJ : J ≤ maximalIdeal L)
    (φ : J →ₗ[L] κ) (w : P →ₐ[R] L ⧸ (LinearMap.ker φ).map J.subtype)
    (hw : ∀ x, Ideal.Quotient.factor (J.map_subtype_le (LinearMap.ker φ)) (w x) =
      Ideal.Quotient.mk J (algebraMap P L x)) :
    ∃ d : Derivation R P κ,
      ∀ x (hx : algebraMap P L x ∈ J), w x = 0 → d x = φ ⟨algebraMap P L x, hx⟩ := by
  let H := (LinearMap.ker φ).map J.subtype
  let K := J.map (Ideal.Quotient.mk H)
  -- `w` is a lift of the map `P → (L ⧸ H) ⧸ K`.
  have he : (Ideal.Quotient.mkₐ R K).comp w = IsScalarTower.toAlgHom R P ((L ⧸ H) ⧸ K) := by
    ext x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (w x)
    have h : y - algebraMap P L x ∈ J :=
      Ideal.Quotient.eq.mp (by rw [← hw x, ← hy, Ideal.Quotient.factor_mk])
    have h' := Ideal.mem_map_of_mem (Ideal.Quotient.mk H) h
    rw [map_sub, hy] at h'
    exact Ideal.Quotient.eq.mpr h'
  obtain ⟨ψ, hψ⟩ := exists_linearMap_map_mk_ker φ
  let D := derivationToSquareZeroOfLift K (map_mk_ker_sq hJ φ) w he
  refine ⟨(-ψ.restrictScalars P).compDer D, fun x hx h ↦ ?_⟩
  have hD : D x = -⟨_, Ideal.mem_map_of_mem (Ideal.Quotient.mk H) hx⟩ := Subtype.ext <|
    (derivationToSquareZeroOfLift_apply K (map_mk_ker_sq hJ φ) w he x).trans
      ((congrArg (· - _) h).trans (zero_sub _))
  calc (-ψ.restrictScalars P).compDer D x = -ψ (D x) := rfl
    _ = φ ⟨algebraMap P L x, hx⟩ := by rw [hD, map_neg, neg_neg, hψ]

/-- **The number of equations from tangent and obstruction spaces.** Let `I` be an ideal of an
`R`-algebra `P`, and let `L` be a local `P`-algebra with residue field `κ` such that `I L` is a
proper ideal. Let `T` be a space of derivations `P → κ` that vanish on `I`, and let `o` be a linear
map from the linear forms on `I L` to a finite-dimensional space `O` of obstructions: if `o φ = 0`,
then the point `P ⧸ I → L ⧸ I L` lifts to the small extension `L ⧸ ker φ` of `L ⧸ I L`. If
`Der_R(P, κ)` has finite dimension and `I L` is finitely generated, then the minimal number of
generators of `I L` is at most `dim Der_R(P, κ) - dim T + dim O`. If `I L` is not finitely
generated, `Submodule.spanFinrank` is `0` by convention and the statement does not bound
generators. -/
theorem finrank_add_spanFinrank_map_le (I : Ideal P)
    (hI : I.map (algebraMap P L) ≤ maximalIdeal L)
    [Module.Finite κ (Derivation R P κ)]
    (T : Submodule κ (Derivation R P κ))
    (hT : ∀ d ∈ T, ∀ x ∈ I, d x = 0)
    {O : Type*} [AddCommGroup O] [Module κ O] [Module.Finite κ O]
    (o : (I.map (algebraMap P L) →ₗ[L] κ) →ₗ[κ] O)
    (ho : ∀ φ, o φ = 0 → ∃ w : P →ₐ[R]
      L ⧸ (LinearMap.ker φ).map (I.map (algebraMap P L)).subtype,
      (∀ x ∈ I, w x = 0) ∧
      ∀ x, Ideal.Quotient.factor ((I.map (algebraMap P L)).map_subtype_le (LinearMap.ker φ)) (w x) =
        Ideal.Quotient.mk _ (algebraMap P L x)) :
    finrank κ T + (I.map (algebraMap P L)).spanFinrank ≤
      finrank κ (Derivation R P κ) + finrank κ O := by
  by_cases hfg : (I.map (algebraMap P L)).FG
  swap
  · rw [Submodule.spanFinrank_of_not_fg hfg]
    exact Nat.add_le_add T.finrank_le (Nat.zero_le _)
  have : Module.Finite L (I.map (algebraMap P L)) := Module.Finite.iff_fg.mpr hfg
  have : Module.Finite κ (I.map (algebraMap P L) →ₗ[L] κ) :=
    Module.Finite.equiv (LinearMap.liftBaseChangeEquiv κ).symm
  -- Restrict derivations and linear forms to functions on `I`.
  let σ : Derivation R P κ →ₗ[κ] (I → κ) :=
    { toFun := fun d x ↦ d x.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let ρ : (I.map (algebraMap P L) →ₗ[L] κ) →ₗ[κ]
      (I → κ) :=
    { toFun := fun φ x ↦ φ ⟨_, Ideal.mem_map_of_mem (algebraMap P L) x.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  -- A linear form on `I L` is determined by its values on the image of `I`.
  have hρ : Function.Injective ρ := fun φ ψ h ↦
    LinearMap.ext_on (Submodule.span_span_coe_preimage (s := algebraMap P L '' I)) <| by
      rintro ⟨_, _⟩ ⟨x, hx, rfl⟩
      exact congrFun h ⟨x, hx⟩
  have hker : T ≤ LinearMap.ker σ := fun d hd ↦
    LinearMap.mem_ker.mpr (funext fun x ↦ hT d hd x.val x.property)
  have hrange : LinearMap.range (ρ.comp (LinearMap.ker o).subtype) ≤ LinearMap.range σ := by
    rintro _ ⟨φ, rfl⟩
    obtain ⟨w, hw, hwJ⟩ := ho φ.val φ.property
    obtain ⟨d, hd⟩ := exists_derivation_residueField_of_lift hI φ.val w hwJ
    exact ⟨d, funext fun x ↦ hd x.val (Ideal.mem_map_of_mem _ x.property) (hw x x.property)⟩
  have h₁ := Submodule.finrank_mono hker
  have h₂ := Submodule.finrank_mono hrange
  have hinj : Function.Injective (ρ.comp (LinearMap.ker o).subtype) :=
    fun _ _ h ↦ Subtype.ext (hρ h)
  rw [LinearMap.finrank_range_of_inj hinj] at h₂
  have h₃ := LinearMap.finrank_range_add_finrank_ker σ
  have h₄ := LinearMap.finrank_range_add_finrank_ker o
  have h₅ := (LinearMap.range o).finrank_le
  rw [Submodule.spanFinrank_eq_finrank_linearMap_residueField hfg]
  lia

end Ideal
