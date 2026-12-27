/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.Derivation.FractionField
import TauCeti.RingTheory.NoetherNormalization.AffineChart

/-!
# Derivations from first-order deformations of homogeneous coordinates

Let `F / k` be a field extension and let `a : ι → F` be a family such that the quotients
`a i / a i₀` by one member `a i₀` generate `F` over `k`. Consider the homogeneous polynomials over
`k` that vanish at `a`. If `ι` is finite and `a ≠ 0`, they are the equations of a projective variety
with function field `F`, and `a` is its generic point in homogeneous coordinates. The results below
hold for every index type `ι` and every such family `a`.

A family `b : ι → F` is a first-order deformation of `a` if all these homogeneous polynomials also
vanish at `a + ε b` in the dual numbers `F[ε]`. The deformation that it induces on the quotients of
the coordinates comes from a derivation: there is a `k`-derivation `D` of `F` with
`D (a i / a j) = (b i - (a i / a j) b j) / a j` whenever `a j ≠ 0`. Indeed `a + ε b` lies on
the cone of `a`, so if `a i₀ ≠ 0`, the affine chart `X i₀ = 1` of this cone specializes both to `a`
and to `a + ε b`. The chart embeds in `F` by the first specialization, `F` is its field of
fractions, and the second specialization is a homomorphism to `F[ε]` that lifts the first. If
`a i₀ = 0`, then `F = k`, and any nonzero member of `a` can take the place of `a i₀`.

## Main results

* `TauCeti.exists_derivation_apply_div_mul_eq_of_forall_isHomogeneous`: the derivation attached to
  a first-order deformation of homogeneous coordinates.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Section II.8 (derivations and
  differentials).
-/

public section

open TrivSqZeroExt MvPolynomial

namespace TauCeti

variable {ι k F : Type*} [Field k] [Field F] [Algebra k F] {a b : ι → F} {i₀ : ι}

/-- **The derivation of a first-order deformation of homogeneous coordinates.** Let `F / k` be a
field extension, `a : ι → F` a family whose quotients `a i / a i₀` by one member `a i₀` generate `F`
over `k`, and `b : ι → F` a family such that every homogeneous polynomial over `k` vanishing at `a`
vanishes at `a + ε b` in `F[ε]`. Then some `k`-derivation `D` of `F` satisfies
`D (a i / a j) a j = b i - (a i / a j) b j` for all `i` and all `j` with `a j ≠ 0`. If `a i₀ = 0`,
the quotients `a i / a i₀` are zero, and the assumption on them says that `F = k`. -/
theorem exists_derivation_apply_div_mul_eq_of_forall_isHomogeneous
    (htop : IntermediateField.adjoin k (Set.range fun i ↦ a i / a i₀) = ⊤)
    (h : ∀ (n : ℕ) (p : MvPolynomial ι k), p.IsHomogeneous n → aeval a p = 0 →
      aeval (fun i ↦ (inl (a i) + inr (b i) : DualNumber F)) p = 0) :
    ∃ D : Derivation k F F, ∀ i j, a j ≠ 0 → D (a i / a j) * a j = b i - a i / a j * b j := by
  -- if `a i₀ = 0`, then `F = k`, and every nonzero coordinate can take the place of `a i₀`
  wlog hi₀ : a i₀ ≠ 0 generalizing i₀ with hwlog
  · obtain ⟨j, hj⟩ | ha := em (∃ j, a j ≠ 0)
    · refine hwlog (i₀ := j) (top_unique (htop.ge.trans ?_)) hj
      simp [IntermediateField.adjoin_le_iff, Set.range_subset_iff, not_not.mp hi₀]
    · exact ⟨0, fun _ j hj ↦ (ha ⟨j, hj⟩).elim⟩
  let u (i : ι) : DualNumber F := inl (a i) + inr (b i)
  have hu : LiesOnCone k a u := liesOnCone_iff.mpr fun p n hp hpa ↦ h n p hp hpa
  have ha₀ : IsUnit (a i₀) := hi₀.isUnit
  have hu₀ : IsUnit (u i₀) := by simpa [u, isUnit_iff_isUnit_fst] using hi₀
  -- the affine chart `X i₀ = 1` of the cone of `a` specializes to `a` and to `u = a + ε b`
  let c := ConeAffineChart.coord (k := k) a ha₀
  let α := ConeAffineChart.specialize (k := k) ha₀ (liesOnCone_refl a) ha₀
  let β := ConeAffineChart.specialize ha₀ hu hu₀
  have hα (i : ι) : α (c i) = a i / a i₀ := by
    rw [eq_div_iff hi₀, mul_comm]
    simpa only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] using
      congrFun (ConeAffineChart.smul_specialize_coord ha₀ (liesOnCone_refl a) ha₀) i
  have hβ (i : ι) : u i₀ * β (c i) = u i := by
    simpa only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] using
      congrFun (ConeAffineChart.smul_specialize_coord ha₀ hu hu₀) i
  have hfst : (fstHom k F F).comp β = α :=
    ConeAffineChart.specialize_unique ha₀ (liesOnCone_refl a) ha₀ <| funext fun i ↦ by
      simpa [u] using congrArg fst (hβ i)
  have hfrac (z : F) : ∃ r s, z = α r / α s := by
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff k _ z).mp
      (htop ▸ IntermediateField.mem_top)
    exact ⟨aeval c r, aeval c s, by simpa only [comp_aeval_apply, hα] using hrs⟩
  have hker : RingHom.ker (α : ConeAffineChart k a ha₀ →+* F) ≤
      RingHom.ker (β : ConeAffineChart k a ha₀ →+* DualNumber F) :=
    ((RingHom.injective_iff_ker_eq_bot (α : ConeAffineChart k a ha₀ →+* F)).mp
      (ConeAffineChart.specialize_self_injective ha₀)).trans_le bot_le
  obtain ⟨D, hD⟩ := α.exists_derivation_apply_eq_snd_of_ker_le β hfst hker hfrac
  refine ⟨D, fun i j hj ↦ ?_⟩
  -- the derivation on the coordinates `a i / a i₀`, from `u i₀ * β (c i) = u i`
  have hD₀ (i : ι) : a i₀ * D (a i / a i₀) + b i₀ * (a i / a i₀) = b i := by
    have hβfst : (β (c i)).fst = a i / a i₀ := by
      rw [← hα, ← hfst, AlgHom.comp_apply, fstHom_apply]
    have hsnd := congrArg snd (hβ i)
    rw [snd_mul, smul_eq_mul, op_smul_eq_mul, hβfst, ← hD, hα] at hsnd
    simpa [u] using hsnd
  have hij : a i / a j * (a j / a i₀) = a i / a i₀ := div_mul_div_cancel₀ hj
  have hi := hD₀ i
  rw [← hij, D.leibniz, smul_eq_mul, smul_eq_mul] at hi
  linear_combination hi - a i / a j * hD₀ j - D (a i / a j) * div_mul_cancel₀ (a j) hi₀

end TauCeti
