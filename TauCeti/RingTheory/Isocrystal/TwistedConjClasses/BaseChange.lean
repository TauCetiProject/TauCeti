/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Descent
import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Twisted conjugation in `GL_n` under extension of the field

Let `f : L → L'` be a homomorphism of fields which intertwines the endomorphisms `σ` of `L` and `τ`
of `L'`, and let `b` and `b'` be invertible matrices over `L`. This file shows that every matrix `g`
over `L'` with `g⁻¹ b τ(g) = b'` has entries in `L`, if the following holds: `σ` fixes some `π ≠ 0`,
`τ` preserves a valuation `v` of `L'` with `v(π) ≠ 1`, the elements of `L'` which are periodic under
`τ` lie in `L`, and the slope spaces of `x ↦ b σ(x)` and of `x ↦ b' σ(x)` span `L ^ n`. So `b` and
`b'` are `σ`-conjugate over `L` as soon as they are so over `L'`
(`MonoidHom.TwistedConjClasses.mk_apply_eq_mk_apply_iff`), and the `σ`-centralizer of `b` is the
same over `L` and over `L'` (`MonoidHom.map_stabilizer_twistedConjAction`).

The example to have in mind is an extension `k ⊆ k'` of algebraically closed fields of
characteristic `p` and the fraction fields `L` and `L'` of their Witt vectors. The condition on the
slope spaces is then the theorem of Dieudonné and Manin.

The condition on the slope spaces cannot be dropped. Let `F` be an algebraic closure of `𝔽_p`, let
`k` be the perfect closure of `F(t)`, and let `k'` be an algebraic closure of `k`. Let `σ` and `τ`
be the `r`-th powers of the Frobenius on `L` and `L'`, where `q = p ^ r > 2`, and let `π = p`. The
elements of `L'` which are periodic under `τ` lie in the fraction field of the Witt vectors of `F`,
so in `L`. For a root `s ∈ k'` of `s ^ (q - 1) = t`, the Teichmüller representative `g = [s]`
satisfies `g⁻¹ τ(g) = [t]`, but `s ∉ k`, so `g ∉ L`. Here `n = 1`, `b = 1` and `b' = [t]`, and the
slope spaces of `x ↦ [t] σ(x)` are zero.

## Main results

* `Matrix.GeneralLinearGroup.mem_range_map_of_twistedConjugate_eq`: if `g⁻¹ b τ(g) = b'`, then `g`
  is defined over `L`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4.
* M. Rapoport and Th. Zink, *Period spaces for `p`-divisible groups*, Annals of Math. Studies 141
  (1996), §1.12, for the group `J_b`.
-/

public section

open Function MonoidHom

namespace Matrix.GeneralLinearGroup

variable {ι L L' Γ₀ : Type*} [Fintype ι] [DecidableEq ι] [Field L] [Field L']
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation L' Γ₀} {σ : L →+* L} {τ : L' →+* L'}
  {f : L →+* L'} {π : L} {b b' : GL ι L}

/-- **Twisted conjugations are defined over the small field.** Let `f : L → L'` intertwine `σ` with
`τ`, let `σ` fix `π ≠ 0`, let `τ` preserve a valuation `v` with `v π ≠ 1`, and suppose that all
elements of `L'` which are periodic under `τ` come from `L`. If the slope spaces of `x ↦ b σ(x)` and
of `x ↦ b' σ(x)` span, then every `g ∈ GL_n(L')` with `g⁻¹ b τ(g) = b'` comes from `GL_n(L)`. -/
theorem mem_range_map_of_twistedConjugate_eq (hf : ∀ x, f (σ x) = τ (f x)) (hσπ : σ π = π)
    (hv : ∀ x, v (τ x) = v x) (hπ : π ≠ 0) (hvπ : v (f π) ≠ 1)
    (hper : periodicPts τ ⊆ Set.range f)
    (hb : ⨆ q, (b.val.mulVecSemilinear σ).slopeSpace π q = ⊤)
    (hb' : ⨆ q, (b'.val.mulVecSemilinear σ).slopeSpace π q = ⊤) {g : GL ι L'}
    (hg : (map τ).twistedConjugate (map f b) g = map f b') : g ∈ (map (n := ι) f).range := by
  let := f.toAlgebra
  let j := (Algebra.linearMap L L').compLeft ι
  have hj (c : GL ι L) :
      Semiconj j (c.val.mulVecSemilinear σ) ((map f c).val.mulVecSemilinear τ) := fun x ↦ by
    ext i
    simp [j, RingHom.algebraMap_toAlgebra, f.map_mulVec, Function.comp_def, hf]
  have hgg : Semiconj g.val.mulVecLin ((map f b').val.mulVecSemilinear τ)
      ((map f b).val.mulVecSemilinear τ) := by
    refine (LinearMap.forall_map_apply_eq_iff_toMatrix_mul_eq (e := Pi.basisFun L' ι)
      (f := Pi.basisFun L' ι) _).2 ?_
    have h : g * map f b' = map f b * map τ g := by
      rw [← hg, twistedConjugate_apply, mul_assoc g⁻¹, mul_inv_cancel_left]
    rw [toMatrix_basisFun_mulVecSemilinear, toMatrix_basisFun_mulVecSemilinear,
      LinearMap.toMatrix_eq_toMatrix', toMatrix'_mulVecLin, ← val_map_apply, ← Units.val_mul, h,
      Units.val_mul]
  -- so `g` maps the standard basis vectors to vectors with entries in `L`
  have key (i : ι) := LinearMap.apply_mem_range_of_semiconj (by rw [RingHom.algebraMap_toAlgebra,
    ← hf, hσπ]) hv hπ hvπ hper (hj b') hb' ((IsBaseChange.linearMap L L').finitePow ι) (hj b) hb
    hgg (Pi.single i 1)
  refine mem_range_map_iff.2 fun l i ↦ ?_
  obtain ⟨x, hx⟩ := key i
  have hj1 : j (Pi.single i 1) = Pi.single i 1 := by
    ext l
    simp [j, RingHom.algebraMap_toAlgebra, Pi.single_apply, apply_ite f]
  rw [hj1, mulVecLin_apply, mulVec_single_one] at hx
  exact ⟨x l, congrFun hx l⟩

end Matrix.GeneralLinearGroup
