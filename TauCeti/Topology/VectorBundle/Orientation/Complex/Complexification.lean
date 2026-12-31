/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Complexification
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FiberwiseEquiv
public import TauCeti.Topology.VectorBundle.Orientation.Whitney
import TauCeti.LinearAlgebra.Complex.OrientationComplexification
import TauCeti.Topology.VectorBundle.Orientation.FiberwiseEquiv

/-!
# The Euler class of the complexification of a real bundle

Let `E → B` be a complex vector bundle of complex rank `r + 1`. A fibrewise conjugate-linear
isomorphism, continuous on total spaces, multiplies the Euler class `e(E_ℝ)` by `(-1) ^ (r + 1)`
(`TauCeti.complexEulerClass_eq_neg_one_pow_smul_of_conjugateFiberwise`).

For the complexification `fun b ↦ ℂ ⊗[ℝ] E b` of a real vector bundle `E` of real rank `r + 1`,
the fibrewise conjugation `z ⊗ v ↦ conj z ⊗ v` is such an isomorphism of the bundle with itself.
So `e(E_ℂ) = (-1) ^ (r + 1) e(E_ℂ)`
(`TauCeti.complexEulerClass_complexification_eq_neg_one_pow_smul`), and for odd real rank the Euler
class of the complexification is `2`-torsion
(`TauCeti.two_smul_complexEulerClass_complexification_eq_zero`).

If `E` is oriented, of rank `n ≥ 1`, then its Euler class determines that of the complexification.
The real bundle underlying `ℂ ⊗ E` is `E ⊕ E`, so by the Whitney product formula `e(E_ℂ)` is
`e(E) ⌣ e(E)` up to the sign that compares the canonical orientation of `ℂ ⊗ E` with the direct sum
orientation of `E ⊕ E` (`TauCeti.map_complexOrientation_complexification`):

`e(ℂ ⊗ E) = (-1) ^ (n choose 2) e(E) ⌣ e(E)`

(`TauCeti.complexEulerClass_complexification_eq_neg_one_pow_smul_singularCup`). No compactness of
the base is needed. For odd `n` both sides are killed by `2`, and the sign has no effect.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §15 (complexification, the `2`-torsion of the odd Chern classes of
  `E ⊗ ℂ`, and the Euler class of the complexification of an oriented bundle).
-/

public section

noncomputable section

open CategoryTheory Bundle Module
open scoped TensorProduct

universe w

namespace TauCeti

/-! ### The complexification of a real bundle -/

section Complexification

variable {B : Type w} [TopologicalSpace B] {r : ℕ}
  {F : Type w} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type w} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ b, TopologicalSpace (ℂ ⊗[ℝ] E b)]
  [∀ b, IsComplexificationTopology (E b)]

variable [FiniteDimensional ℝ F]

/-- **The Euler class of a complexification is fixed up to sign by conjugation.** For a real vector
bundle `E` of real rank `r + 1`, so that the complexification `E_ℂ` has complex rank `r + 1`
(`TauCeti.Complexification.finrank_complex`), `e(E_ℂ) = (-1) ^ (r + 1) e(E_ℂ)`. -/
theorem complexEulerClass_complexification_eq_neg_one_pow_smul
    (hF : finrank ℂ (Complexification F) = r + 1) :
    complexEulerClass (Complexification F) (fun b ↦ ℂ ⊗[ℝ] E b) hF =
      (-1 : ℤ) ^ (r + 1) • complexEulerClass (Complexification F) (fun b ↦ ℂ ⊗[ℝ] E b) hF := by
  -- Each fibre is linearly homeomorphic to `F`, so negation on it is continuous.
  have (b : B) : ContinuousNeg (E b) :=
    let e := VectorBundle.continuousLinearEquivAt ℝ F E b
    e.toHomeomorph.isInducing.continuousNeg (map_neg e)
  exact complexEulerClass_eq_neg_one_pow_smul_of_conjugateFiberwise _ _
    (φ := fun b ↦ tmulConjCLE (E b)) ((tmulConjHomeomorph F E).continuous.congr fun v ↦ by
      rw [tmulConjHomeomorph_apply, coe_tmulConjCLE])

/-- **The Euler class of the complexification of a real bundle of odd rank is `2`-torsion**: for
`r + 1` odd, `2 e(E_ℂ) = 0`. -/
theorem two_smul_complexEulerClass_complexification_eq_zero
    (hF : finrank ℂ (Complexification F) = r + 1) (hr : Odd (r + 1)) :
    (2 : ℤ) • complexEulerClass (Complexification F) (fun b ↦ ℂ ⊗[ℝ] E b) hF = 0 := by
  have h := complexEulerClass_complexification_eq_neg_one_pow_smul (E := E) hF
  rw [hr.neg_one_pow, neg_one_zsmul, eq_neg_iff_add_eq_zero] at h
  rw [two_zsmul, h]

end Complexification

/-! ### The complexification of an oriented bundle -/

section Oriented

-- The cup product of the Euler classes is formed with the `ℤ`-linear structure of a preadditive
-- monoidal category, as in the Whitney product formula.
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {B : Type} [TopologicalSpace B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type} [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [TopologicalSpace (TotalSpace F E)] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  [VectorBundle ℝ F E] [∀ b, TopologicalSpace (ℂ ⊗[ℝ] E b)]
  [∀ b, IsComplexificationTopology (E b)] {m : ℕ}

/-- In every fibre the canonical orientation of `ℂ ⊗ E` and the direct sum orientation of `E ⊕ E`
differ by the sign `(-1) ^ (m + 1 choose 2)`. -/
private theorem map_reindex_complex_complexification
    (o : VectorBundleOrientation F E (Fin (m + 1))) (hm : finrank ℝ F = m + 1)
    (h : 2 * finrank ℂ (Complexification F) = 2 * m + 1 + 1)
    (h' : m + 1 + (m + 1) = 2 * m + 1 + 1) (b : B) :
    Orientation.map (Fin (2 * m + 1 + 1)) (complexificationEquivProd (E b)).toLinearEquiv
        (VectorBundleOrientation.reindex (finCongr h)
          (VectorBundleOrientation.complex (Complexification F) fun b ↦ ℂ ⊗[ℝ] E b) b) =
      (-1 : ℝˣ) ^ (m + 1).choose 2 •
        VectorBundleOrientation.reindex (finCongr h') (o.prod o hm hm) b := by
  have := VectorBundle.finiteDimensional ℝ F E b
  have hb : finrank ℝ (E b) = m + 1 := (VectorBundle.finrank_eq ℝ F E b).trans hm
  have key := congrArg (Orientation.reindex ℝ (E b × E b) (finCongr h'))
    (map_complexOrientation_complexification (o b) hb)
  rw [← Orientation.map_reindex, ← Orientation.reindex_trans, Orientation.reindex_units_smul] at key
  have he : (complexificationEquivProd (E b)).toLinearEquiv =
      complexificationLinearEquivProd (E b) := LinearEquiv.ext fun u ↦ by simp
  rw [VectorBundleOrientation.reindex_apply, VectorBundleOrientation.reindex_apply,
    VectorBundleOrientation.complex_apply, VectorBundleOrientation.prod_apply,
    ← Orientation.reindex_trans, he]
  exact (congrArg (fun e ↦ Orientation.map _ _ (Orientation.reindex ℝ (ℂ ⊗[ℝ] E b) e _))
    (Equiv.ext fun _ ↦ rfl)).trans key

/-- **The Euler class of the complexification of an oriented bundle.** For a real vector bundle `E`
of rank `n = m + 1` with orientation `o`, `e(ℂ ⊗ E) = (-1) ^ (n choose 2) e(E) ⌣ e(E)`, where the
left side is the Euler class for the canonical orientation of a complex vector bundle. -/
theorem complexEulerClass_complexification_eq_neg_one_pow_smul_singularCup
    (o : VectorBundleOrientation F E (Fin (m + 1))) (hm : finrank ℝ F = m + 1)
    (hF : finrank ℂ (Complexification F) = m + 1) :
    complexEulerClass (Complexification F) (fun b ↦ ℂ ⊗[ℝ] E b) hF =
      (-1 : ℤ) ^ (m + 1).choose 2 •
        (TopCat.of B).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom (m + 1) (m + 1) (2 * m + 2) (by omega)
          (o.eulerClass hm) (o.eulerClass hm) := by
  have h' : m + 1 + (m + 1) = 2 * m + 1 + 1 := by omega
  have hk : finrank ℝ (F × F) = 2 * m + 1 + 1 := by rw [finrank_prod, hm, h']
  have hφ : Continuous fun v : TotalSpace (Complexification F) fun b ↦ ℂ ⊗[ℝ] E b ↦
      TotalSpace.mk' (F × F) (E := E ×ᵇ E) v.proj (complexificationEquivProd (E v.proj) v.snd) :=
    (complexificationTotalSpaceHomeomorphProd F E).continuous.congr fun v ↦ by simp
  have ho := map_reindex_complex_complexification o hm (by omega) h'
  rw [complexEulerClass_def, ← VectorBundleOrientation.eulerClass_reindex_prod o o hm hm h' hk]
  rcases Nat.even_or_odd ((m + 1).choose 2) with hs | hs
  · simp only [hs.neg_one_pow, one_smul] at ho ⊢
    exact VectorBundleOrientation.eulerClass_eq_of_fiberwise _ _ _ _ hφ ho
  · simp only [hs.neg_one_pow, one_smul, Module.Ray.neg_units_smul] at ho ⊢
    exact (VectorBundleOrientation.eulerClass_eq_neg_of_fiberwise _ _ _ _ hφ ho).trans
      (neg_one_zsmul _).symm

end Oriented

end TauCeti
