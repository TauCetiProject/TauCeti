/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.FiveTerm
public import TauCeti.RingTheory.BlochGroup.PreBloch
import TauCeti.RingTheory.BlochGroup.BaseChange

/-!
# The Bloch–Wigner regulator on the rational pre-Bloch group

The Bloch–Wigner function `D = TauCeti.Polylog.blochWigner` satisfies the five-term relation
exactly (`TauCeti.Polylog.blochWigner_fiveTerm`), and it vanishes at `0` and `1`. It therefore
descends to a `ℚ`-linear map

```text
B₂(ℂ) = ℚ ⊗ P(ℂ) → ℝ,   [z]₂ ↦ D(z),
```

the *Bloch–Wigner regulator* on the rational pre-Bloch group of `ℂ`. Composing it with the map on
pre-Bloch groups induced by a complex embedding `σ : K →+* ℂ` of a field gives the
`σ`-coordinate `[x]₂ ↦ D(σ x)` of the regulator of `K`. Since `D(conj z) = -D(z)`, replacing `σ`
by its complex conjugate negates this coordinate, and a real embedding gives the zero coordinate.
The *embedding regulator* of `K` therefore keeps one coordinate for each complex infinite place
of `K`, computed at the embedding `InfinitePlace.embedding` chosen by Mathlib: it is a map

```text
B₂(K) → ℝ^{complex places of K},
```

and for a number field with `r₂` complex places its target is `ℝ^{r₂}`; over `ℚ` the target is
the zero space. The coordinate at a non-real complex embedding is, up to sign, one of these rows,
and the coordinate at a real embedding is zero, so a class lies in the kernel of the embedding
regulator exactly when `D` vanishes on its image under every complex embedding.

## Main definitions

* `TauCeti.preBloch.blochWignerDesc`: the `ℚ`-linear map `ℚ ⊗ P(ℂ) → ℝ`, `[z]₂ ↦ D(z)`.
* `TauCeti.preBloch.weightTwoRegulator K`: the embedding regulator
  `ℚ ⊗ P(K) → ℝ^{complex places of K}`, `[x]₂ ↦ (D(σ_w x))_w`.

## Main results

* `TauCeti.preBloch.blochWignerDesc_tmul_preBlochSymbol`,
  `TauCeti.preBloch.eq_blochWignerDesc_iff`: the value `q D(z)` on `q ⊗ [z]`, and the
  characterization of `blochWignerDesc` by its values on symbols.
* `TauCeti.preBloch.blochWignerDesc_comp_baseChange_map_comp`: compatibility of the coordinates
  with extension of scalars along a ring homomorphism.
* `TauCeti.preBloch.blochWignerDesc_comp_baseChange_map_starRingEnd_comp`,
  `TauCeti.preBloch.blochWignerDesc_comp_baseChange_map_conjugate`: conjugating an embedding
  negates its coordinate.
* `TauCeti.preBloch.blochWignerDesc_comp_baseChange_map_eq_zero_of_isReal`: a real embedding has
  the zero coordinate.
* `TauCeti.preBloch.weightTwoRegulator_apply_mk_of_embedding_eq`,
  `TauCeti.preBloch.weightTwoRegulator_apply_mk_of_embedding_eq_conjugate`: the row of the
  embedding regulator at the place of a non-real complex embedding `σ` is the coordinate at `σ`
  if `σ` is the selected embedding, and its negative if the conjugate of `σ` is;
  `TauCeti.preBloch.weightTwoRegulator_apply_mk_eq_or_eq_neg` combines the two cases.
* `TauCeti.preBloch.weightTwoRegulator_eq_zero_iff`: a class is in the kernel of the embedding
  regulator exactly when `D` vanishes on its image under every complex embedding.

## References

* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), §5.
* A. B. Goncharov, *Polylogarithms, regulators, and Arakelov motivic complexes*, J. Amer. Math.
  Soc. **18** (2005), §5.1 and §5.5.
-/

public section

noncomputable section

open TensorProduct NumberField
open scoped ComplexConjugate Ring

namespace TauCeti.preBloch

open Polylog

/-- `D` satisfies the five-term relation of the pre-Bloch group of `ℂ`, written with
`Ring.inverse`. -/
private theorem blochWigner_fiveTerm_ringInverse (x y : ℂ) (h : IsFiveTermAdmissible x y) :
    blochWigner x - blochWigner y + blochWigner (y * x⁻¹ʳ) -
        blochWigner ((1 - x⁻¹ʳ) * (1 - y⁻¹ʳ)⁻¹ʳ) + blochWigner ((1 - x) * (1 - y)⁻¹ʳ) = 0 := by
  obtain ⟨hx, -, hy, -⟩ := isFiveTermAdmissible_iff_ne.1 h
  simpa only [Ring.inverse_eq_inv', ← div_eq_mul_inv] using blochWigner_fiveTerm hx hy

/-- The **Bloch–Wigner regulator** on the rational pre-Bloch group of `ℂ`: the unique `ℚ`-linear
map `ℚ ⊗ P(ℂ) → ℝ` sending `[z]₂ = 1 ⊗ [z]` to the Bloch–Wigner dilogarithm `D(z)`
(`TauCeti.preBloch.blochWignerDesc_tmul_preBlochSymbol`,
`TauCeti.preBloch.eq_blochWignerDesc_iff`). It exists because `D` satisfies the five-term
relation. -/
def blochWignerDesc : ℚ ⊗[ℤ] preBloch ℂ →ₗ[ℚ] ℝ :=
  (liftOfFiveTerm blochWigner blochWigner_fiveTerm_ringInverse).toIntLinearMap.liftBaseChange ℚ

/-- `blochWignerDesc (q ⊗ [z]) = q D(z)` for every `z ∈ ℂ`, including `z = 0, 1`, where both sides
vanish. -/
@[simp]
theorem blochWignerDesc_tmul_preBlochSymbol (q : ℚ) (z : ℂ) :
    blochWignerDesc (q ⊗ₜ preBlochSymbol z) = q * blochWigner z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  rw [blochWignerDesc, LinearMap.liftBaseChange_tmul, AddMonoidHom.coe_toIntLinearMap,
    liftOfFiveTerm_preBlochSymbol_of_ne_zero _ _ (by simp) hz, Rat.smul_def]

/-- On the symbol `[z]₂ = 1 ⊗ [z]` the regulator is `D(z)`. -/
theorem blochWignerDesc_one_tmul_preBlochSymbol (z : ℂ) :
    blochWignerDesc (1 ⊗ₜ preBlochSymbol z) = blochWigner z := by
  simp

/-- `blochWignerDesc` is the only `ℚ`-linear map `ℚ ⊗ P(ℂ) → ℝ` with `[z]₂ ↦ D(z)`. -/
theorem eq_blochWignerDesc_iff {φ : ℚ ⊗[ℤ] preBloch ℂ →ₗ[ℚ] ℝ} :
    φ = blochWignerDesc ↔ ∀ z : ℂ, φ (1 ⊗ₜ preBlochSymbol z) = blochWigner z := by
  refine ⟨fun h z ↦ h ▸ blochWignerDesc_one_tmul_preBlochSymbol z,
    fun h ↦ tensor_hom_ext fun z _ ↦ ?_⟩
  rw [h, blochWignerDesc_one_tmul_preBlochSymbol]

section Embedding

variable {A B : Type*} [CommRing A] [CommRing B]

/-- The coordinate at a ring homomorphism `σ : B →+* ℂ` is compatible with extension of scalars
along `τ : A →+* B`: on `ℚ ⊗ P(A)` it is the coordinate at `σ ∘ τ`. -/
theorem blochWignerDesc_comp_baseChange_map_comp (σ : B →+* ℂ) (τ : A →+* B) :
    (blochWignerDesc ∘ₗ (map σ).toIntLinearMap.baseChange ℚ) ∘ₗ
        (map τ).toIntLinearMap.baseChange ℚ =
      blochWignerDesc ∘ₗ (map (σ.comp τ)).toIntLinearMap.baseChange ℚ := by
  rw [LinearMap.comp_assoc, ← baseChange_map_comp]

/-- Composing a ring homomorphism `σ : A →+* ℂ` with complex conjugation negates the corresponding
coordinate `[x]₂ ↦ D(σ x)`, since `D(conj z) = -D(z)`. -/
theorem blochWignerDesc_comp_baseChange_map_starRingEnd_comp (σ : A →+* ℂ) :
    blochWignerDesc ∘ₗ (map ((starRingEnd ℂ).comp σ)).toIntLinearMap.baseChange ℚ =
      -(blochWignerDesc ∘ₗ (map σ).toIntLinearMap.baseChange ℚ) := by
  refine tensor_hom_ext fun x hx ↦ ?_
  simp [map_preBlochSymbol _ hx]

end Embedding

section Field

variable {K : Type*} [Field K]

/-- A real embedding has the zero coordinate: `D` vanishes on the real line. -/
theorem blochWignerDesc_comp_baseChange_map_eq_zero_of_isReal {σ : K →+* ℂ}
    (hσ : ComplexEmbedding.IsReal σ) :
    blochWignerDesc ∘ₗ (map σ).toIntLinearMap.baseChange ℚ = 0 := by
  refine tensor_hom_ext fun x _ ↦ ?_
  have hx : conj (σ x) = σ x := by
    rw [← ComplexEmbedding.conjugate_coe_eq, ComplexEmbedding.isReal_iff.1 hσ]
  simp [blochWigner_eq_zero_of_im_eq_zero (Complex.conj_eq_iff_im.1 hx)]

/-- Replacing a complex embedding `σ` by its conjugate `ComplexEmbedding.conjugate σ` negates the
coordinate `[x]₂ ↦ D(σ x)`. -/
theorem blochWignerDesc_comp_baseChange_map_conjugate (σ : K →+* ℂ) :
    blochWignerDesc ∘ₗ (map (ComplexEmbedding.conjugate σ)).toIntLinearMap.baseChange ℚ =
      -(blochWignerDesc ∘ₗ (map σ).toIntLinearMap.baseChange ℚ) := by
  rw [ComplexEmbedding.conjugate, RingHom.star_def]
  exact blochWignerDesc_comp_baseChange_map_starRingEnd_comp σ

variable (K) in
/-- The **embedding regulator** of a field `K` in weight two: the `ℚ`-linear map
`ℚ ⊗ P(K) → ℝ^{complex places of K}` whose row at a complex place `w` is
`[x]₂ ↦ D(σ_w x)`, for the embedding `σ_w = w.embedding` that Mathlib selects among the two
conjugate embeddings defining `w`
(`TauCeti.preBloch.weightTwoRegulator_tmul_preBlochSymbol_apply`). The rows at the real places,
which would vanish, are omitted; the coordinate at the other embedding of `w` is the negated row
(`TauCeti.preBloch.weightTwoRegulator_apply_mk_of_embedding_eq_conjugate`). -/
def weightTwoRegulator :
    ℚ ⊗[ℤ] preBloch K →ₗ[ℚ] ({w : InfinitePlace K // w.IsComplex} → ℝ) :=
  LinearMap.pi fun w ↦ blochWignerDesc ∘ₗ (map w.val.embedding).toIntLinearMap.baseChange ℚ

/-- The row of the embedding regulator at a complex place `w` is the coordinate at its selected
embedding `w.embedding`. -/
theorem weightTwoRegulator_apply (b : ℚ ⊗[ℤ] preBloch K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    weightTwoRegulator K b w =
      blochWignerDesc ((map w.val.embedding).toIntLinearMap.baseChange ℚ b) := by
  rw [weightTwoRegulator, LinearMap.pi_apply, LinearMap.comp_apply]

/-- The row of the embedding regulator at a complex place `w` on `q ⊗ [x]` is `q D(σ_w x)`. -/
@[simp]
theorem weightTwoRegulator_tmul_preBlochSymbol_apply (q : ℚ) (x : K)
    (w : {w : InfinitePlace K // w.IsComplex}) :
    weightTwoRegulator K (q ⊗ₜ preBlochSymbol x) w = q * blochWigner (w.val.embedding x) := by
  simp [weightTwoRegulator_apply]

/-- The row of the embedding regulator at the place of a complex embedding `σ` is the coordinate at
`σ` when `σ` is the embedding selected for that place. -/
theorem weightTwoRegulator_apply_mk_of_embedding_eq {σ : K →+* ℂ}
    (hσ : (InfinitePlace.mk σ).IsComplex) (h : (InfinitePlace.mk σ).embedding = σ)
    (b : ℚ ⊗[ℤ] preBloch K) :
    weightTwoRegulator K b ⟨InfinitePlace.mk σ, hσ⟩ =
      blochWignerDesc ((map σ).toIntLinearMap.baseChange ℚ b) := by
  rw [weightTwoRegulator_apply, h]

/-- The row of the embedding regulator at the place of a complex embedding `σ` is the negative of
the coordinate at `σ` when the conjugate of `σ` is the embedding selected for that place. -/
theorem weightTwoRegulator_apply_mk_of_embedding_eq_conjugate {σ : K →+* ℂ}
    (hσ : (InfinitePlace.mk σ).IsComplex)
    (h : (InfinitePlace.mk σ).embedding = ComplexEmbedding.conjugate σ) (b : ℚ ⊗[ℤ] preBloch K) :
    weightTwoRegulator K b ⟨InfinitePlace.mk σ, hσ⟩ =
      -blochWignerDesc ((map σ).toIntLinearMap.baseChange ℚ b) := by
  rw [weightTwoRegulator_apply, h]
  exact congr($(blochWignerDesc_comp_baseChange_map_conjugate σ) b)

/-- **Change of representative.** The coordinate at a non-real complex embedding `σ` is, up to
sign, the row of the embedding regulator at the place of `σ`; the sign is given by
`TauCeti.preBloch.weightTwoRegulator_apply_mk_of_embedding_eq` and
`TauCeti.preBloch.weightTwoRegulator_apply_mk_of_embedding_eq_conjugate`. -/
theorem weightTwoRegulator_apply_mk_eq_or_eq_neg (σ : K →+* ℂ) (hσ : (InfinitePlace.mk σ).IsComplex)
    (b : ℚ ⊗[ℤ] preBloch K) :
    weightTwoRegulator K b ⟨InfinitePlace.mk σ, hσ⟩ =
        blochWignerDesc ((map σ).toIntLinearMap.baseChange ℚ b) ∨
      weightTwoRegulator K b ⟨InfinitePlace.mk σ, hσ⟩ =
        -blochWignerDesc ((map σ).toIntLinearMap.baseChange ℚ b) :=
  (InfinitePlace.embedding_mk_eq σ).imp (weightTwoRegulator_apply_mk_of_embedding_eq hσ · b)
    (weightTwoRegulator_apply_mk_of_embedding_eq_conjugate hσ · b)

/-- A class lies in the kernel of the embedding regulator exactly when `D` vanishes on its image
under every complex embedding. -/
theorem weightTwoRegulator_eq_zero_iff {b : ℚ ⊗[ℤ] preBloch K} :
    weightTwoRegulator K b = 0 ↔
      ∀ σ : K →+* ℂ, blochWignerDesc ((map σ).toIntLinearMap.baseChange ℚ b) = 0 := by
  refine ⟨fun h σ ↦ ?_, fun h ↦ funext fun w ↦ (weightTwoRegulator_apply b w).trans (h _)⟩
  by_cases hσ : ComplexEmbedding.IsReal σ
  · exact congr($(blochWignerDesc_comp_baseChange_map_eq_zero_of_isReal hσ) b)
  have hw : (InfinitePlace.mk σ).IsComplex := ⟨σ, hσ, rfl⟩
  have h0 : weightTwoRegulator K b ⟨_, hw⟩ = 0 := congr_fun h _
  rcases weightTwoRegulator_apply_mk_eq_or_eq_neg σ hw b with e | e <;> linarith

end Field

end TauCeti.preBloch
