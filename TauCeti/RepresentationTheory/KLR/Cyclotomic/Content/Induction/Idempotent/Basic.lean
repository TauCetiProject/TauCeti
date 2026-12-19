/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.Induction.Basic
public import TauCeti.RepresentationTheory.KLR.Serre.Basic

/-!
# Cyclotomic induction through an idempotent of the final block

Let `E` be an idempotent of the quiver Hecke algebra `Rₘ` on `m` strands, so that `RₘE` is a
projective module. Placing `R^Λ(β)` on the first `β.degree` strands and `E` on the last `m`
strands gives the idempotent `ι(e(β) ⊗ E)` of `R^Λ(β + ν)` (cut down to total content `β + ν`),
and a unital algebra map from `R^Λ(β)` to its corner. Induction along this map is the functor

  `F_E : N ↦ R^Λ(β + ν) ι(e(β) ⊗ E) ⊗_(R^Λ(β)) N`

(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.idempotentInductionFunctor`). It is the functor
`F_P = R^Λ(β + ν)e(β, ν) ⊗_(R^Λ(β) ⊗ R(ν)) (- ⊠ P)` of Kang–Kashiwara attached to the projective
module `P = R(ν)E`, written without the outer tensor product. For `m = ν.degree` and
`E = e(ν)` it is ordinary cyclotomic induction
(`idempotentInductionFunctor_contentIdempotent`), and for `ν = mαᵢ` and `E = e(i^(m))` it is
divided-power induction (`idempotentInductionFunctor_dividedPowerIdempotent` in
`TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Induction`).

The functor `F_E` depends on `E` only through the module `RₘE`: a split complex
`RₘE₀ → RₘE₁ → RₘE₂` of principal left ideals, given by right multiplication with a contracting
homotopy, induces `F_(E₀)N × F_(E₂)N ≃ F_(E₁)N`, naturally in `N`
(`idempotentInductionProdEquiv`). Applied to the Serre decomposition
`P(j i⁽²⁾) ⊕ P(i⁽²⁾ j) ≅ P(iji)` for `a_ij = -1`
(`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`), this gives the categorified Serre relation for
cyclotomic induction (`serreInductionEquiv`):

  `F_(e(j i⁽²⁾)) N ⊕ F_(e(i⁽²⁾ j)) N ≅ F_(e(iji)) N`.

For `ν = 2αᵢ + αⱼ`, the three functors are the composites `Fᵢ^(2)Fⱼ`, `FⱼFᵢ^(2)` and `FᵢFⱼFᵢ` once
induction is known
to be transitive; that identification is not made here.

Everything holds over every commutative coefficient ring and for all parameters. The content
`ν` of the final block is arbitrary: when `E` has content other than `ν`, the cut-down
idempotent is zero and so is `F_E`.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4 and §6, for the functors `F_P` and the Serre relations.
* M. Khovanov and A. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Proposition 2.13.
-/

public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra

universe u₁ u₂ v

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} (P : Parameters A k) (Λ : I → ℕ) (β ν : I →₀ ℕ) {m : ℕ}

variable {E : QuiverHeckeAlgebra P m} (hE : IsIdempotentElem E)

/-- **Cyclotomic induction through an idempotent `E` of the final block**,
`F_E : N ↦ R^Λ(β + ν) ι(e(β) ⊗ E) ⊗_(R^Λ(β)) N`. This is Kang–Kashiwara's functor `F_P` for the
projective module `P = e(ν)RₘE = R(ν)E`. This equals `RₘE` when `e(ν)E = E`. -/
abbrev idempotentInductionFunctor :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ⥤
    ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner :=
  IsIdempotentElem.Induction.functor (hE.map (blockConcat (n := β.degree) P Λ β ν))
    (RingHomClass.toRingHom (idempotentInductionMap P Λ β ν hE))

/-- At the final content idempotent, induction agrees with ordinary cyclotomic induction. -/
theorem idempotentInductionFunctor_contentIdempotent :
    idempotentInductionFunctor.{u₁, u₂, v} P Λ β ν
        (isIdempotentElem_contentIdempotent (n := ν.degree) ν) =
      inductionFunctor P Λ β ν := by
  apply IsIdempotentElem.Induction.functor_congr
  exact val_idempotentInductionMap_contentIdempotent P Λ β ν

/-! ### Additivity along split complexes -/

variable {P β ν} {E₀ E₁ E₂ a₀ b₀ a₁ b₁ : QuiverHeckeAlgebra P m}
  (ha₀ : a₀ * E₁ = a₀) (hb₁ : b₁ * E₁ = b₁)
  (h₀ : a₀ * b₀ = E₀) (h₂ : b₁ * a₁ = E₂) (h₁ : b₀ * a₀ + a₁ * b₁ = E₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)

/-- The transported splitting and intertwining identities for cyclotomic induction. -/
structure BlockConcatSplitting
    (ha₀ : a₀ * E₁ = a₀) (hb₁ : b₁ * E₁ = b₁)
    (h₀ : a₀ * b₀ = E₀) (h₂ : b₁ * a₁ = E₂) (h₁ : b₀ * a₀ + a₁ * b₁ = E₁)
    (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0) : Prop where
  /-- The left splitting identity after block concatenation. -/
  left_split :
    blockConcat (n := β.degree) P Λ β ν a₀ * blockConcat (n := β.degree) P Λ β ν b₀ =
      blockConcat (n := β.degree) P Λ β ν E₀
  /-- The right splitting identity after block concatenation. -/
  right_split :
    blockConcat (n := β.degree) P Λ β ν b₁ * blockConcat (n := β.degree) P Λ β ν a₁ =
      blockConcat (n := β.degree) P Λ β ν E₂
  /-- The middle splitting identity after block concatenation. -/
  middle_split :
    blockConcat (n := β.degree) P Λ β ν b₀ * blockConcat (n := β.degree) P Λ β ν a₀ +
      blockConcat (n := β.degree) P Λ β ν a₁ * blockConcat (n := β.degree) P Λ β ν b₁ =
        blockConcat (n := β.degree) P Λ β ν E₁
  /-- The two transported differentials compose to zero. -/
  differential_sq :
    blockConcat (n := β.degree) P Λ β ν a₀ * blockConcat (n := β.degree) P Λ β ν a₁ = 0
  /-- The two transported homotopies compose to zero. -/
  homotopy_sq :
    blockConcat (n := β.degree) P Λ β ν b₁ * blockConcat (n := β.degree) P Λ β ν b₀ = 0
  /-- The left differential intertwines the induction maps. -/
  left_intertwining :
    ∀ x : (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner,
      (idempotentInductionMap P Λ β ν
        (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha) x).val *
      blockConcat (n := β.degree) P Λ β ν a₀ = blockConcat (n := β.degree) P Λ β ν a₀ *
        (idempotentInductionMap P Λ β ν
          (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁) x).val
  /-- The right homotopy intertwines the induction maps. -/
  right_intertwining :
    ∀ x : (isIdempotentElem_mkAlgHom_contentIdempotent
        (P := P) (n := β.degree) (Λ := Λ) β).Corner,
      (idempotentInductionMap P Λ β ν
        (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb) x).val *
      blockConcat (n := β.degree) P Λ β ν b₁ = blockConcat (n := β.degree) P Λ β ν b₁ *
        (idempotentInductionMap P Λ β ν
          (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁) x).val

/-- Block concatenation transports the split-complex identities and the two
intertwining identities for cyclotomic induction. -/
theorem blockConcat_splitting :
    BlockConcatSplitting (Λ := Λ) (β := β) (ν := ν) ha₀ hb₁ h₀ h₂ h₁ ha hb := by
  exact ⟨by rw [← map_mul, h₀], by rw [← map_mul, h₂],
    by rw [← map_mul, ← map_mul, ← map_add, h₁],
    by rw [← map_mul, ha, map_zero], by rw [← map_mul, hb, map_zero],
    val_idempotentInductionMap_mul_blockConcat Λ _ _
      ((mul_left_differential_of_splitting ha₀ h₀ h₁ ha).trans ha₀.symm),
    val_idempotentInductionMap_mul_blockConcat Λ _ _
      ((mul_right_homotopy_of_splitting hb₁ h₂ h₁ hb).trans hb₁.symm)⟩

include ha₀ hb₁ h₀ h₂ h₁ ha hb in
/-- **Induction through idempotents is additive.** A split complex `RₘE₀ → RₘE₁ → RₘE₂` of
principal left ideals, given by right multiplication by `a₀`, `a₁` with contracting homotopy `b₀`,
`b₁`, induces
`F_(E₀)N × F_(E₂)N ≃ F_(E₁)N`, `(x, z) ↦ x ι(e(β) ⊗ a₀) + z ι(e(β) ⊗ b₁)`, with inverse
`w ↦ (w ι(e(β) ⊗ b₀), w ι(e(β) ⊗ a₁))`. The seven hypotheses are
`a₀E₁ = a₀`, `b₁E₁ = b₁`, `a₀b₀ = E₀`, `b₁a₁ = E₂`, `b₀a₀ + a₁b₁ = E₁`,
`a₀a₁ = 0` and `b₁b₀ = 0`. In tensor formulas, `IsIdempotentElem.Induction.tmul`
projects its first argument onto the target principal left ideal. -/
def idempotentInductionProdEquiv
    (N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    ((idempotentInductionFunctor P Λ β ν (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).obj N ×
        (idempotentInductionFunctor P Λ β ν
          (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).obj N) ≃ₗ[
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner]
      (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁)).obj N :=
  IsIdempotentElem.Induction.prodEquiv (N := N)
    (a₀ := blockConcat P Λ β ν a₀) (b₀ := blockConcat P Λ β ν b₀)
    (a₁ := blockConcat P Λ β ν a₁) (b₁ := blockConcat P Λ β ν b₁)
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).left_split
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).right_split
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).middle_split
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).differential_sq
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).homotopy_sq
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).left_intertwining
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).right_intertwining

/-- The defining split-complex equivalence underlying cyclotomic induction. -/
theorem idempotentInductionProdEquiv_eq
    (N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb N =
  IsIdempotentElem.Induction.prodEquiv (N := N)
    (a₀ := blockConcat P Λ β ν a₀) (b₀ := blockConcat P Λ β ν b₀)
    (a₁ := blockConcat P Λ β ν a₁) (b₁ := blockConcat P Λ β ν b₁)
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).left_split
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).right_split
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).middle_split
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).differential_sq
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).homotopy_sq
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).left_intertwining
    (blockConcat_splitting Λ ha₀ hb₁ h₀ h₂ h₁ ha hb).right_intertwining :=
  (rfl)

include ha₀ hb₁ h₀ h₂ h₁ ha hb in
/-- The additivity equivalence sends `(b ⊗ n, b' ⊗ n')` to
`b ι(e(β) ⊗ a₀) ⊗ n + b' ι(e(β) ⊗ b₁) ⊗ n'`. -/
@[simp]
theorem idempotentInductionProdEquiv_apply_tmul
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b b' : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner) (n n' : N) :
    idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb N
        (IsIdempotentElem.Induction.tmul _ _ b n, IsIdempotentElem.Induction.tmul _ _ b' n') =
      IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν a₀) n +
        IsIdempotentElem.Induction.tmul _ _ (b' * blockConcat P Λ β ν b₁) n' :=
  (IsIdempotentElem.Induction.prodEquiv_apply _ _ _ _ _ _ _ _).trans
    (congrArg₂ (· + ·) (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _)
      (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _))

include ha₀ hb₁ h₀ h₂ h₁ ha hb in
/-- The equivalence on a pure tensor in the left summand. -/
@[simp]
theorem idempotentInductionProdEquiv_apply_tmul_left
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner) (n : N) :
    idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb N
        (IsIdempotentElem.Induction.tmul _ _ b n, 0) =
      IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν a₀) n := by
  have h := idempotentInductionProdEquiv_apply_tmul Λ ha₀ hb₁ h₀ h₂ h₁ ha hb b 0 n 0
  simp only [zero_mul, IsIdempotentElem.Induction.zero_tmul] at h
  exact h.trans (add_zero _)

include ha₀ hb₁ h₀ h₂ h₁ ha hb in
/-- The equivalence on a pure tensor in the right summand. -/
@[simp]
theorem idempotentInductionProdEquiv_apply_tmul_right
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner) (n : N) :
    idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb N
        (0, IsIdempotentElem.Induction.tmul _ _ b n) =
      IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν b₁) n := by
  have h := idempotentInductionProdEquiv_apply_tmul Λ ha₀ hb₁ h₀ h₂ h₁ ha hb 0 b 0 n
  simp only [zero_mul, IsIdempotentElem.Induction.zero_tmul] at h
  exact h.trans (zero_add _)

include ha₀ hb₁ h₀ h₂ h₁ ha hb in
/-- The inverse of the additivity equivalence sends `b ⊗ n` to
`(b ι(e(β) ⊗ b₀) ⊗ n, b ι(e(β) ⊗ a₁) ⊗ n)`. Each tensor projects its first
argument onto its target ideal, by right multiplication by `ι(e(β) ⊗ E₀)` or
`ι(e(β) ⊗ E₂)`, respectively. -/
@[simp]
theorem idempotentInductionProdEquiv_symm_apply_tmul
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner) (n : N) :
    (idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb N).symm
        (IsIdempotentElem.Induction.tmul _ _ b n) =
      (IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν b₀) n,
        IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν a₁) n) :=
  (IsIdempotentElem.Induction.prodEquiv_symm_apply _ _ _ _ _ _ _ _).trans
    (Prod.ext (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _)
      (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _))

include ha₀ hb₁ h₀ h₂ h₁ ha hb in
/-- The additivity equivalence is natural in the induced module. -/
theorem idempotentInductionFunctor_map_idempotentInductionProdEquiv
    {N N' : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner} (u : N ⟶ N')
    (x : (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).obj N ×
      (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).obj N) :
    (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle ha₀ hb₁ h₁)).map u
        (idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb N x) =
      idempotentInductionProdEquiv Λ ha₀ hb₁ h₀ h₂ h₁ ha hb N'
        ((idempotentInductionFunctor P Λ β ν
            (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).map u x.1,
          (idempotentInductionFunctor P Λ β ν
            (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).map u x.2) :=
  IsIdempotentElem.Induction.map_prodEquiv _ _ _ _ _ _ _ u.hom x

/-! ### The Serre decomposition of cyclotomic induction -/

variable (P β ν) {i j : I} in
/-- **The Serre decomposition of cyclotomic induction for `a_ij = -1`.** With the Serre
idempotents `E₀ = e(j i⁽²⁾)`, `E₁ = e(iji)` and `E₂ = e(i⁽²⁾ j)` on the three final strands
(`TauCeti.KLR.QuiverHeckeAlgebra.serreIdempotent`), there is an isomorphism, natural in `N`,

  `F_(E₀)N × F_(E₂)N ≃ F_(E₁)N`,

`(x, z) ↦ x ι(e(β) ⊗ d₀) + t_ij⁻¹ z ι(e(β) ⊗ η₁)`, the image under induction of the Serre
decomposition `P(j i⁽²⁾) ⊕ P(i⁽²⁾ j) ≅ P(iji)` (`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`).
The content `ν` of the final block is arbitrary; all three modules vanish unless
`ν = 2αᵢ + αⱼ`. Its tensor values and naturality are recorded below. -/
def serreInductionEquiv (ha : A.cartan i j = -1)
    (N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    ((idempotentInductionFunctor P Λ β ν (isIdempotentElem_serreIdempotent (P := P) i j 0)).obj N ×
        (idempotentInductionFunctor P Λ β ν
          (isIdempotentElem_serreIdempotent (P := P) i j 2)).obj N) ≃ₗ[
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner]
      (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent (P := P) i j 1)).obj N :=
  let ⟨hd₀, _, _, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  idempotentInductionProdEquiv Λ hd₀ hη₁ h₀ h₂ h₁ hdd hηη N

/-- The defining split-complex equivalence underlying the Serre specialization. -/
theorem serreInductionEquiv_eq (ha : A.cartan i j = -1)
    (N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    serreInductionEquiv P Λ β ν ha N =
  let ⟨hd₀, _, _, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  idempotentInductionProdEquiv Λ hd₀ hη₁ h₀ h₂ h₁ hdd hηη N :=
  (rfl)

section Serre

variable {i j : I} (ha : A.cartan i j = -1)

/-- On pure tensors, the Serre equivalence uses the differential and normalized homotopy. -/
@[simp]
theorem serreInductionEquiv_apply_tmul
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b b' : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner) (n n' : N) :
    serreInductionEquiv P Λ β ν ha N
        (IsIdempotentElem.Induction.tmul _ _ b n, IsIdempotentElem.Induction.tmul _ _ b' n') =
      IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν (serreDifferential P i j 0)) n +
        IsIdempotentElem.Induction.tmul _ _ (b' * blockConcat P Λ β ν
          (serreNormalizedHomotopy (P := P) ha 1)) n' := by
  obtain ⟨hd₀, _, _, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  exact idempotentInductionProdEquiv_apply_tmul Λ hd₀ hη₁ h₀ h₂ h₁ hdd hηη b b' n n'

/-- The equivalence on a pure tensor in the left summand. -/
@[simp]
theorem serreInductionEquiv_apply_tmul_left
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner) (n : N) :
    serreInductionEquiv P Λ β ν ha N
        (IsIdempotentElem.Induction.tmul _ _ b n, 0) =
      IsIdempotentElem.Induction.tmul _ _
        (b * blockConcat P Λ β ν (serreDifferential P i j 0)) n := by
  have h := serreInductionEquiv_apply_tmul Λ ha b 0 n 0
  simp only [zero_mul, IsIdempotentElem.Induction.zero_tmul] at h
  exact h.trans (add_zero _)

/-- The equivalence on a pure tensor in the right summand. -/
@[simp]
theorem serreInductionEquiv_apply_tmul_right
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner) (n : N) :
    serreInductionEquiv P Λ β ν ha N
        (0, IsIdempotentElem.Induction.tmul _ _ b n) =
        IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν
          (serreNormalizedHomotopy (P := P) ha 1)) n := by
  have h := serreInductionEquiv_apply_tmul Λ ha 0 b 0 n
  simp only [zero_mul, IsIdempotentElem.Induction.zero_tmul] at h
  exact h.trans (zero_add _)

/-- The inverse Serre equivalence uses the normalized homotopy and the second differential. -/
@[simp]
theorem serreInductionEquiv_symm_apply_tmul
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner) (n : N) :
    (serreInductionEquiv P Λ β ν ha N).symm (IsIdempotentElem.Induction.tmul _ _ b n) =
      (IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν
          (serreNormalizedHomotopy (P := P) ha 0)) n,
        IsIdempotentElem.Induction.tmul _ _
          (b * blockConcat P Λ β ν (serreDifferential P i j 1)) n) := by
  obtain ⟨hd₀, _, _, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  exact idempotentInductionProdEquiv_symm_apply_tmul Λ hd₀ hη₁ h₀ h₂ h₁ hdd hηη b n

/-- The Serre equivalence commutes with induction of module maps. -/
theorem idempotentInductionFunctor_map_serreInductionEquiv
    {N N' : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner} (u : N ⟶ N')
    (x : (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent (P := P) i j 0)).obj N ×
      (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent (P := P) i j 2)).obj N) :
    (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent (P := P) i j 1)).map u
        (serreInductionEquiv P Λ β ν ha N x) =
      serreInductionEquiv P Λ β ν ha N'
        ((idempotentInductionFunctor P Λ β ν
            (isIdempotentElem_serreIdempotent (P := P) i j 0)).map u x.1,
          (idempotentInductionFunctor P Λ β ν
            (isIdempotentElem_serreIdempotent (P := P) i j 2)).map u x.2) := by
  obtain ⟨hd₀, _, _, hη₁, h₀, h₂, h₁, hdd, hηη⟩ := serreSplitting (P := P) ha
  exact idempotentInductionFunctor_map_idempotentInductionProdEquiv Λ
    hd₀ hη₁ h₀ h₂ h₁ hdd hηη u x

end Serre

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
