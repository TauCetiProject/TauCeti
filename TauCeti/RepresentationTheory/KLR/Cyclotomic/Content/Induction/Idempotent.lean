/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Content.DividedPower.Induction
public import TauCeti.RepresentationTheory.KLR.Serre.Basic
public import TauCeti.RingTheory.Morita.Corner.Induction.Decomposition

/-!
# Cyclotomic induction through an idempotent of the final block

Let `E` be an idempotent of the quiver Hecke algebra `Rₘ` on `m` strands, so that `RₘE` is a
projective module. Placing `R^Λ(β)` on the first `β.degree` strands and `E` on the last `m`
strands gives the idempotent `ι(e(β) ⊗ E)` of `R^Λ(β + ν)` (cut down to total content `β + ν`),
and a unital algebra map from `R^Λ(β)` to its corner. Induction along this map is the functor

  `F_E : N ↦ R^Λ(β + ν) ι(e(β) ⊗ E) ⊗_(R^Λ(β)) N`

(`TauCeti.KLR.CyclotomicQuiverHeckeAlgebra.idempotentInductionFunctor`). It is the functor
`F_P = R^Λ(β + ν)e(β, ν) ⊗_(R^Λ(β) ⊗ R(ν)) (- ⊠ P)` of Kang–Kashiwara attached to the projective
module `P = R(ν)E`, written without the outer tensor product. For `E = e(ν)` it is ordinary
cyclotomic induction (`blockConcat_contentIdempotent`), and for `E = e(i^(m))` it is
divided-power induction (`blockConcat_dividedPowerIdempotent`).

The functor `F_E` depends on `E` only through the module `RₘE`: a split complex
`RₘE₀ → RₘE₁ → RₘE₂` of principal left ideals, given by right multiplication with a contracting
homotopy, induces `F_(E₀)N × F_(E₂)N ≃ F_(E₁)N`, naturally in `N`
(`idempotentInductionProdEquiv`). Applied to the Serre decomposition
`P(j i⁽²⁾) ⊕ P(i⁽²⁾ j) ≅ P(iji)` for `a_ij = -1`
(`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`), this gives the categorified Serre relation for
cyclotomic induction (`serreInductionEquiv`):

  `F_(e(j i⁽²⁾)) N ⊕ F_(e(i⁽²⁾ j)) N ≅ F_(e(iji)) N`.

The three functors are the composites `Fᵢ^(2)Fⱼ`, `FⱼFᵢ^(2)` and `FᵢFⱼFᵢ` once induction is known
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

/-! ### Concatenation with a fixed initial content -/

/-- The non-unital algebra map `z ↦ ι(e(β) ⊗ z)` from the quiver Hecke algebra on `m` strands to
the cyclotomic algebra of total content `β + ν`: the content projection `e(β)` on the first
`β.degree` strands, `z` on the last `m` strands, cut down by `e(β + ν)`. -/
def blockConcat :
    QuiverHeckeAlgebra P m →ₙₐ[k] (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner where
  toFun z := (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
      (initialBlockMap P Λ β.degree (β.degree + m) (by omega) (mkAlgHom (contentIdempotent β))) *
    (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν)) (finalBlockMap P Λ β.degree m z)
  map_smul' c z := by simp [mul_smul_comm]
  map_zero' := by simp
  map_add' z w := by simp [mul_add]
  map_mul' z w := by
    -- `a = ι(e(β) ⊗ 1)` is idempotent and commutes with the final block, so
    -- `(a ι(1 ⊗ z)) (a ι(1 ⊗ w)) = a ι(1 ⊗ zw)`.
    set C := (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree + m) (Λ := Λ)
      (β + ν)).compressAlgHom k (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
    set a := C (initialBlockMap P Λ β.degree (β.degree + m) (by omega)
      (mkAlgHom (contentIdempotent β)))
    have hc : Commute (C (finalBlockMap P Λ β.degree m z)) a :=
      ((commute_initialBlockMap_finalBlockMap P Λ _ _ _ _).map C).symm
    have hi : IsIdempotentElem a :=
      (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (Λ := Λ) β).map
        (C.comp (initialBlockMap P Λ β.degree (β.degree + m) (by omega)))
    rw [map_mul, map_mul, mul_assoc a, ← mul_assoc (C (finalBlockMap P Λ β.degree m z)) a,
      hc.eq, mul_assoc a, ← mul_assoc a a, hi.eq]

/-- `ι(e(β) ⊗ z)` is the compression of the cyclotomic concatenation of `e(β)` and `z`. -/
theorem blockConcat_apply (z : QuiverHeckeAlgebra P m) :
    blockConcat P Λ β ν z =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (concat P Λ β.degree m (mkAlgHom (contentIdempotent β) ⊗ₜ[k] z)) := by
  -- After splitting the concatenation, both sides are the defining product of `blockConcat`.
  rw [concat_tmul, map_mul]
  rfl

/-- `ι(e(β) ⊗ E)` is idempotent for every idempotent `E`. -/
theorem isIdempotentElem_blockConcat {E : QuiverHeckeAlgebra P m} (hE : IsIdempotentElem E) :
    IsIdempotentElem (blockConcat P Λ β ν E) := by
  simp only [IsIdempotentElem, ← map_mul, hE.eq]

/-- For the content projection `e(ν)` of the final block, `ι(e(β) ⊗ e(ν))` is the block
projection `e(β, ν)` of cyclotomic induction. -/
theorem blockConcat_contentIdempotent :
    blockConcat P Λ β ν (contentIdempotent (P := P) (n := ν.degree) ν) =
      contentConcatIdempotent P Λ β.degree ν.degree β ν := by
  rw [blockConcat_apply, contentConcatIdempotent_def, concatIdempotent_eq_concat]

/-- For the divided-power idempotent `e(i^(m))`, `ι(e(β) ⊗ e(i^(m)))` is the divided-power
block projection `e(β, i^(m))` of divided-power induction. -/
theorem blockConcat_dividedPowerIdempotent (i : I) (m : ℕ) :
    blockConcat P Λ β (Finsupp.single i m)
        (dividedPowerIdempotent P (Finsupp.single i m).degree i) =
      contentDividedPowerConcatIdempotent P Λ β i m := by
  rw [blockConcat_apply, ← compressAlgHom_dividedPowerConcatIdempotent,
    dividedPowerConcatIdempotent_eq_concat]

/-! ### Induction through an idempotent -/

variable {E : QuiverHeckeAlgebra P m} (hE : IsIdempotentElem E)

/-- The unital action of `R^Λ(β)` on the first strands of the corner of `ι(e(β) ⊗ E)`:
`x ↦ ι(x ⊗ E)`. -/
def idempotentInductionMap :
    (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner →ₐ[k]
      (isIdempotentElem_blockConcat P Λ β ν hE).Corner :=
  (isIdempotentElem_mkAlgHom_contentIdempotent β).cornerAlgHomMul
    (hE.map (((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).comp (finalBlockMap P Λ β.degree m)))
    (((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
      (isMulCentral_mkAlgHom_contentIdempotent (β + ν))).comp
        (initialBlockMap P Λ β.degree (β.degree + m) (by omega)))
    (fun x ↦ (commute_initialBlockMap_finalBlockMap P Λ _ _ x E).map
      ((isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))))

/-- The action of `x ∈ R^Λ(β)` is the compression of the concatenation `ι(x ⊗ E)`. -/
@[simp]
theorem val_idempotentInductionMap_apply
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β ν hE x).val =
      (isIdempotentElem_mkAlgHom_contentIdempotent (β + ν)).compressAlgHom k
        (isMulCentral_mkAlgHom_contentIdempotent (β + ν))
        (concat P Λ β.degree m (x.val ⊗ₜ[k] E)) := by
  rw [concat_tmul, map_mul]
  exact IsIdempotentElem.val_cornerAlgHomMul_apply _ _ _ _ x

/-- For `E = e(ν)` the action is that of ordinary cyclotomic induction. -/
theorem val_idempotentInductionMap_contentIdempotent
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β ν (isIdempotentElem_contentIdempotent (n := ν.degree) ν) x).val =
      (contentInductionMap P Λ β.degree ν.degree β ν x).val := by
  rw [val_idempotentInductionMap_apply, val_contentInductionMap_apply,
    val_contentInitialBlockMap_apply, concat_tmul]

/-- For `E = e(i^(m))` the action is that of cyclotomic divided-power induction. -/
theorem val_idempotentInductionMap_dividedPowerIdempotent (i : I) (m : ℕ)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β (Finsupp.single i m)
        (isIdempotentElem_dividedPowerIdempotent P (Finsupp.single i m).degree i) x).val =
      (contentDividedPowerInductionMap P Λ β i m x).val := by
  rw [val_idempotentInductionMap_apply, val_contentDividedPowerInductionMap_apply,
    val_dividedPowerInitialBlockMap_apply]

/-- **Cyclotomic induction through an idempotent `E` of the final block**,
`F_E : N ↦ R^Λ(β + ν) ι(e(β) ⊗ E) ⊗_(R^Λ(β)) N`. This is Kang–Kashiwara's functor `F_P` for the
projective module `P = RₘE`. -/
abbrev idempotentInductionFunctor :
    ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner ⥤
    ModuleCat.{max u₁ u₂ v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner :=
  IsIdempotentElem.Induction.functor (isIdempotentElem_blockConcat P Λ β ν hE)
    (RingHomClass.toRingHom (idempotentInductionMap P Λ β ν hE))

/-! ### Additivity along split complexes -/

variable {P β ν} in
/-- Right multiplication by `ι(e(β) ⊗ z)` intertwines the actions of `R^Λ(β)` through `E` and
`E'` as soon as `E z = z = z E'`. -/
theorem val_idempotentInductionMap_mul_blockConcat {E' z : QuiverHeckeAlgebra P m}
    (hE' : IsIdempotentElem E') (hl : E * z = z) (hr : z * E' = z)
    (x : (isIdempotentElem_mkAlgHom_contentIdempotent (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    (idempotentInductionMap P Λ β ν hE x).val * blockConcat P Λ β ν z =
      blockConcat P Λ β ν z * (idempotentInductionMap P Λ β ν hE' x).val := by
  simp only [val_idempotentInductionMap_apply, blockConcat_apply, ← map_mul,
    Algebra.TensorProduct.tmul_mul_tmul, IsIdempotentElem.corner_val_mul,
    IsIdempotentElem.mul_corner_val, hl, hr]

variable {P β ν} {E₀ E₁ E₂ a₀ b₀ a₁ b₁ : QuiverHeckeAlgebra P m}
  (ha₀ : a₀ * E₁ = a₀) (hb₀ : b₀ * E₀ = b₀) (ha₁ : a₁ * E₂ = a₁) (hb₁ : b₁ * E₁ = b₁)
  (h₀ : a₀ * b₀ = E₀) (h₂ : b₁ * a₁ = E₂) (h₁ : b₀ * a₀ + a₁ * b₁ = E₁)
  (ha : a₀ * a₁ = 0) (hb : b₁ * b₀ = 0)

include ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb in
/-- **Induction through idempotents is additive.** A split complex `RₘE₀ → RₘE₁ → RₘE₂` of
principal left ideals, given by right multiplication by `a₀`, `a₁` with contracting homotopy `b₀`,
`b₁` (the hypotheses of `TauCeti.prodSpanSingletonLinearEquiv`), induces
`F_(E₀)N × F_(E₂)N ≃ F_(E₁)N`, `(x, z) ↦ x ι(e(β) ⊗ a₀) + z ι(e(β) ⊗ b₁)`, with inverse
`w ↦ (w ι(e(β) ⊗ b₀), w ι(e(β) ⊗ a₁))`. -/
def idempotentInductionProdEquiv
    (N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    ((idempotentInductionFunctor P Λ β ν (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).obj N ×
        (idempotentInductionFunctor P Λ β ν
          (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).obj N) ≃ₗ[
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner]
      (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle hb₀ ha₁ h₀ h₂ h₁ ha hb)).obj N :=
  IsIdempotentElem.Induction.prodEquiv (N := N)
    (a₀ := blockConcat P Λ β ν a₀) (b₀ := blockConcat P Λ β ν b₀)
    (a₁ := blockConcat P Λ β ν a₁) (b₁ := blockConcat P Λ β ν b₁)
    (by rw [← map_mul, h₀]) (by rw [← map_mul, h₂]) (by rw [← map_mul, ← map_mul, ← map_add, h₁])
    (by rw [← map_mul, ha, map_zero]) (by rw [← map_mul, hb, map_zero])
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      (mul_left_differential_of_splitting ha₀ h₀ h₁ ha) ha₀)
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      (mul_left_homotopy_of_splitting hb₀ h₀ h₁ hb) hb₀)
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      (mul_right_differential_of_splitting ha₁ h₂ h₁ ha) ha₁)
    (val_idempotentInductionMap_mul_blockConcat Λ _ _
      (mul_right_homotopy_of_splitting hb₁ h₂ h₁ hb) hb₁)

include ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb in
/-- The additivity equivalence sends `(b ⊗ n, b' ⊗ n')` to
`b ι(e(β) ⊗ a₀) ⊗ n + b' ι(e(β) ⊗ b₁) ⊗ n'`. -/
@[simp]
theorem idempotentInductionProdEquiv_apply_tmul
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b b' : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner) (n n' : N) :
    idempotentInductionProdEquiv Λ ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb N
        (IsIdempotentElem.Induction.tmul _ _ b n, IsIdempotentElem.Induction.tmul _ _ b' n') =
      IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν a₀) n +
        IsIdempotentElem.Induction.tmul _ _ (b' * blockConcat P Λ β ν b₁) n' :=
  (IsIdempotentElem.Induction.prodEquiv_apply _ _ _ _ _ _ _ _ _ _).trans
    (congrArg₂ (· + ·) (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _)
      (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _))

include ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb in
/-- The inverse of the additivity equivalence sends `b ⊗ n` to
`(b ι(e(β) ⊗ b₀) ⊗ n, b ι(e(β) ⊗ a₁) ⊗ n)`. -/
@[simp]
theorem idempotentInductionProdEquiv_symm_apply_tmul
    {N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner}
    (b : (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree + m) (Λ := Λ) (β + ν)).Corner) (n : N) :
    (idempotentInductionProdEquiv Λ ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb N).symm
        (IsIdempotentElem.Induction.tmul _ _ b n) =
      (IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν b₀) n,
        IsIdempotentElem.Induction.tmul _ _ (b * blockConcat P Λ β ν a₁) n) :=
  (IsIdempotentElem.Induction.prodEquiv_symm_apply _ _ _ _ _ _ _ _ _ _).trans
    (Prod.ext (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _)
      (IsIdempotentElem.Induction.mapCorner_tmul _ _ _ _))

include ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb in
/-- The additivity equivalence is natural in the induced module. -/
theorem idempotentInductionFunctor_map_idempotentInductionProdEquiv
    {N N' : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner} (u : N ⟶ N')
    (x : (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).obj N ×
      (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).obj N) :
    (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_of_splitting_middle hb₀ ha₁ h₀ h₂ h₁ ha hb)).map u
        (idempotentInductionProdEquiv Λ ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb N x) =
      idempotentInductionProdEquiv Λ ha₀ hb₀ ha₁ hb₁ h₀ h₂ h₁ ha hb N'
        ((idempotentInductionFunctor P Λ β ν
            (isIdempotentElem_of_splitting_left ha₀ h₀ h₁ ha)).map u x.1,
          (idempotentInductionFunctor P Λ β ν
            (isIdempotentElem_of_splitting_right hb₁ h₂ h₁ hb)).map u x.2) :=
  IsIdempotentElem.Induction.map_prodEquiv _ _ _ _ _ _ _ _ _ u.hom x

/-! ### The Serre decomposition of cyclotomic induction -/

variable (P β ν) {i j : I} in
/-- **The Serre decomposition of cyclotomic induction for `a_ij = -1`.** With the Serre
idempotents `E₀ = e(j i⁽²⁾)`, `E₁ = e(iji)` and `E₂ = e(i⁽²⁾ j)` on the three final strands
(`TauCeti.KLR.QuiverHeckeAlgebra.serreIdempotent`), there is an isomorphism, natural in `N`,

  `F_(E₀)N × F_(E₂)N ≃ F_(E₁)N`,

`(x, z) ↦ x ι(e(β) ⊗ d₀) + t_ij⁻¹ z ι(e(β) ⊗ η₁)`, the image under induction of the Serre
decomposition `P(j i⁽²⁾) ⊕ P(i⁽²⁾ j) ≅ P(iji)` (`TauCeti.KLR.QuiverHeckeAlgebra.serreEquiv`).
The content `ν` of the final block is arbitrary; all three modules vanish unless
`ν = 2αᵢ + αⱼ`. Its values are computed by the lemmas about `idempotentInductionProdEquiv`. -/
abbrev serreInductionEquiv (ha : A.cartan i j = -1)
    (N : ModuleCat.{v} (isIdempotentElem_mkAlgHom_contentIdempotent
      (P := P) (n := β.degree) (Λ := Λ) β).Corner) :
    ((idempotentInductionFunctor P Λ β ν (isIdempotentElem_serreIdempotent (P := P) i j 0)).obj N ×
        (idempotentInductionFunctor P Λ β ν
          (isIdempotentElem_serreIdempotent (P := P) i j 2)).obj N) ≃ₗ[
        (isIdempotentElem_mkAlgHom_contentIdempotent
          (P := P) (n := β.degree + 3) (Λ := Λ) (β + ν)).Corner]
      (idempotentInductionFunctor P Λ β ν
        (isIdempotentElem_serreIdempotent (P := P) i j 1)).obj N :=
  idempotentInductionProdEquiv Λ (a₀ := serreDifferential P i j 0)
    (b₀ := -((↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) • serreHomotopy P i j 0))
    (a₁ := serreDifferential P i j 1)
    (b₁ := (↑(P.t i j (A.ne_of_cartan_eq_neg_one ha))⁻¹ : k) • serreHomotopy P i j 1)
    (serreDifferential_zero_mul_serreIdempotent_one i j)
    (by rw [neg_mul, smul_mul_assoc, serreHomotopy_zero_mul_serreIdempotent_zero])
    (serreDifferential_one_mul_serreIdempotent_two i j)
    (by rw [smul_mul_assoc, serreHomotopy_one_mul_serreIdempotent_one])
    (by simp [serreDifferential_zero_mul_serreHomotopy_zero ha, smul_smul])
    (by simp [serreHomotopy_one_mul_serreDifferential_one ha, smul_smul])
    (by simp [serreDifferential_one_mul_serreHomotopy_one ha, smul_smul])
    (serreDifferential_zero_mul_serreDifferential_one i j)
    (by simp [serreHomotopy_one_mul_serreHomotopy_zero]) N

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
