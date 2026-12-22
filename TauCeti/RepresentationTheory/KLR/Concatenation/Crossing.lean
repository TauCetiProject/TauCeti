/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Concatenation.LastColor

/-!
# Crossing last-colour induction and restriction

For every pair of colours, the cut crossing defines the natural transformation
`FⱼEᵢ → EᵢFⱼ`. Its value on pure tensors is `b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v`.
The construction uses only the presentation relations and corner induction.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, Invent. Math. **190** (2012), proof of Theorem 5.1.
-/

public section

noncomputable section

open CategoryTheory MulOpposite
open scoped TensorProduct Pointwise

universe u₁ u₂ v

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup Equiv Equiv.Perm

variable {I : Type u₁} {k : Type u₂} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k}

variable {n : ℕ} {i j : I}

section Forward

/-- The algebraic identity behind the semilinearity of the Mackey map. -/
private theorem lastColorIdempotent_mul_psi_mul_blockMap (a : QuiverHeckeAlgebra P n) :
    lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩ *
        blockMap P 0 (n + 1) (n + 1 + 1) (by omega) (blockMap P 0 n (n + 1) (by omega) a) *
          lastColorIdempotent P (n + 1) j =
      blockMap P 0 (n + 1) (n + 1 + 1) (by omega)
          (blockMap P 0 n (n + 1) (by omega) a * lastColorIdempotent P n j) *
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩) *
          lastColorIdempotent P (n + 1) j := by
  have hc := commute_blockMap_lastColorIdempotent (n := n + 1)
    (blockMap P 0 n (n + 1) (by omega) a) i
  rw [map_mul, blockMap_lastColorIdempotent, blockMap_blockMap]
  rw [blockMap_blockMap] at hc
  simp only [Nat.zero_add] at hc ⊢
  rw [mul_assoc (lastColorIdempotent P (n + 1) i), ← (commute_blockMap_psi_last a).eq, ← mul_assoc,
    ← hc.eq]
  have h₁ : Commute (blockMap P n 1 (n + 1 + 1) (by omega) (e fun _ ↦ j))
      (lastColorIdempotent P (n + 1) i) := by
    rw [lastColorIdempotent_def]
    exact commute_blockMap (a := n) (b := n + 1) (n := 1) (n' := 1) (by omega) (by omega)
      (by omega) _ _
  simp only [mul_assoc]
  rw [h₁.left_comm, ← mul_assoc (blockMap P n 1 (n + 1 + 1) _ _), blockMap_e_mul_psi_last,
    mul_assoc, ← lastColorIdempotent_def, (isIdempotentElem_lastColorIdempotent P (n + 1) j).eq]

variable (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)))

variable (j) in
/-- `FⱼM = Rₙ₊₂ e(n + 1, j) ⊗_{Rₙ₊₁} M`, as a module. -/
private abbrev IndM : ModuleCat.{max u₁ u₂ v} (QuiverHeckeAlgebra P (n + 1 + 1)) :=
  ModuleCat.of _ (IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P (n + 1) j)
    (lastColorMap P (n + 1) j).toRingHom M)

variable (i j) in
/-- The element `e(n + 1, i) ψₙ ⊗ v` of `EᵢFⱼM`, for `v ∈ EᵢM`. -/
private def mackeyMapAux (v : (colorRestrictionFunctor P n i).obj M) :
    (colorRestrictionFunctor P (n + 1) i).obj (IndM j M) :=
  colorRestrictionMk (M := IndM j M)
    (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
      (lastColorMap P (n + 1) j).toRingHom
      (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩) (colorRestrictionInclusion P n i M v))
    (by
      rw [IsIdempotentElem.Induction.smul_tmul, ← mul_assoc,
        (isIdempotentElem_lastColorIdempotent P (n + 1) i).eq])

private theorem colorRestrictionInclusion_mackeyMapAux
    (v : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i _ (mackeyMapAux i j M v) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom
        (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩)
        (colorRestrictionInclusion P n i M v) :=
  colorRestrictionInclusion_colorRestrictionMk _ _

variable (i j) in
/-- The `Rₙ`-semilinear map `v ↦ e(n + 1, i) ψₙ ⊗ v` from `EᵢM` into the piece `e(n, j)EᵢFⱼM`. -/
private def mackeyMapGen :
    (colorRestrictionFunctor P n i).obj M →ₛₗ[(lastColorMap P n j).toRingHom]
      ↥(lastColorIdempotent P n j •
        (⊤ : Submodule ℤ ((colorRestrictionFunctor P (n + 1) i).obj (IndM j M)))) where
  toFun v := ⟨mackeyMapAux i j M v,
    (isIdempotentElem_lastColorIdempotent P n j).mem_smul_top_iff_smul_eq_self.mpr (by
      ext
      rw [colorRestrictionInclusion_smul, colorRestrictionInclusion_mackeyMapAux,
        IsIdempotentElem.Induction.smul_tmul]
      refine IsIdempotentElem.Induction.tmul_eq_tmul_of_mul_eq _ ?_
      have h := lastColorIdempotent_mul_psi_mul_blockMap (P := P) (n := n) (i := i) (j := j) 1
      rw [map_one, map_one, one_mul, mul_one] at h
      rw [h])⟩
  map_add' v w := Subtype.ext (by
    ext
    dsimp only
    rw [Submodule.coe_add, map_add, colorRestrictionInclusion_mackeyMapAux,
      colorRestrictionInclusion_mackeyMapAux, colorRestrictionInclusion_mackeyMapAux, map_add,
      IsIdempotentElem.Induction.tmul_add])
  map_smul' a v := Subtype.ext (by
    ext
    rw [IsIdempotentElem.Corner.coe_smul]
    dsimp only
    rw [colorRestrictionInclusion_smul,
      colorRestrictionInclusion_mackeyMapAux, colorRestrictionInclusion_mackeyMapAux,
      colorRestrictionInclusion_smul, IsIdempotentElem.Induction.tmul_smul,
      IsIdempotentElem.Induction.smul_tmul]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, val_lastColorMap_apply]
    refine IsIdempotentElem.Induction.tmul_eq_tmul_of_mul_eq _ ?_
    simpa only [mul_assoc, (isIdempotentElem_lastColorIdempotent P (n + 1) j).eq] using
      lastColorIdempotent_mul_psi_mul_blockMap (i := i) (j := j) a)

variable (i j) in
/-- **The Mackey map** `FⱼEᵢM → EᵢFⱼM`, `b ⊗ v ↦ b e(n + 1, i) ψₙ ⊗ v`. -/
private def mackeyHom :
    IsIdempotentElem.Induction (isIdempotentElem_lastColorIdempotent P n j)
        (lastColorMap P n j).toRingHom ((colorRestrictionFunctor P n i).obj M) →ₗ[
          QuiverHeckeAlgebra P (n + 1)] (colorRestrictionFunctor P (n + 1) i).obj (IndM j M) :=
  IsIdempotentElem.Induction.lift (mackeyMapGen i j M)

private theorem colorRestrictionInclusion_mackeyHom_tmul (b : QuiverHeckeAlgebra P (n + 1))
    (w : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i _ (mackeyHom i j M
        (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
          (lastColorMap P n j).toRingHom b w)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega) b *
          (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩))
        (colorRestrictionInclusion P n i M w) := by
  rw [mackeyHom, IsIdempotentElem.Induction.lift_tmul, colorRestrictionInclusion_smul]
  dsimp only [mackeyMapGen, LinearMap.coe_mk, AddHom.coe_mk]
  rw [colorRestrictionInclusion_mackeyMapAux, IsIdempotentElem.Induction.smul_tmul]

variable (P n i j) in
/-- The crossing natural transformation `FⱼEᵢ → EᵢFⱼ`, valid for all colours. -/
def colorRestrictionCompColorInductionHom :
    colorRestrictionFunctor.{u₁, u₂, v} P n i ⋙ colorInductionFunctor P n j ⟶
      colorInductionFunctor.{u₁, u₂, v} P (n + 1) j ⋙ colorRestrictionFunctor P (n + 1) i where
  app M := ModuleCat.ofHom (mackeyHom i j M)
  naturality := fun {M M'} f ↦ ModuleCat.hom_ext (IsIdempotentElem.Induction.hom_ext fun w ↦ by
      refine colorRestriction_ext ?_
      -- Composites of module homomorphisms act by composition, and the components of the
      -- crossing transformation act by the Mackey map.
      change colorRestrictionInclusion P (n + 1) i (IndM j M') (mackeyHom i j M'
          (((colorInductionFunctor P n j).map ((colorRestrictionFunctor P n i).map f)).hom
            (IsIdempotentElem.Induction.tmul _ _ 1 w))) =
        colorRestrictionInclusion P (n + 1) i (IndM j M')
          (((colorRestrictionFunctor P (n + 1) i).map
            ((colorInductionFunctor P (n + 1) j).map f)).hom
              (mackeyHom i j M (IsIdempotentElem.Induction.tmul _ _ 1 w)))
      rw [IsIdempotentElem.Induction.functor_map_tmul, colorRestrictionInclusion_mackeyHom_tmul,
        colorRestrictionInclusion_map]
      exact (((colorRestrictionInclusion_map ((colorInductionFunctor P (n + 1) j).map f) _).trans
        (congrArg _ (colorRestrictionInclusion_mackeyHom_tmul M 1 w))).trans
          (IsIdempotentElem.Induction.functor_map_tmul _ _ _ _ _)).symm)

/-- The crossing natural transformation sends `b ⊗ v` to `b e(n + 1, i) ψₙ ⊗ v`. -/
@[simp↓]
theorem colorRestrictionInclusion_colorRestrictionCompColorInductionHom_app_tmul
    (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))) (b : QuiverHeckeAlgebra P (n + 1))
    (v : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i ((colorInductionFunctor P (n + 1) j).obj M)
        (((colorRestrictionCompColorInductionHom P n i j).app M).hom
          (IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P n j)
            (lastColorMap P n j).toRingHom b v)) =
      IsIdempotentElem.Induction.tmul (isIdempotentElem_lastColorIdempotent P (n + 1) j)
        (lastColorMap P (n + 1) j).toRingHom
        (blockMap P 0 (n + 1) (n + 1 + 1) (by omega) b *
          (lastColorIdempotent P (n + 1) i * psi ⟨n, by omega⟩))
        (colorRestrictionInclusion P n i M v) :=
  colorRestrictionInclusion_mackeyHom_tmul M b v

end Forward

end TauCeti.KLR.QuiverHeckeAlgebra
