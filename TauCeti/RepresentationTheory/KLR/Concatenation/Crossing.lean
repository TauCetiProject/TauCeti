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

/-- **A dot on strand `n` passes through the cut crossing.** For distinct colours `i ≠ j`,
`yₙ ψₙ (e(n, i) ⊗ e(j)) = ψₙ (e(n, i) ⊗ e(j)) yₙ₊₁`. -/
private theorem y_mul_psi_mul_concat {i j : I} (hij : i ≠ j) :
    y (P := P) ⟨n, by omega⟩ * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
          concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) *
        y ⟨n + 1, by omega⟩ := by
  refine eq_of_forall_mul_e_eq fun s ↦ ?_
  simp only [mul_assoc, (commute_y_e (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) s).eq]
  rw [← mul_assoc (concat P (n + 1) 1 _) (e s), concat_lastColorIdempotent_tmul_e_mul_e]
  split_ifs with hs
  · have hne : s ⟨n, by omega⟩ ≠ s ⟨n + 1, by omega⟩ := by rw [hs.1, hs.2]; exact hij
    rw [← (commute_y_e (⟨n + 1, by omega⟩ : Fin (n + 1 + 1)) s).eq, ← mul_assoc, ← mul_assoc]
    exact (psi_mul_y_mul_e_of_ne (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ s hne).symm
  · simp

/-- **One strand of colour `j` passes through the crossing from a strand of colour `i ≠ j`.**
Placing `p ∈ R₁` on strand `n` before the cut crossing `ψₙ (e(n, i) ⊗ e(j))` is placing it on
strand `n + 1` after it. -/
theorem blockMap_mul_psi_mul_concat_lastColorIdempotent_tmul_e {i j : I} (hij : i ≠ j)
    (p : QuiverHeckeAlgebra P 1) :
    blockMap P n 1 (n + 1 + 1) (by omega) p * (psi ⟨n, by omega⟩ *
        concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j)) =
      psi (P := P) (n := n + 1 + 1) ⟨n, by omega⟩ *
          concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j) *
        blockMap P (n + 1) 1 (n + 1 + 1) (by omega) p := by
  refine map_mul_eq_mul_map_of_generators _ _ _ (fun l ↦ ?_) (fun r ↦ ?_) (fun r ↦ r.elim0) p
  · have hc : Commute (concat P (n + 1) 1 (lastColorIdempotent P n i ⊗ₜ[k] e fun _ ↦ j))
        (blockMap P (n + 1) 1 (n + 1 + 1) (by omega) (e l)) := by
      rw [concat_lastColorIdempotent_tmul_e]
      refine Commute.mul_left (commute_blockMap _ _ (by omega) _ _) ?_
      rw [commute_iff_eq, ← map_mul, ← map_mul, (commute_oneStrand _ _).eq]
    rw [← mul_assoc,
      blockMap_e_mul_psi_of_swap ⟨n, by omega⟩ (by omega) (by omega) (Equiv.swap_apply_right _ _),
      mul_assoc, ← hc.eq, mul_assoc]
  · rw [Fin.fin_one_eq_zero r, blockMap_y, blockMap_y]
    exact y_mul_psi_mul_concat hij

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
  rw [mul_assoc (lastColorIdempotent P (n + 1) i),
    ← (commute_blockMap_psi_of_le (by omega) ⟨n, by omega⟩ (by simp) a).eq, ← mul_assoc, ← hc.eq]
  have h₁ : Commute (blockMap P n 1 (n + 1 + 1) (by omega) (e fun _ ↦ j))
      (lastColorIdempotent P (n + 1) i) := by
    rw [lastColorIdempotent_def]
    exact commute_blockMap (a := n) (b := n + 1) (n := 1) (n' := 1) (by omega) (by omega)
      (by omega) _ _
  simp only [mul_assoc]
  rw [h₁.left_comm, ← mul_assoc (blockMap P n 1 (n + 1 + 1) _ _),
    blockMap_e_mul_psi_of_swap ⟨n, by omega⟩ (by omega) (by omega) (Equiv.swap_apply_right _ _),
    mul_assoc, ← lastColorIdempotent_def, (isIdempotentElem_lastColorIdempotent P (n + 1) j).eq]

variable (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1)))

variable (i j) in
/-- The element `e(n + 1, i) ψₙ ⊗ v` of `EᵢFⱼM`, for `v ∈ EᵢM`. -/
private def mackeyMapAux (v : (colorRestrictionFunctor P n i).obj M) :
    (colorRestrictionFunctor P (n + 1) i).obj (colorInductionModule P (n + 1) j M) :=
  colorRestrictionMk (M := colorInductionModule P (n + 1) j M)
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
        (⊤ : Submodule ℤ ((colorRestrictionFunctor P (n + 1) i).obj
          (colorInductionModule P (n + 1) j M)))) where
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
          QuiverHeckeAlgebra P (n + 1)]
      (colorRestrictionFunctor P (n + 1) i).obj (colorInductionModule P (n + 1) j M) :=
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
      dsimp only [Functor.comp_map, Functor.comp_obj]
      -- Unfold colorInductionFunctor.obj to colorInductionModule under colorRestrictionFunctor
      -- so that the bundled composites have the same carriers as mackeyHom.
      erw [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_ofHom, ModuleCat.hom_ofHom]
      -- Unfold colorInductionFunctor.map to Induction.functor.map and identify its object
      -- with colorInductionModule to apply the tensor formulas.
      erw [IsIdempotentElem.Induction.functor_map_tmul, colorRestrictionInclusion_mackeyHom_tmul,
        colorRestrictionInclusion_map, colorRestrictionInclusion_map,
        colorRestrictionInclusion_mackeyHom_tmul,
        IsIdempotentElem.Induction.functor_map_tmul])

/-- The crossing natural transformation sends `b ⊗ v` to `b e(n + 1, i) ψₙ ⊗ v`. -/
@[simp↓]
theorem colorRestrictionInclusion_colorRestrictionCompColorInductionHom_app_tmul
    (M : ModuleCat.{v} (QuiverHeckeAlgebra P (n + 1))) (b : QuiverHeckeAlgebra P (n + 1))
    (v : (colorRestrictionFunctor P n i).obj M) :
    colorRestrictionInclusion P (n + 1) i (colorInductionModule P (n + 1) j M)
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
