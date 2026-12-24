/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Affine
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Extension
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ScalarAcyclicity

/-!
# Homology of groups of block triangular matrices

Over an infinite field, and more generally over a commutative ring with unit subset sums
(`TauCeti.HasUnitSubsetSums`), such as a semilocal ring with infinite residue fields, the unipotent
part of a group of block triangular matrices does not contribute to homology with trivial
coefficients, as soon as the group contains enough scalar matrices. The unipotent part is a module
on which these scalar matrices act by scalars, so
`TauCeti.groupHomology.isIso_map_splitting` applies.

## Main results

* `TauCeti.groupHomology.isIso_map_blockExtensionGroup_diagonalHom`: the inclusion of the matrices
  `(g₁ 0; 0 g₂)` in the group of the matrices `(g₁ u; 0 g₂)`, with `g₁ ∈ G₁`, `g₂ ∈ G₂` and
  `u ∈ M`, induces isomorphisms on homology if `G₁` or `G₂` contains enough scalar matrices.
* `TauCeti.groupHomology.isIso_map_affineInclusion`: so does the inclusion of `GL n R` in the
  affine group `A_{n,m}(R)` of the matrices `(g 0; u 1)`. A version for algebras is
  `TauCeti.groupHomology.isIso_map_affineInclusion_of_algebra`.
* `TauCeti.groupHomology.isIso_map_GL2Borel_torusHom`: so does the inclusion of the diagonal
  matrices in the Borel subgroup of `GL₂`.

## References

* A. A. Suslin, *Homology of `GLₙ`, characteristic classes and Milnor K-theory*, Trudy Mat. Inst.
  Steklov. 165 (1984), 188–204, Theorem 1.9, for infinite fields.
* Yu. P. Nesterenko, A. A. Suslin, *Homology of the full linear group over a local ring, and
  Milnor's K-theory*, Math. USSR-Izv. 34 (1990), 121–145, Proposition 1.10.
-/

public section

open CategoryTheory Matrix Rep Multiplicative

universe u v

namespace TauCeti.groupHomology

section Block

variable {n m : Type v} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {S R k : Type (max u v)} [CommRing S] [Ring R] [Algebra S R] [CommRing k]

/-- The scalar matrix of the image in `R` of a unit of `S` commutes with all matrices over `R`. -/
private theorem scalar_algebraMap_mem_center (c : Sˣ) :
    GeneralLinearGroup.scalar n (Units.map (algebraMap S R : S →* R) c) ∈
      Subgroup.center (GL n R) :=
  Subgroup.mem_center_iff.2 fun g ↦ Units.ext
    (Matrix.scalar_commute _ (fun r ↦ Algebra.commutes (c : S) r) (g : Matrix n n R)).symm

/-- The representation of `G₁ × G₂` on `M` by `(g₁, g₂) u = g₁ u g₂⁻¹`. -/
private def blockRepresentation (G₁ : Subgroup (GL n R)) (G₂ : Subgroup (GL m R))
    (M : Submodule S (Matrix n m R)) (hG₁ : ∀ g ∈ G₁, ∀ u ∈ M, (g : Matrix n n R) * u ∈ M)
    (hG₂ : ∀ g ∈ G₂, ∀ u ∈ M, u * (g : Matrix m m R) ∈ M) : Representation S (G₁ × G₂) M where
  toFun g := (mulLeftLinearMap m S ((g.1 : GL n R) : Matrix n n R) ∘ₗ
    mulRightLinearMap n S (((g.2⁻¹ : G₂) : GL m R) : Matrix m m R)).restrict fun u hu ↦
      hG₁ _ g.1.property _ (hG₂ _ (g.2⁻¹).property _ hu)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [Matrix.mul_assoc]

/-- **Groups of block triangular matrices have the homology of their diagonal blocks.** Let `S` be
a commutative ring with unit subset sums and `R` an `S`-algebra, for instance `R = S`. Let
`G₁ ≤ GL n R` and `G₂ ≤ GL m R`, and let `M` be an `S`-submodule of `Matrix n m R` stable under left
multiplication by `G₁` and right multiplication by `G₂`. If `G₁` or `G₂` contains the scalar
matrices of the units of `S`, then the inclusion of the block diagonal matrices `(g₁ 0; 0 g₂)` in
the group of the matrices `(g₁ u; 0 g₂)`, `u ∈ M`, induces isomorphisms on homology with trivial
coefficients. -/
theorem isIso_map_blockExtensionGroup_diagonalHom [HasUnitSubsetSums S] {G₁ : Subgroup (GL n R)}
    {G₂ : Subgroup (GL m R)} {M : Submodule S (Matrix n m R)}
    (hG₁ : ∀ g ∈ G₁, ∀ u ∈ M, (g : Matrix n n R) * u ∈ M)
    (hG₂ : ∀ g ∈ G₂, ∀ u ∈ M, u * (g : Matrix m m R) ∈ M)
    (h : (∀ c : Sˣ, GeneralLinearGroup.scalar n (Units.map (algebraMap S R : S →* R) c) ∈ G₁) ∨
      ∀ c : Sˣ, GeneralLinearGroup.scalar m (Units.map (algebraMap S R : S →* R) c) ∈ G₂)
    (V : Type (max u v)) [AddCommGroup V] [Module k V] (i : ℕ) :
    IsIso (groupHomology.map (blockExtensionGroup.diagonalHom G₁ G₂ M.toAddSubgroup hG₁ hG₂)
      (isIntertwiningMap_trivial (R := k) V _).toRes i) := by
  refine isIso_map_splitting (blockRepresentation G₁ G₂ M hG₁ hG₂)
    (blockExtensionGroup.splitting G₁ G₂ M.toAddSubgroup hG₁ hG₂) (fun g u ↦ ?_) (fun c ↦ ?_) V i
  · -- the inclusion of the extension is `unipotentHom`, and its splitting is `diagonalHom`
    change blockExtensionGroup.unipotentHom _ _ _ _ _ _ =
      blockExtensionGroup.diagonalHom _ _ _ _ _ g * blockExtensionGroup.unipotentHom _ _ _ _ _ _ *
        (blockExtensionGroup.diagonalHom _ _ _ _ _ g)⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    exact Subtype.ext (Units.ext (by
      simp [fromBlocks_multiply, blockRepresentation, Matrix.mul_assoc]))
  · rcases h with h | h
    · refine ⟨(⟨_, h c⟩, 1), Subgroup.mem_center_iff.2 fun g ↦ Prod.ext (Subtype.ext ?_) (by simp),
        fun u ↦ ?_⟩
      · exact Subgroup.mem_center_iff.1 (scalar_algebraMap_mem_center c) _
      · ext; simp [blockRepresentation, Algebra.smul_def]
    · refine ⟨(1, ⟨_, h c⟩)⁻¹, inv_mem <| Subgroup.mem_center_iff.2 fun g ↦
        Prod.ext (by simp) (Subtype.ext ?_), fun u ↦ ?_⟩
      · exact Subgroup.mem_center_iff.1 (scalar_algebraMap_mem_center c) _
      · ext; simp [blockRepresentation, Algebra.smul_def, Algebra.commutes]

variable (S) in
/-- Over an algebra `R` over a commutative ring `S` with unit subset sums, the inclusion
`GL n R → A_{n,m}(R)`, `g ↦ (g 0; 0 1)`, induces isomorphisms on homology with trivial
coefficients. For commutative `R` see `isIso_map_affineInclusion`. -/
theorem isIso_map_affineInclusion_of_algebra [HasUnitSubsetSums S] (V : Type (max u v))
    [AddCommGroup V] [Module k V] (i : ℕ) :
    IsIso (groupHomology.map (affineInclusion R n m)
      (isIntertwiningMap_trivial (R := k) V _).toRes i) := by
  let ρ : Representation S (GL n R) (Matrix m n R) :=
    { toFun g := mulRightLinearMap m S ((g⁻¹ : GL n R) : Matrix n n R)
      map_one' := by ext; simp
      map_mul' g h := by ext; simp [Matrix.mul_assoc] }
  let E : GroupExtension (Multiplicative (Matrix m n R)) (affineGroup R n m) (GL n R) :=
    { inl := affineTranslation R n m
      rightHom := affineProjection R n m
      inl_injective := affineTranslation_injective R n m
      range_inl_eq_ker_rightHom := (ker_affineProjection R n m).symm
      rightHom_surjective := affineProjection_surjective R n m }
  let s : E.Splitting :=
    { __ := affineInclusion R n m
      rightInverse_rightHom := affineProjection_affineInclusion R n m }
  refine isIso_map_splitting ρ s (fun g u ↦ ?_)
    (fun c ↦ ⟨_, inv_mem (scalar_algebraMap_mem_center c), fun u ↦ ?_⟩) V i
  · -- by the definitions of `E` and `s`
    change affineTranslation R n m _ = affineInclusion R n m g * affineTranslation R n m _ *
      (affineInclusion R n m g)⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    exact Subtype.ext (Units.ext (by simp [fromBlocks_multiply, ρ, Matrix.mul_assoc]))
  · ext
    simp [ρ, Algebra.smul_def, Algebra.commutes]

/-- **The affine group has the homology of the general linear group.** Over a commutative ring
with unit subset sums, the inclusion `GL n R → A_{n,m}(R)`, `g ↦ (g 0; 0 1)`, induces isomorphisms
on homology with trivial coefficients. -/
theorem isIso_map_affineInclusion {R : Type (max u v)} [CommRing R] [HasUnitSubsetSums R]
    (V : Type (max u v)) [AddCommGroup V] [Module k V] (i : ℕ) :
    IsIso (groupHomology.map (affineInclusion R n m)
      (isIntertwiningMap_trivial (R := k) V _).toRes i) :=
  isIso_map_affineInclusion_of_algebra R V i

end Block

/-- **The Borel subgroup of `GL₂` has the homology of its torus.** Over a commutative ring with
unit subset sums, the inclusion of the diagonal matrices in the upper triangular matrices of size
two induces isomorphisms on homology with trivial coefficients. -/
theorem isIso_map_GL2Borel_torusHom {R k : Type u} [CommRing R] [CommRing k] [HasUnitSubsetSums R]
    (V : Type u) [AddCommGroup V] [Module k V] (i : ℕ) :
    IsIso (groupHomology.map (GL2Borel.torusHom (R := R))
      (isIntertwiningMap_trivial (R := k) V _).toRes i) := by
  let ρ : Representation R (Rˣ × Rˣ) R :=
    (Representation.ofDistribMulAction R Rˣ R).comp (MonoidHom.fst Rˣ Rˣ / MonoidHom.snd Rˣ Rˣ)
  let S : GroupExtension (Multiplicative R) (GL2Borel R) (Rˣ × Rˣ) :=
    { inl := AddChar.toMonoidHom (GL2Borel.unipotentHom (R := R))
      rightHom := GL2Borel.diag
      inl_injective := fun a b h ↦ by
        have h := congr((($h : GL (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) 0 1)
        simpa [GeneralLinearGroup.upperRightHom] using h
      range_inl_eq_ker_rightHom := by
        ext g
        exact ⟨fun ⟨b, hb⟩ ↦ (GL2Borel.mem_ker_diag_iff g).2 ⟨b.toAdd, hb.symm⟩, fun hg ↦
          let ⟨b, hb⟩ := (GL2Borel.mem_ker_diag_iff g).1 hg; ⟨ofAdd b, hb.symm⟩⟩
      rightHom_surjective := GL2Borel.diag_surjective }
  let s : S.Splitting :=
    { __ := GL2Borel.torusHom
      rightInverse_rightHom := GL2Borel.diag_torusHom }
  refine isIso_map_splitting ρ s (fun g u ↦ ?_) (fun c ↦ ⟨(c, 1), ?_, fun u ↦ ?_⟩) V i
  · -- by the definitions of `S` and `s`
    change GL2Borel.unipotentHom (ρ g u) = GL2Borel.torusHom g * GL2Borel.unipotentHom u *
      (GL2Borel.torusHom g)⁻¹
    rw [eq_mul_inv_iff_mul_eq]
    have h : ((g.1 / g.2 : Rˣ) : R) * u * g.2 = g.1 * u := by
      rw [mul_right_comm, ← Units.val_mul, div_mul_cancel]
    refine Subtype.ext (Units.ext (Matrix.ext fun a b ↦ ?_))
    fin_cases a <;> fin_cases b <;>
      simp [ρ, Matrix.mul_apply, Fin.sum_univ_two, GeneralLinearGroup.upperRightHom,
        Units.smul_def, h]
  · simp [CommGroup.center_eq_top]
  · simp [ρ, Units.smul_def]

end TauCeti.groupHomology
