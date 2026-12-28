/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Prod.Square
public import TauCeti.RepresentationTheory.Homological.GroupHomology.ExteriorSquare
import TauCeti.Algebra.Group.Equiv.TypeTags
import TauCeti.Data.Fin.VecNotation
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# The Schur multiplier of a product of commutative groups

For commutative groups `A` and `B`, the degree-two Künneth formula for integral homology reads

`H₂(A × B, ℤ) ≃ H₂(A, ℤ) × H₂(B, ℤ) × (A ⊗ B)`.

The first two components are the maps induced by the projections, the two inclusions induce the
inclusions of the first two summands, and the cross-factor homological commutator
`⟨(a, 1), (1, b)⟩`, the class of the cycle `[(a, 1) | (1, b)] - [(1, b) | (a, 1)]`, corresponds
to `a ⊗ b`. More generally `⟨x, y⟩` has components `⟨x.1, y.1⟩`, `⟨x.2, y.2⟩` and
`x.1 ⊗ y.2 - y.1 ⊗ x.2`.

The equivalence is the exterior-square comparison `⋀²G ≃ H₂(G, ℤ)` of a commutative group `G`
(`TauCeti.groupHomology.exteriorSquareEquivH2`), applied to `A × B`, `A` and `B`, combined with
the decomposition `⋀²(M × N) ≃ ⋀²M × ⋀²N × (M ⊗ N)`
(`TauCeti.exteriorPower.prodSquareEquiv`).

## Main definitions

* `TauCeti.groupHomology.h2ProdEquiv`: the equivalence
  `H₂(A × B, ℤ) ≃ H₂(A, ℤ) × H₂(B, ℤ) × (A ⊗ B)`.

## Main results

* `TauCeti.groupHomology.h2ProdEquiv_homologicalCommutator`: the image of `⟨x, y⟩`.
* `TauCeti.groupHomology.h2ProdEquiv_homologicalCommutator_inl_inr`: the cross-factor class
  `⟨(a, 1), (1, b)⟩` corresponds to `a ⊗ b`.
* `TauCeti.groupHomology.h2ProdEquiv_map_inl`, `TauCeti.groupHomology.h2ProdEquiv_map_inr`: the
  inclusions of the factors induce the inclusions of the first two summands.
* `TauCeti.groupHomology.h2ProdEquiv_apply_fst`, `TauCeti.groupHomology.h2ProdEquiv_apply_snd_fst`:
  the first two components are the maps induced by the projections.
* `TauCeti.groupHomology.h2ProdEquiv_map_prodComm`: exchanging the factors exchanges the first two
  components and sends `a ⊗ b` to `-(b ⊗ a)`.

## References

* C. Löh, *Group Cohomology*, lecture notes, Universität Regensburg, 2019, Corollary 3.2.23 (the
  Künneth theorem for group homology).
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter V, Section 6 (`H₂(A, ℤ) ≅ ⋀²A` for an abelian group `A`).
-/

public section

noncomputable section

open CategoryTheory

open scoped TensorProduct

namespace TauCeti.groupHomology

open _root_.groupHomology

variable (A B : Type) [CommGroup A] [CommGroup B]

/-- **The Schur multiplier of a product of commutative groups**: the degree-two Künneth
equivalence `H₂(A × B, ℤ) ≃ H₂(A, ℤ) × H₂(B, ℤ) × (A ⊗ B)`. It sends the homological commutator
`⟨x, y⟩` to `(⟨x.1, y.1⟩, ⟨x.2, y.2⟩, x.1 ⊗ y.2 - y.1 ⊗ x.2)`
(`h2ProdEquiv_homologicalCommutator`); its first two components are induced by the projections
(`h2ProdEquiv_apply_fst`, `h2ProdEquiv_apply_snd_fst`). -/
def h2ProdEquiv : H2 (Rep.trivial ℤ (A × B) ℤ) ≃+
    H2 (Rep.trivial ℤ A ℤ) × H2 (Rep.trivial ℤ B ℤ) × (Additive A ⊗[ℤ] Additive B) :=
  ((exteriorSquareEquivH2 (A × B)).symm ≪≫ₗ
    (AddEquiv.prodAdditive A B).toIntLinearEquiv.exteriorPower 2 ≪≫ₗ
      TauCeti.exteriorPower.prodSquareEquiv ℤ (Additive A) (Additive B) ≪≫ₗ
        (exteriorSquareEquivH2 A).prodCongr
          ((exteriorSquareEquivH2 B).prodCongr (LinearEquiv.refl ℤ _)) : _ ≃+ _)

variable {A B}

/-- The Künneth equivalence sends the homological commutator `⟨x, y⟩` of `A × B` to
`(⟨x.1, y.1⟩, ⟨x.2, y.2⟩, x.1 ⊗ y.2 - y.1 ⊗ x.2)`. -/
@[simp]
theorem h2ProdEquiv_homologicalCommutator (x y : A × B) :
    h2ProdEquiv A B (homologicalCommutator ℤ (Commute.all x y)) =
      (homologicalCommutator ℤ (Commute.all x.1 y.1),
        homologicalCommutator ℤ (Commute.all x.2 y.2),
        Additive.ofMul x.1 ⊗ₜ Additive.ofMul y.2 - Additive.ofMul y.1 ⊗ₜ Additive.ofMul x.2) := by
  simp [h2ProdEquiv, Matrix.comp_vec2]

/-- The Künneth equivalence sends the cross-factor homological commutator `⟨(a, 1), (1, b)⟩`, the
class of the cycle `[(a, 1) | (1, b)] - [(1, b) | (a, 1)]`, to `a ⊗ b` in the tensor summand. -/
theorem h2ProdEquiv_homologicalCommutator_inl_inr (a : A) (b : B) :
    h2ProdEquiv A B (homologicalCommutator ℤ (Commute.all ((a, 1) : A × B) (1, b))) =
      (0, 0, Additive.ofMul a ⊗ₜ Additive.ofMul b) := by
  simp [homologicalCommutator_one_left, homologicalCommutator_one_right]

/-! The inclusions and projections of `A × B`, read through `Additive (A × B) ≃ Additive A ×
Additive B`, are the inclusions and projections of the product of modules: the `ℤ`-linear forms
of `AddEquiv.prodAdditive_comp_toAdditive_inl` and its companions. -/

private theorem prodAdditive_comp_inl :
    (AddEquiv.prodAdditive A B).toIntLinearEquiv.toLinearMap ∘ₗ
        (MonoidHom.inl A B).toAdditive.toIntLinearMap =
      LinearMap.inl ℤ (Additive A) (Additive B) :=
  LinearMap.toAddMonoidHom_injective (AddEquiv.prodAdditive_comp_toAdditive_inl A B)

private theorem prodAdditive_comp_inr :
    (AddEquiv.prodAdditive A B).toIntLinearEquiv.toLinearMap ∘ₗ
        (MonoidHom.inr A B).toAdditive.toIntLinearMap =
      LinearMap.inr ℤ (Additive A) (Additive B) :=
  LinearMap.toAddMonoidHom_injective (AddEquiv.prodAdditive_comp_toAdditive_inr A B)

private theorem fst_comp_prodAdditive :
    LinearMap.fst ℤ (Additive A) (Additive B) ∘ₗ
        (AddEquiv.prodAdditive A B).toIntLinearEquiv.toLinearMap =
      (MonoidHom.fst A B).toAdditive.toIntLinearMap :=
  LinearMap.toAddMonoidHom_injective (AddEquiv.fst_comp_prodAdditive A B)

private theorem snd_comp_prodAdditive :
    LinearMap.snd ℤ (Additive A) (Additive B) ∘ₗ
        (AddEquiv.prodAdditive A B).toIntLinearEquiv.toLinearMap =
      (MonoidHom.snd A B).toAdditive.toIntLinearMap :=
  LinearMap.toAddMonoidHom_injective (AddEquiv.snd_comp_prodAdditive A B)

/-- The Künneth equivalence on the image of the exterior-square comparison of `A × B`. -/
private theorem h2ProdEquiv_exteriorSquareToH2 (ω : ⋀[ℤ]^2 (Additive (A × B))) :
    h2ProdEquiv A B (exteriorSquareToH2 (A × B) ω) =
      (exteriorSquareToH2 A (TauCeti.exteriorPower.prodSquareEquiv ℤ (Additive A) (Additive B)
          (exteriorPower.map 2 (AddEquiv.prodAdditive A B).toIntLinearEquiv.toLinearMap ω)).1,
        exteriorSquareToH2 B (TauCeti.exteriorPower.prodSquareEquiv ℤ (Additive A) (Additive B)
          (exteriorPower.map 2 (AddEquiv.prodAdditive A B).toIntLinearEquiv.toLinearMap ω)).2.1,
        (TauCeti.exteriorPower.prodSquareEquiv ℤ (Additive A) (Additive B)
          (exteriorPower.map 2 (AddEquiv.prodAdditive A B).toIntLinearEquiv.toLinearMap
            ω)).2.2) := by
  rw [← LinearEquiv.exteriorPower_toLinearMap, LinearEquiv.coe_toLinearMap,
    ← coe_exteriorSquareEquivH2]
  simp only [h2ProdEquiv, LinearEquiv.coe_addEquiv_apply, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]
  simp only [LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, coe_exteriorSquareEquivH2]

/-- The first component of the Künneth equivalence is the map `H₂(A × B, ℤ) → H₂(A, ℤ)` induced
by the first projection, for any map `φ` of trivial integral coefficients fixing `1`. -/
theorem h2ProdEquiv_apply_fst
    (φ : Rep.trivial ℤ (A × B) ℤ ⟶ Rep.res (MonoidHom.fst A B) (Rep.trivial ℤ A ℤ))
    (hφ : φ.hom (1 : ℤ) = 1) (z : H2 (Rep.trivial ℤ (A × B) ℤ)) :
    (h2ProdEquiv A B z).1 = map (MonoidHom.fst A B) φ 2 z := by
  obtain ⟨ω, rfl⟩ := (exteriorSquareEquivH2 (A × B)).surjective z
  rw [coe_exteriorSquareEquivH2, h2ProdEquiv_exteriorSquareToH2,
    TauCeti.exteriorPower.prodSquareEquiv_apply_fst, map_exteriorSquareToH2 _ φ hφ,
    ← LinearMap.comp_apply (exteriorPower.map 2 _), ← exteriorPower.map_comp, fst_comp_prodAdditive]

/-- The second component of the Künneth equivalence is the map `H₂(A × B, ℤ) → H₂(B, ℤ)` induced
by the second projection, for any map `φ` of trivial integral coefficients fixing `1`. -/
theorem h2ProdEquiv_apply_snd_fst
    (φ : Rep.trivial ℤ (A × B) ℤ ⟶ Rep.res (MonoidHom.snd A B) (Rep.trivial ℤ B ℤ))
    (hφ : φ.hom (1 : ℤ) = 1) (z : H2 (Rep.trivial ℤ (A × B) ℤ)) :
    (h2ProdEquiv A B z).2.1 = map (MonoidHom.snd A B) φ 2 z := by
  obtain ⟨ω, rfl⟩ := (exteriorSquareEquivH2 (A × B)).surjective z
  rw [coe_exteriorSquareEquivH2, h2ProdEquiv_exteriorSquareToH2,
    TauCeti.exteriorPower.prodSquareEquiv_apply_snd_fst, map_exteriorSquareToH2 _ φ hφ,
    ← LinearMap.comp_apply (exteriorPower.map 2 _), ← exteriorPower.map_comp, snd_comp_prodAdditive]

/-- The Künneth equivalence sends the image of `z ∈ H₂(A, ℤ)` under the first inclusion to
`(z, 0, 0)`, for any map `φ` of trivial integral coefficients fixing `1`. -/
theorem h2ProdEquiv_map_inl
    (φ : Rep.trivial ℤ A ℤ ⟶ Rep.res (MonoidHom.inl A B) (Rep.trivial ℤ (A × B) ℤ))
    (hφ : φ.hom (1 : ℤ) = 1) (z : H2 (Rep.trivial ℤ A ℤ)) :
    h2ProdEquiv A B (map (MonoidHom.inl A B) φ 2 z) = (z, 0, 0) := by
  obtain ⟨ω, rfl⟩ := (exteriorSquareEquivH2 A).surjective z
  rw [coe_exteriorSquareEquivH2, map_exteriorSquareToH2 _ φ hφ, h2ProdEquiv_exteriorSquareToH2,
    ← LinearMap.comp_apply (exteriorPower.map 2 _), ← exteriorPower.map_comp, prodAdditive_comp_inl,
    TauCeti.exteriorPower.prodSquareEquiv_map_inl]
  simp

/-- The Künneth equivalence sends the image of `z ∈ H₂(B, ℤ)` under the second inclusion to
`(0, z, 0)`, for any map `φ` of trivial integral coefficients fixing `1`. -/
theorem h2ProdEquiv_map_inr
    (φ : Rep.trivial ℤ B ℤ ⟶ Rep.res (MonoidHom.inr A B) (Rep.trivial ℤ (A × B) ℤ))
    (hφ : φ.hom (1 : ℤ) = 1) (z : H2 (Rep.trivial ℤ B ℤ)) :
    h2ProdEquiv A B (map (MonoidHom.inr A B) φ 2 z) = (0, z, 0) := by
  obtain ⟨ω, rfl⟩ := (exteriorSquareEquivH2 B).surjective z
  rw [coe_exteriorSquareEquivH2, map_exteriorSquareToH2 _ φ hφ, h2ProdEquiv_exteriorSquareToH2,
    ← LinearMap.comp_apply (exteriorPower.map 2 _), ← exteriorPower.map_comp, prodAdditive_comp_inr,
    TauCeti.exteriorPower.prodSquareEquiv_map_inr]
  simp

/-- **The exchange of the factors in degree two.** Under the Künneth equivalences of `A × B` and
`B × A`, the map induced by `(a, b) ↦ (b, a)` exchanges the first two components, and it is
`a ⊗ b ↦ -(b ⊗ a)` on the third. -/
theorem h2ProdEquiv_map_prodComm
    (φ : Rep.trivial ℤ (A × B) ℤ ⟶
      Rep.res (MulEquiv.prodComm : A × B ≃* B × A).toMonoidHom (Rep.trivial ℤ (B × A) ℤ))
    (hφ : φ.hom (1 : ℤ) = 1) (z : H2 (Rep.trivial ℤ (A × B) ℤ)) :
    h2ProdEquiv B A (map (MulEquiv.prodComm : A × B ≃* B × A).toMonoidHom φ 2 z) =
      ((h2ProdEquiv A B z).2.1, (h2ProdEquiv A B z).1,
        -TensorProduct.comm ℤ _ _ (h2ProdEquiv A B z).2.2) := by
  obtain ⟨ω, rfl⟩ := exteriorSquareToH2_surjective z
  induction exteriorPower.mem_span_ιMulti ω using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [map_exteriorSquareToH2 _ φ hφ, exteriorPower.map_apply_ιMulti, exteriorSquareToH2_ιMulti,
      exteriorSquareToH2_ιMulti, h2ProdEquiv_homologicalCommutator,
      h2ProdEquiv_homologicalCommutator]
    simp
  | zero => simp only [map_zero, Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.mk_zero_zero]
  | add x y _ _ hx hy =>
    simp only [map_add, hx, hy, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, neg_add]
  | smul c x _ hx =>
    simp only [map_zsmul, hx, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_neg]

end TauCeti.groupHomology
