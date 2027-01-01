/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.ArthurHom.Nilpotent
public import TauCeti.RepresentationTheory.Langlands.LGroup.Algebraic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.PointSeparation
import TauCeti.GroupTheory.SemidirectProduct
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Weyl

/-!
# Arthur homomorphisms with values in an L-group

Let a group `Q` act on an affine group `G = Spec H` over `k` through `ρ : Q →* Aut H`, and let
`η : W → Q` be a homomorphism. In practice `W` is a Weil group, `Q` is the Galois group of a finite
extension over which a reductive group splits, `G` is its dual group, and `G(k) ⋊ Q` is the finite
form of the L-group. An *Arthur homomorphism over `η`*, `TauCeti.Langlands.LArthurHom ρ η`, consists
of a homomorphism `W → G(k) ⋊ Q` over `η` and a homomorphism `SL₂ → G` of affine groups, with
commuting values. Together they give a homomorphism `W × SL₂(k) → G(k) ⋊ Q` over `η`.

The points of `G` act on these homomorphisms by conjugation. As `SL₂` maps to `G`, the nilpotent
element `N_ψ` is an element of the Lie algebra of `G`, and its orbit under `G(k)` depends only on
the conjugacy class of `ψ`.

If `Q` is finite, then `G ⋊ Q` is an affine group. If moreover `k` is an infinite field, then `ψ`
gives an Arthur homomorphism `TauCeti.Langlands.ArthurHom` with values in it
(`TauCeti.Langlands.LArthurHom.toArthurHom`), and the results on the weights of
`TauCeti.Langlands.ArthurHom` apply to `ψ`. The present structure keeps the two coordinates of the
values, in `G(k)` and in `Q`, which are needed to speak of the component of an element and of
conjugation by `G(k)` alone. It has one factor `SL₂` and no condition of continuity, unlike
`TauCeti.Langlands.ArthurParameter`.

## Main definitions

* `TauCeti.Langlands.LArthurHom`: Arthur homomorphisms with values in an L-group.
* `TauCeti.Langlands.LArthurHom.toMonoidHom`: the homomorphism `W × SL₂(k) → G(k) ⋊ Q`.
* `TauCeti.Langlands.LArthurHom.comp`: restriction along a homomorphism `W' → W`.
* `TauCeti.Langlands.LArthurHom.ofWeil`: the Arthur homomorphisms trivial on `SL₂`.
* `TauCeti.Langlands.LArthurHom.ofSl2`: the Arthur homomorphisms with trivial `G(k)`-coordinate on
  `W`.
* `TauCeti.Langlands.LArthurHom.nilpotent`, `TauCeti.Langlands.LArthurHom.nilpotentOrbit`: the
  nilpotent element `N_ψ` and its orbit.
* `TauCeti.Langlands.LArthurHom.toArthurHom`: the Arthur homomorphism with values in `G ⋊ Q`.

## Main results

* `TauCeti.Langlands.LArthurHom.exists_toMonoidHom_diag2nUnit_inv`: replacing `diag(u, u⁻¹)` by
  `diag(u⁻¹, u)` conjugates the values by a point of `G`, the same for all `w` and `u`.
* `TauCeti.Langlands.LArthurHom.isSemisimple_toMonoidHom_diag2nUnit_iff`: the value at
  `(w, diag(u, u⁻¹))` is semisimple exactly when the value at `w` is.
* `TauCeti.Langlands.LArthurHom.nilpotent_eq_zero_iff`: in characteristic zero `N_ψ = 0` exactly
  when `ψ` is trivial on `SL₂`.
* `TauCeti.Langlands.LArthurHom.toMonoidHom_toArthurHom`,
  `TauCeti.Langlands.LArthurHom.nilpotent_toArthurHom`: the comparison with the constructions for
  Arthur homomorphisms with values in `G ⋊ Q`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2.
* J. Arthur, *Unipotent automorphic representations: conjectures*, Astérisque 171–172 (1989), §4.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat Matrix.SpecialLinearGroup WithConv
open scoped MatrixGroups

namespace TauCeti.Langlands

universe u v

/-- An **Arthur homomorphism with values in the L-group** `G(k) ⋊ Q`, over `η : W → Q`: a
homomorphism `W → G(k) ⋊ Q` over `η` and a homomorphism `SL₂ → G` of affine groups, given by its map
on coordinates, such that the values of the former commute with the values of the latter at the
points of `SL₂(k)`. -/
@[ext]
structure LArthurHom {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*}
    [Group Q] (ρ : Q →* Aut H) {W : Type*} [Monoid W] (η : W →* Q) where
  /-- The restriction to `W`. -/
  weil : W →* LGroup ρ k
  /-- The restriction to `W` lies over `η`. -/
  right_weil (w : W) : (weil w).right = η w
  /-- The restriction to `SL₂`, in Hopf coordinates. -/
  sl2 : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2
  /-- The values on `W` and on the points of `SL₂` commute. -/
  commute_weil_algebraicHom (w : W) (s : SL(2, k)) : Commute (weil w) (LGroup.algebraicHom ρ sl2 s)

namespace LArthurHom

attribute [simp] right_weil

section CommRing

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} {W : Type*} [Monoid W] {η : W →* Q}

/-- The homomorphism `W × SL₂(k) → G(k) ⋊ Q` given by `(w, s) ↦ ψ(w) ψ(s)`. -/
def toMonoidHom (ψ : LArthurHom ρ η) : W × SL(2, k) →* LGroup ρ k :=
  ψ.weil.noncommCoprod (LGroup.algebraicHom ρ ψ.sl2) ψ.commute_weil_algebraicHom

/-- The value at `(w, s)` is the product of the values at `w` and `s`. -/
theorem toMonoidHom_apply (ψ : LArthurHom ρ η) (x : W × SL(2, k)) :
    ψ.toMonoidHom x = ψ.weil x.1 * LGroup.algebraicHom ρ ψ.sl2 x.2 :=
  (rfl)

/-- The homomorphism `W × SL₂(k) → G(k) ⋊ Q` lies over `η`. -/
@[simp]
theorem right_toMonoidHom (ψ : LArthurHom ρ η) (x : W × SL(2, k)) :
    (ψ.toMonoidHom x).right = η x.1 := by
  simp [toMonoidHom_apply]

/-- Conjugation in `W` becomes conjugation by the value of `ψ`. -/
theorem toMonoidHom_conj_apply {W : Type*} [Group W] {η : W →* Q} (ψ : LArthurHom ρ η) (u w : W)
    (s : SL(2, k)) : ψ.toMonoidHom (u * w * u⁻¹, s) =
      ψ.weil u * ψ.toMonoidHom (w, s) * (ψ.weil u)⁻¹ := by
  have hu : ψ.weil u = ψ.toMonoidHom (u, 1) := by rw [toMonoidHom_apply, map_one, mul_one]
  simp [hu, ← map_mul, ← map_inv]

/-- The points of `G` conjugate Arthur homomorphisms over `η`. -/
instance : SMul (WithConv (H →ₐ[k] k)) (LArthurHom ρ η) where
  smul g ψ :=
    { weil := (MulAut.conj (inl g)).toMonoidHom.comp ψ.weil
      right_weil := fun w ↦ by simp
      sl2 := g • ψ.sl2
      commute_weil_algebraicHom := fun w s ↦ by
        rw [LGroup.algebraicHom_smul, MonoidHom.comp_apply, MonoidHom.comp_apply]
        exact (ψ.commute_weil_algebraicHom w s).map (MulAut.conj (inl g)).toMonoidHom }

/-- Conjugation on the restriction to `W`. -/
@[simp]
theorem weil_smul_apply (g : WithConv (H →ₐ[k] k)) (ψ : LArthurHom ρ η) (w : W) :
    (g • ψ).weil w = inl g * ψ.weil w * (inl g)⁻¹ :=
  (rfl)

/-- Conjugation on the restriction to `SL₂`. -/
@[simp]
theorem sl2_smul (g : WithConv (H →ₐ[k] k)) (ψ : LArthurHom ρ η) : (g • ψ).sl2 = g • ψ.sl2 :=
  (rfl)

/-- The points of `G` act on Arthur homomorphisms over `η` by conjugation. -/
instance : MulAction (WithConv (H →ₐ[k] k)) (LArthurHom ρ η) where
  one_smul ψ := by
    ext1
    · exact MonoidHom.ext fun w ↦ by simp
    · rw [sl2_smul, one_smul]
  mul_smul g h ψ := by
    ext1
    · exact MonoidHom.ext fun w ↦ by simp [mul_assoc]
    · rw [sl2_smul, sl2_smul, sl2_smul, mul_smul]

/-- Conjugation on the values on `W × SL₂(k)`. -/
@[simp]
theorem toMonoidHom_smul_apply (g : WithConv (H →ₐ[k] k)) (ψ : LArthurHom ρ η)
    (x : W × SL(2, k)) :
    (g • ψ).toMonoidHom x = inl g * ψ.toMonoidHom x * (inl g)⁻¹ := by
  rw [toMonoidHom_apply, toMonoidHom_apply, weil_smul_apply, sl2_smul, LGroup.algebraicHom_smul]
  simp [mul_assoc]

/-- The restriction of an Arthur homomorphism over `η` along a homomorphism `f : W' → W`. For a
local Weil map this is the localization at a place. -/
def comp {W' : Type*} [Monoid W'] (ψ : LArthurHom ρ η) (f : W' →* W) :
    LArthurHom ρ (η.comp f) where
  weil := ψ.weil.comp f
  right_weil w := by simp
  sl2 := ψ.sl2
  commute_weil_algebraicHom w s := by
    rw [MonoidHom.comp_apply]
    exact ψ.commute_weil_algebraicHom (f w) s

section Comp

variable {W' : Type*} [Monoid W'] (ψ : LArthurHom ρ η) (f : W' →* W)

/-- The restriction to `W'`. -/
@[simp]
theorem weil_comp : (ψ.comp f).weil = ψ.weil.comp f :=
  (rfl)

/-- Restriction along `W' → W` does not change the homomorphism from `SL₂`. -/
@[simp]
theorem sl2_comp : (ψ.comp f).sl2 = ψ.sl2 :=
  (rfl)

/-- The values of a restriction on `W' × SL₂(k)`. -/
@[simp]
theorem toMonoidHom_comp_apply (x : W' × SL(2, k)) :
    (ψ.comp f).toMonoidHom x = ψ.toMonoidHom (f x.1, x.2) := by
  simp [toMonoidHom_apply]

/-- Restriction along `W' → W` commutes with conjugation. -/
@[simp]
theorem smul_comp (g : WithConv (H →ₐ[k] k)) : (g • ψ).comp f = g • ψ.comp f :=
  LArthurHom.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- Restriction along the identity changes nothing. -/
@[simp]
theorem comp_id : ψ.comp (MonoidHom.id W) = ψ :=
  LArthurHom.ext (by simp) (by simp)

/-- Successive restrictions are restrictions along the composite. -/
@[simp]
theorem comp_comp {W'' : Type*} [Monoid W''] (g : W'' →* W') :
    (ψ.comp f).comp g = ψ.comp (f.comp g) :=
  LArthurHom.ext (by simp [MonoidHom.comp_assoc]) (by simp)

end Comp

/-- A homomorphism `φ : W → G(k) ⋊ Q` over `η`, as an Arthur homomorphism trivial on `SL₂`. -/
def ofWeil (φ : W →* LGroup ρ k) (hφ : ∀ w, (φ w).right = η w) : LArthurHom ρ η where
  weil := φ
  right_weil := hφ
  sl2 := CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H))
  commute_weil_algebraicHom w s := by
    rw [LGroup.algebraicHom_unitBialgHom_comp_counitBialgHom, one_apply]
    exact .one_right _

section OfWeil

variable (φ : W →* LGroup ρ k) (hφ : ∀ w, (φ w).right = η w)

/-- The restriction to `W` of the Arthur homomorphism of `φ` is `φ`. -/
@[simp]
theorem weil_ofWeil : (ofWeil φ hφ).weil = φ :=
  (rfl)

/-- The Arthur homomorphism of `φ` is trivial on `SL₂`. -/
@[simp]
theorem sl2_ofWeil : (ofWeil φ hφ).sl2 =
    CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)) :=
  (rfl)

/-- The Arthur homomorphism of `φ` is trivial on the points of `SL₂`. -/
theorem algebraicHom_sl2_ofWeil : LGroup.algebraicHom ρ (ofWeil φ hφ).sl2 = 1 := by
  rw [sl2_ofWeil, LGroup.algebraicHom_unitBialgHom_comp_counitBialgHom]

/-- The Arthur homomorphism of `φ` takes the value `φ w` at `(w, s)`. -/
@[simp]
theorem toMonoidHom_ofWeil_apply (x : W × SL(2, k)) : (ofWeil φ hφ).toMonoidHom x = φ x.1 := by
  rw [toMonoidHom_apply, algebraicHom_sl2_ofWeil, one_apply, mul_one, weil_ofWeil]

/-- Conjugating the Arthur homomorphism of `φ` conjugates `φ`. -/
@[simp]
theorem smul_ofWeil (g : WithConv (H →ₐ[k] k)) :
    g • ofWeil φ hφ =
      ofWeil ((MulAut.conj (inl g)).toMonoidHom.comp φ) fun w ↦ by simp [hφ] := by
  refine LArthurHom.ext (MonoidHom.ext fun w ↦ by simp) ?_
  rw [sl2_smul, sl2_ofWeil, sl2_ofWeil]
  -- `L` is given because the carrier of `coordinateHopfAlgebra k 2` is displayed as a quotient.
  exact CommHopfAlgCat.smul_hom_unit_comp_counit (L := SpecialLinear.coordinateHopfAlgebra k 2) g

/-- Restriction along `f : W' → W` of the Arthur homomorphism of `φ`. -/
@[simp]
theorem ofWeil_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    (ofWeil φ hφ).comp f = ofWeil (φ.comp f) fun w ↦ hφ (f w) :=
  LArthurHom.ext (by simp) (by simp)

end OfWeil

/-- A homomorphism `s : SL₂ → G` whose values commute with the image of `W` in `Q`, as an Arthur
homomorphism over `η` which is `w ↦ (1, η w)` on `W`. -/
def ofSl2 (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2)
    (hs : ∀ (w : W) (x : SL(2, k)), Commute (inr (η w)) (LGroup.algebraicHom ρ s x)) :
    LArthurHom ρ η where
  weil := inr.comp η
  right_weil w := by simp
  sl2 := s
  commute_weil_algebraicHom w x := by
    rw [MonoidHom.comp_apply]
    exact hs w x

section OfSl2

variable (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2)
  (hs : ∀ (w : W) (x : SL(2, k)), Commute (inr (η w)) (LGroup.algebraicHom ρ s x))

/-- The restriction to `W` of the Arthur homomorphism of `s : SL₂ → G` is `w ↦ (1, η w)`. -/
@[simp]
theorem weil_ofSl2 : (ofSl2 s hs).weil = inr.comp η :=
  (rfl)

/-- The restriction to `SL₂` of the Arthur homomorphism of `s : SL₂ → G` is `s`. -/
@[simp]
theorem sl2_ofSl2 : (ofSl2 s hs).sl2 = s :=
  (rfl)

/-- The value at `(w, x)` of the Arthur homomorphism of `s : SL₂ → G` is `(1, η w) s(x)`. -/
@[simp]
theorem toMonoidHom_ofSl2_apply (x : W × SL(2, k)) :
    (ofSl2 s hs).toMonoidHom x = inr (η x.1) * LGroup.algebraicHom ρ s x.2 := by
  rw [toMonoidHom_apply, weil_ofSl2, sl2_ofSl2, MonoidHom.comp_apply]

/-- Restriction along `f : W' → W` of the Arthur homomorphism of `s : SL₂ → G`. -/
@[simp]
theorem ofSl2_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    (ofSl2 s hs).comp f = ofSl2 (η := η.comp f) s fun w ↦ hs (f w) :=
  LArthurHom.ext (by simp [MonoidHom.comp_assoc]) (by simp)

end OfSl2

/-- **The opposite diagonal gives conjugate values.** There is a point `g` of `G` such that
conjugation by `g` takes `ψ(w, diag(u, u⁻¹))` to `ψ(w, diag(u⁻¹, u))` for all `w` and `u`. -/
theorem exists_toMonoidHom_diag2nUnit_inv (ψ : LArthurHom ρ η) :
    ∃ g : WithConv (H →ₐ[k] k), ∀ (w : W) (u : kˣ),
      ψ.toMonoidHom (w, diag2nUnit zero_ne_one u⁻¹) =
        inl g * ψ.toMonoidHom (w, diag2nUnit zero_ne_one u) * (inl g)⁻¹ := by
  refine ⟨(LGroup.algebraicHom ρ ψ.sl2 (transvectionWeylUnit zero_ne_one 1)).left, fun w u ↦ ?_⟩
  rw [SemidirectProduct.inl_left_of_right_eq_one (by simp),
    ← transvectionWeylUnit_mul_diag2nUnit_mul_inv zero_ne_one 1 u]
  simp only [toMonoidHom_apply, map_mul, map_inv, ← mul_assoc,
    (ψ.commute_weil_algebraicHom w (transvectionWeylUnit zero_ne_one 1)).eq]

/-! ### The nilpotent element -/

/-- The *nilpotent element* `N_ψ` in the Lie algebra of `G`: the image of the raising matrix under
the differential of `SL₂ → G`. -/
def nilpotent (ψ : LArthurHom ρ η) : Derivation k H (Bialgebra.CounitAlgebra k H k) :=
  (ArthurHom.ofSl2 W ψ.sl2).nilpotent

/-- The nilpotent element is that of the restriction to `SL₂`. -/
theorem nilpotent_def (ψ : LArthurHom ρ η) :
    ψ.nilpotent = (ArthurHom.ofSl2 W ψ.sl2).nilpotent :=
  (rfl)

/-- Conjugation by `g` replaces `N_ψ` by `Ad(g) N_ψ`. -/
@[simp]
theorem nilpotent_smul (g : WithConv (H →ₐ[k] k)) (ψ : LArthurHom ρ η) :
    (g • ψ).nilpotent =
      Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g) ψ.nilpotent := by
  rw [nilpotent_def, sl2_smul, ← ArthurHom.smul_ofSl2, ArthurHom.nilpotent_smul, nilpotent_def]

/-- Restriction along `W' → W` does not change `N_ψ`. -/
@[simp]
theorem nilpotent_comp {W' : Type*} [Monoid W'] (ψ : LArthurHom ρ η) (f : W' →* W) :
    (ψ.comp f).nilpotent = ψ.nilpotent := by
  rw [nilpotent_def, nilpotent_def, sl2_comp, ← ArthurHom.ofSl2_comp ψ.sl2 f,
    ArthurHom.nilpotent_comp]

/-- An Arthur homomorphism trivial on `SL₂` has zero nilpotent element. -/
@[simp]
theorem nilpotent_ofWeil (φ : W →* LGroup ρ k) (hφ : ∀ w, (φ w).right = η w) :
    (ofWeil φ hφ).nilpotent = 0 := by
  rw [← ArthurHom.nilpotent_ofWeil (1 : W →* WithConv (H →ₐ[k] k)), nilpotent_def]
  exact congrArg _ (ArthurHom.ext (by simp) (by simp))

/-- The nilpotent element of the Arthur homomorphism of `s : SL₂ → G` is that of `s`. -/
@[simp]
theorem nilpotent_ofSl2 (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2)
    (hs : ∀ (w : W) (x : SL(2, k)), Commute (inr (η w)) (LGroup.algebraicHom ρ s x)) :
    (ofSl2 s hs).nilpotent = (ArthurHom.ofSl2 W s).nilpotent := by
  rw [nilpotent_def, sl2_ofSl2]

/-- The orbit of `N_ψ` under the adjoint action of `G(k)`. -/
def nilpotentOrbit (ψ : LArthurHom ρ η) : Set (Derivation k H (Bialgebra.CounitAlgebra k H k)) :=
  Set.range fun g : WithConv (H →ₐ[k] k) ↦
    Derivation.adDerivationLieEquiv k (Derivation.pointInCounitAlgebra k g) ψ.nilpotent

/-- The orbit of `N_ψ` consists of the nilpotent elements of the conjugates of `ψ`. -/
theorem mem_nilpotentOrbit_iff {ψ : LArthurHom ρ η}
    {N : Derivation k H (Bialgebra.CounitAlgebra k H k)} :
    N ∈ ψ.nilpotentOrbit ↔ ∃ g : WithConv (H →ₐ[k] k), (g • ψ).nilpotent = N := by
  simp [nilpotentOrbit]

/-- Conjugate Arthur homomorphisms have the same nilpotent orbit. -/
@[simp]
theorem nilpotentOrbit_smul (g : WithConv (H →ₐ[k] k)) (ψ : LArthurHom ρ η) :
    (g • ψ).nilpotentOrbit = ψ.nilpotentOrbit := by
  ext N
  simp only [mem_nilpotentOrbit_iff, smul_smul]
  exact ((mul_right_surjective g).exists (p := fun x ↦ (x • ψ).nilpotent = N)).symm

/-- The element `N_ψ` lies in its orbit. -/
theorem nilpotent_mem_nilpotentOrbit (ψ : LArthurHom ρ η) : ψ.nilpotent ∈ ψ.nilpotentOrbit :=
  mem_nilpotentOrbit_iff.2 ⟨1, by rw [one_smul]⟩

/-- Restriction along `W' → W` does not change the nilpotent orbit. -/
@[simp]
theorem nilpotentOrbit_comp {W' : Type*} [Monoid W'] (ψ : LArthurHom ρ η) (f : W' →* W) :
    (ψ.comp f).nilpotentOrbit = ψ.nilpotentOrbit := by
  rw [nilpotentOrbit, nilpotent_comp, nilpotentOrbit]

/-- The nilpotent orbit of an Arthur homomorphism trivial on `SL₂` is zero. -/
@[simp]
theorem nilpotentOrbit_ofWeil (φ : W →* LGroup ρ k) (hφ : ∀ w, (φ w).right = η w) :
    (ofWeil φ hφ).nilpotentOrbit = {0} := by
  rw [nilpotentOrbit, nilpotent_ofWeil]
  simp only [map_zero, Set.range_const]

end CommRing

section Field

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type*} [Group Q]
  {ρ : Q →* Aut H} {W : Type*} [Monoid W] {η : W →* Q}

/-- The value of `ψ` at `(w, diag(u, u⁻¹))` is semisimple exactly when the value at `w` is. -/
@[simp]
theorem isSemisimple_toMonoidHom_diag2nUnit_iff [Finite ρ.range] (ψ : LArthurHom ρ η) (w : W)
    (u : kˣ) : LGroup.IsSemisimple (ψ.toMonoidHom (w, diag2nUnit zero_ne_one u)) ↔
      LGroup.IsSemisimple (ψ.weil w) := by
  rw [toMonoidHom_apply]
  exact (LGroup.isAlgebraic_algebraicHom ψ.sl2).isSemisimple_mul_diag2nUnit_iff
    (ψ.commute_weil_algebraicHom w _)

/-- In characteristic zero `N_ψ = 0` exactly when `ψ` is trivial on `SL₂`. -/
theorem nilpotent_eq_zero_iff [CharZero k] (ψ : LArthurHom ρ η) :
    ψ.nilpotent = 0 ↔ ψ = ofWeil ψ.weil ψ.right_weil := by
  refine ⟨fun h ↦ LArthurHom.ext (weil_ofWeil ..).symm ?_, fun h ↦ h ▸ nilpotent_ofWeil ..⟩
  rw [nilpotent_def, ArthurHom.nilpotent_eq_zero_iff] at h
  simpa using congrArg ArthurHom.sl2 h

section FiniteForm

variable {Q : Type u} [Group Q] [Finite Q] {ρ : Q →* Aut H} {η : W →* Q}

/-- **The Arthur homomorphism with values in the affine group `G ⋊ Q`**, for a finite group `Q` and
an infinite field `k`. Over such a field `SL₂(k)` is dense in `SL₂`, so that the values of `ψ` on
`W` centralize the homomorphism `SL₂ → G ⋊ Q` of affine groups. -/
def toArthurHom [Infinite k] (ψ : LArthurHom ρ η) :
    ArthurHom W (ConstantGroup.action ρ).coordinateHopfAlgebra where
  weil := (LGroup.toFiniteForm (MonoidHom.comp_id ρ)).comp ψ.weil
  sl2 := (ConstantGroup.action ρ).coordinateInl ≫ ψ.sl2
  weil_smul_sl2 w := by
    refine CommHopfAlgCat.hom_ext <| SpecialLinear.bialgHom_ext_of_forall_mapDomain_eq fun s ↦ ?_
    have h := (ψ.commute_weil_algebraicHom w s).map (LGroup.toFiniteForm (MonoidHom.comp_id ρ))
    rw [LGroup.toFiniteForm_algebraicHom] at h
    rw [CommHopfAlgCat.Hom.mapDomain_smul_apply_self, MonoidHom.comp_apply]
    exact mul_inv_eq_of_eq_mul h.eq

section ToArthurHom

variable [Infinite k] (ψ : LArthurHom ρ η)

/-- The restriction to `W` of the Arthur homomorphism with values in `G ⋊ Q`. -/
@[simp]
theorem weil_toArthurHom :
    ψ.toArthurHom.weil = (LGroup.toFiniteForm (MonoidHom.comp_id ρ)).comp ψ.weil :=
  (rfl)

/-- The restriction to `SL₂` of the Arthur homomorphism with values in `G ⋊ Q`. -/
@[simp]
theorem sl2_toArthurHom :
    ψ.toArthurHom.sl2 = (ConstantGroup.action ρ).coordinateInl ≫ ψ.sl2 :=
  (rfl)

/-- The values on `W × SL₂(k)` of the Arthur homomorphism with values in `G ⋊ Q`. -/
@[simp]
theorem toMonoidHom_toArthurHom :
    ψ.toArthurHom.toMonoidHom = (LGroup.toFiniteForm (MonoidHom.comp_id ρ)).comp ψ.toMonoidHom :=
  MonoidHom.ext fun x ↦ by
    simp only [MonoidHom.comp_apply, toMonoidHom_apply, map_mul, LGroup.toFiniteForm_algebraicHom,
      ArthurHom.toMonoidHom_apply, ArthurHom.sl2Points_apply, weil_toArthurHom, sl2_toArthurHom]

/-- The nilpotent element of the Arthur homomorphism with values in `G ⋊ Q` is the image of `N_ψ`
under the inclusion of the Lie algebra of `G`. -/
@[simp]
theorem nilpotent_toArthurHom :
    ψ.toArthurHom.nilpotent =
      derivationComp (B := k) (ConstantGroup.action ρ).coordinateInl.hom ψ.nilpotent := by
  simp only [nilpotent_def, ArthurHom.nilpotent_def, ArthurHom.differential_apply, sl2_toArthurHom,
    ArthurHom.sl2_ofSl2, CommHopfAlgCat.hom_comp, derivationComp_comp, LinearMap.comp_apply]

/-- Conjugation by a point of `G` becomes conjugation by its image in `G ⋊ Q`. -/
@[simp]
theorem toArthurHom_smul (g : WithConv (H →ₐ[k] k)) :
    (g • ψ).toArthurHom =
      BialgHom.mapDomain (ConstantGroup.action ρ).coordinateInl.hom g • ψ.toArthurHom := by
  refine ArthurHom.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · simp only [weil_toArthurHom, MonoidHom.comp_apply, weil_smul_apply, map_mul, map_inv,
      LGroup.toFiniteForm_inl, ArthurHom.weil_smul_apply]
  · rw [sl2_toArthurHom, sl2_smul, ArthurHom.sl2_smul, sl2_toArthurHom,
      CommHopfAlgCat.Hom.comp_smul]

/-- The comparison commutes with restriction along `f : W' → W`. -/
@[simp]
theorem toArthurHom_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    (ψ.comp f).toArthurHom = ψ.toArthurHom.comp f :=
  ArthurHom.ext (by simp [MonoidHom.comp_assoc]) (by simp)

/-- The comparison takes Arthur homomorphisms trivial on `SL₂` to such homomorphisms. -/
@[simp]
theorem toArthurHom_ofWeil (φ : W →* LGroup ρ k) (hφ : ∀ w, (φ w).right = η w) :
    (ofWeil φ hφ).toArthurHom =
      ArthurHom.ofWeil ((LGroup.toFiniteForm (MonoidHom.comp_id ρ)).comp φ) := by
  refine ArthurHom.ext (by simp) (CommHopfAlgCat.hom_ext ?_)
  rw [sl2_toArthurHom, sl2_ofWeil, ArthurHom.sl2_ofWeil, CommHopfAlgCat.hom_comp,
    CommHopfAlgCat.hom_ofHom, CommHopfAlgCat.hom_ofHom,
    BialgHom.unitBialgHom_comp_counitBialgHom_comp]

end ToArthurHom

end FiniteForm

end Field

end LArthurHom

end TauCeti.Langlands
