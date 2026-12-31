/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.HomConjugation
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Representation.SemisimplePoint.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Coroot
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Derived
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.FiniteQuotient
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Weyl

/-!
# Arthur homomorphisms with values in an affine group

Let `G` be an affine group over `k` with coordinate Hopf algebra `H`, and let `W` be a group, in
practice the Weil group of a local or global function field. (Only the monoid structure of `W` is
used.) An *Arthur homomorphism*
`TauCeti.Langlands.ArthurHom W H` is a homomorphism `W → G(k)` together with an algebraic
homomorphism `SL₂ → G` centralized by the image of `W`. It gives a homomorphism
`W × SL₂(k) → G(k)` which is algebraic on the second factor. In the application `G` is the L-group
of a reductive group over an algebraic closure of `ℚ_ℓ`.

For a character `χ : W → kˣ`, thought of as a square root of the norm character, the *Langlands
homomorphism* associated with `ψ` is `w ↦ ψ(w, diag(χ w, (χ w)⁻¹))`. If `Φ` is a geometric
Frobenius at a place with residue field of cardinality `q` and `χ Φ = q ^ (1/2)`, its value at `Φ`
is `ψ(Φ, diag(q ^ (1/2), q ^ (-1/2)))`, the evaluation of `ψ` that is compared with a Satake
parameter. The square root is chosen through `χ`, and no choice is made here.

The points of `G` act on Arthur homomorphisms by conjugation, and all constructions below are
equivariant. When `G` is an L-group, equivalence of Arthur homomorphisms is conjugacy under the
points of the dual group, that is, under a subgroup of `G(k)`; it is the orbit relation of the
restricted action.

This `SL₂` is not the monodromy of a Weil–Deligne representation: it is part of the homomorphism,
while the Weil group itself is allowed to be ramified. No topology on `W`, no finiteness of the
field of definition and no boundedness of the image of `W` is imposed.

## Main definitions

* `TauCeti.Langlands.ArthurHom`: Arthur homomorphisms.
* `TauCeti.Langlands.ArthurHom.toMonoidHom`: the homomorphism `W × SL₂(k) → G(k)`.
* `TauCeti.Langlands.ArthurHom.map`, `TauCeti.Langlands.ArthurHom.comp`: composition with a
  homomorphism of affine groups, and restriction along a homomorphism `W' → W`, for example from
  a local to a global Weil group.
* `TauCeti.Langlands.ArthurHom.ofWeil`, `TauCeti.Langlands.ArthurHom.ofSl2`: the Arthur
  homomorphisms trivial on `SL₂`, respectively on `W`.
* `TauCeti.Langlands.ArthurHom.cocharacter`: the restriction to the diagonal torus of `SL₂`.
* `TauCeti.Langlands.ArthurHom.langlandsHom`: the associated Langlands homomorphism.
* `TauCeti.Langlands.ArthurHom.centralTwist`: the product of the restriction to `W` with a
  homomorphism to the centre of `G`.

## Main results

* `TauCeti.Langlands.ArthurHom.langlandsHom_smul_apply`,
  `TauCeti.Langlands.ArthurHom.langlandsHom_map`, `TauCeti.Langlands.ArthurHom.langlandsHom_comp`:
  its naturality.
* `TauCeti.Langlands.ArthurHom.isConj_langlandsHom_inv`: replacing `χ` by `χ⁻¹` replaces its values
  by conjugates.
* `TauCeti.Langlands.ArthurHom.langlandsHom_centralTwist_apply`: a central twist multiplies the
  Langlands homomorphism by the same central character.
* `TauCeti.Langlands.ArthurHom.isSemisimplePoint_langlandsHom_iff`: its value at `w` is semisimple
  exactly when `ψ(w)` is.
* `TauCeti.Langlands.ArthurHom.map_langlandsHom_eq_map_weil`: in characteristic zero its value at
  `w` has the same image as `ψ(w)` in every finite quotient of `G(k)`. For an L-group this says
  that both lie over the same element of the Galois group. In characteristic `p` this holds for
  quotients of order prime to `p`
  (`TauCeti.Langlands.ArthurHom.map_langlandsHom_eq_map_weil_of_card_units_cast_ne_zero`).
* `TauCeti.Langlands.ArthurHom.characterValue_langlandsHom`: it has the same image as `ψ(w)` under
  every character of `G`.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §1.2.
* J. Arthur, *Unipotent automorphic representations: conjectures*, Astérisque 171–172 (1989), §4.
-/

public section

open CategoryTheory TauCeti.Cocharacter WithConv
open scoped MatrixGroups

namespace TauCeti.Langlands

universe u

/-- An *Arthur homomorphism* from `W × SL₂` to the affine group `G` with coordinate Hopf algebra `H`
over `k`: a homomorphism from `W` to the points of `G` and an algebraic homomorphism `SL₂ → G`,
given by its map on coordinates, such that conjugation by the image of `W` fixes the latter. This
last condition says that the image of `W` commutes with the image of `SL₂` on points with values in
every `k`-algebra. -/
@[ext]
structure ArthurHom (W : Type*) [Monoid W] {k : Type u} [CommRing k]
    (H : CommHopfAlgCat.{u} k) where
  /-- The restriction to `W`. -/
  weil : W →* WithConv (H →ₐ[k] k)
  /-- The restriction to `SL₂`, in Hopf coordinates. -/
  sl2 : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2
  /-- The image of `W` centralizes the homomorphism from `SL₂`. -/
  weil_smul_sl2 (w : W) : weil w • sl2 = sl2

namespace ArthurHom

variable {W : Type*} [Monoid W] {k : Type u} [CommRing k] {H H' H'' : CommHopfAlgCat.{u} k}

attribute [simp] weil_smul_sl2

/-! ### Values on `W × SL₂(k)` -/

/-- The homomorphism `SL₂(k) → G(k)` on points. -/
noncomputable def sl2Points (ψ : ArthurHom W H) : SL(2, k) →* WithConv (H →ₐ[k] k) :=
  (BialgHom.mapDomain ψ.sl2.hom).comp
    (SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm.toMonoidHom

/-- The map on points is precomposition with the map on coordinates. -/
theorem sl2Points_apply (ψ : ArthurHom W H) (s : SL(2, k)) :
    ψ.sl2Points s =
      BialgHom.mapDomain ψ.sl2.hom ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s) :=
  (rfl)

/-- The images of `W` and `SL₂(k)` commute. -/
theorem commute_weil_sl2Points (ψ : ArthurHom W H) (w : W) (s : SL(2, k)) :
    Commute (ψ.weil w) (ψ.sl2Points s) := by
  rw [sl2Points_apply]
  have h := (CommHopfAlgCat.Hom.mem_stabilizer_iff ψ.sl2 (ψ.weil w)).mp
    (MulAction.mem_stabilizer_iff.mpr (ψ.weil_smul_sl2 w))
    (CommAlgCat.of k k) ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s)
  rwa [HopfAlgebra.extendPoint_self] at h

/-- The homomorphism `W × SL₂(k) → G(k)` given by `(w, s) ↦ ψ(w) ψ(s)`. -/
noncomputable def toMonoidHom (ψ : ArthurHom W H) : W × SL(2, k) →* WithConv (H →ₐ[k] k) :=
  ψ.weil.noncommCoprod ψ.sl2Points ψ.commute_weil_sl2Points

/-- The value at `(w, s)` is the product of the values at `w` and `s`. -/
theorem toMonoidHom_apply (ψ : ArthurHom W H) (x : W × SL(2, k)) :
    ψ.toMonoidHom x = ψ.weil x.1 * ψ.sl2Points x.2 :=
  (rfl)

/-! ### Conjugation -/

/-- The points of `G` conjugate Arthur homomorphisms. -/
noncomputable instance : SMul (WithConv (H →ₐ[k] k)) (ArthurHom W H) where
  smul g ψ :=
    { weil := (MulAut.conj g).toMonoidHom.comp ψ.weil
      sl2 := g • ψ.sl2
      weil_smul_sl2 := fun w ↦ by
        rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, mul_smul, mul_smul,
          inv_smul_smul, ψ.weil_smul_sl2 w] }

/-- Conjugation on the restriction to `W`. -/
@[simp]
theorem weil_smul_apply (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) (w : W) :
    (g • ψ).weil w = g * ψ.weil w * g⁻¹ :=
  (rfl)

/-- Conjugation on the restriction to `SL₂`. -/
@[simp]
theorem sl2_smul (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) : (g • ψ).sl2 = g • ψ.sl2 :=
  (rfl)

/-- The points of `G` act on Arthur homomorphisms by conjugation. -/
noncomputable instance : MulAction (WithConv (H →ₐ[k] k)) (ArthurHom W H) where
  one_smul ψ := by
    ext1
    · exact MonoidHom.ext fun w ↦ by simp
    · rw [sl2_smul, one_smul]
  mul_smul g h ψ := by
    ext1
    · exact MonoidHom.ext fun w ↦ by simp [mul_assoc]
    · rw [sl2_smul, sl2_smul, sl2_smul, mul_smul]

/-- Conjugation on the values at points of `SL₂`. -/
@[simp]
theorem sl2Points_smul_apply (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) (s : SL(2, k)) :
    (g • ψ).sl2Points s = g * ψ.sl2Points s * g⁻¹ := by
  simp only [sl2Points_apply, sl2_smul]
  have h := CommHopfAlgCat.Hom.mapDomain_smul_apply ψ.sl2 g (CommAlgCat.of k k)
    ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm s)
  rwa [HopfAlgebra.extendPoint_self] at h

/-- Conjugation on the values on `W × SL₂(k)`. -/
@[simp]
theorem toMonoidHom_smul_apply (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) (x : W × SL(2, k)) :
    (g • ψ).toMonoidHom x = g * ψ.toMonoidHom x * g⁻¹ := by
  simp [toMonoidHom_apply, mul_assoc]

/-! ### Functoriality -/

/-- The composite of an Arthur homomorphism with a homomorphism `G → G'` of affine groups, given
by its map `f` on coordinates. -/
noncomputable def map (f : H' ⟶ H) (ψ : ArthurHom W H) : ArthurHom W H' where
  weil := (BialgHom.mapDomain f.hom).comp ψ.weil
  sl2 := f ≫ ψ.sl2
  weil_smul_sl2 w := by
    rw [MonoidHom.comp_apply, ← CommHopfAlgCat.Hom.comp_smul, ψ.weil_smul_sl2]

/-- The restriction to `W` of the composite with a homomorphism of affine groups. -/
@[simp]
theorem weil_map (f : H' ⟶ H) (ψ : ArthurHom W H) :
    (ψ.map f).weil = (BialgHom.mapDomain f.hom).comp ψ.weil :=
  (rfl)

/-- The restriction to `SL₂` of the composite with a homomorphism of affine groups. -/
@[simp]
theorem sl2_map (f : H' ⟶ H) (ψ : ArthurHom W H) : (ψ.map f).sl2 = f ≫ ψ.sl2 :=
  (rfl)

/-- Composition with the identity changes nothing. -/
@[simp]
theorem map_id (ψ : ArthurHom W H) : ψ.map (𝟙 H) = ψ := by
  ext1
  · exact MonoidHom.ext fun w ↦ by simp
  · simp

/-- Successive composites are composites with the composition. -/
@[simp]
theorem map_map (g : H'' ⟶ H') (f : H' ⟶ H) (ψ : ArthurHom W H) :
    (ψ.map f).map g = ψ.map (g ≫ f) := by
  ext1
  · exact MonoidHom.ext fun w ↦ by simp [AlgHom.comp_assoc]
  · simp

/-- Composition with `G → G'` intertwines conjugation along the map on points. -/
@[simp]
theorem map_smul (f : H' ⟶ H) (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) :
    (g • ψ).map f = BialgHom.mapDomain f.hom g • ψ.map f := by
  ext1
  · exact MonoidHom.ext fun w ↦ by simp [-BialgHom.mapDomain_apply]
  · rw [sl2_map, sl2_smul, sl2_smul, sl2_map, CommHopfAlgCat.Hom.comp_smul]

/-- The values of a composite at points of `SL₂`. -/
@[simp]
theorem sl2Points_map_apply (f : H' ⟶ H) (ψ : ArthurHom W H) (s : SL(2, k)) :
    (ψ.map f).sl2Points s = BialgHom.mapDomain f.hom (ψ.sl2Points s) := by
  simp [sl2Points_apply, AlgHom.comp_assoc]

/-- The values of a composite on `W × SL₂(k)`. -/
@[simp]
theorem toMonoidHom_map (f : H' ⟶ H) (ψ : ArthurHom W H) :
    (ψ.map f).toMonoidHom = (BialgHom.mapDomain f.hom).comp ψ.toMonoidHom :=
  MonoidHom.ext fun x ↦ by
    simp [-BialgHom.mapDomain_apply, toMonoidHom_apply, sl2Points_map_apply]

/-- The restriction of an Arthur homomorphism along a homomorphism `f : W' → W`. For the inclusion
of a decomposition group this is the localization at a place. -/
noncomputable def comp {W' : Type*} [Monoid W'] (ψ : ArthurHom W H) (f : W' →* W) :
    ArthurHom W' H where
  weil := ψ.weil.comp f
  sl2 := ψ.sl2
  weil_smul_sl2 w := ψ.weil_smul_sl2 (f w)

section Comp

variable {W' : Type*} [Monoid W'] (ψ : ArthurHom W H) (f : W' →* W)

/-- The restriction to `W'`. -/
@[simp]
theorem weil_comp : (ψ.comp f).weil = ψ.weil.comp f :=
  (rfl)

/-- Restriction along `W' → W` does not change the homomorphism from `SL₂`. -/
@[simp]
theorem sl2_comp : (ψ.comp f).sl2 = ψ.sl2 :=
  (rfl)

/-- Restriction along `W' → W` does not change the values at points of `SL₂`. -/
@[simp]
theorem sl2Points_comp : (ψ.comp f).sl2Points = ψ.sl2Points :=
  MonoidHom.ext fun s ↦ by simp [sl2Points_apply]

/-- The values of a restriction on `W' × SL₂(k)`. -/
@[simp]
theorem toMonoidHom_comp :
    (ψ.comp f).toMonoidHom = ψ.toMonoidHom.comp (f.prodMap (MonoidHom.id _)) :=
  MonoidHom.ext fun x ↦ by simp [toMonoidHom_apply]

/-- Restriction along `W' → W` commutes with conjugation. -/
@[simp]
theorem smul_comp (g : WithConv (H →ₐ[k] k)) : (g • ψ).comp f = g • ψ.comp f :=
  ArthurHom.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- Restriction along the identity changes nothing. -/
@[simp]
theorem comp_id : ψ.comp (MonoidHom.id W) = ψ :=
  ArthurHom.ext (by simp) (by simp)

/-- Successive restrictions are restrictions along the composite. -/
@[simp]
theorem comp_comp {W'' : Type*} [Monoid W''] (g : W'' →* W') :
    (ψ.comp f).comp g = ψ.comp (f.comp g) :=
  ArthurHom.ext (by simp [MonoidHom.comp_assoc]) (by simp)

/-- Restriction along `W' → W` commutes with composition with a homomorphism of affine groups. -/
@[simp]
theorem map_comp (g : H' ⟶ H) : (ψ.comp f).map g = (ψ.map g).comp f :=
  ArthurHom.ext (by simp [MonoidHom.comp_assoc]) (by simp)

end Comp

/-! ### Homomorphisms trivial on `SL₂` -/

/-- A homomorphism `φ : W → G(k)`, as an Arthur homomorphism trivial on `SL₂`. -/
noncomputable def ofWeil (φ : W →* WithConv (H →ₐ[k] k)) : ArthurHom W H where
  weil := φ
  sl2 := CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H))
  weil_smul_sl2 w :=
    CommHopfAlgCat.smul_hom_unit_comp_counit (L := SpecialLinear.coordinateHopfAlgebra k 2) (φ w)

section OfWeil

variable (φ : W →* WithConv (H →ₐ[k] k))

/-- The restriction to `W` of the Arthur homomorphism of `φ` is `φ`. -/
@[simp]
theorem weil_ofWeil : (ofWeil φ).weil = φ :=
  (rfl)

/-- The Arthur homomorphism of `φ` is trivial on `SL₂`. -/
@[simp]
theorem sl2_ofWeil : (ofWeil φ).sl2 =
    CommHopfAlgCat.ofHom ((Bialgebra.unitBialgHom k _).comp (Bialgebra.counitBialgHom k H)) :=
  (rfl)

/-- The Arthur homomorphism of `φ` is trivial on the points of `SL₂`. -/
@[simp]
theorem sl2Points_ofWeil : (ofWeil φ).sl2Points = 1 := by
  refine MonoidHom.ext fun s ↦ ?_
  rw [sl2Points_apply, sl2_ofWeil, CommHopfAlgCat.hom_ofHom,
    BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, one_apply]

/-- The Arthur homomorphism of `φ` takes the value `φ w` at `(w, s)`. -/
@[simp]
theorem toMonoidHom_ofWeil : (ofWeil φ).toMonoidHom = φ.comp (MonoidHom.fst _ _) :=
  MonoidHom.ext fun x ↦ by simp [toMonoidHom_apply]

/-- Conjugating the Arthur homomorphism of `φ` conjugates `φ`. -/
@[simp]
theorem smul_ofWeil (g : WithConv (H →ₐ[k] k)) :
    g • ofWeil φ = ofWeil ((MulAut.conj g).toMonoidHom.comp φ) := by
  refine ArthurHom.ext (MonoidHom.ext fun w ↦ by simp) ?_
  rw [sl2_smul, sl2_ofWeil, sl2_ofWeil]
  -- `L` is given because the carrier of `coordinateHopfAlgebra k 2` is displayed as a quotient.
  exact CommHopfAlgCat.smul_hom_unit_comp_counit (L := SpecialLinear.coordinateHopfAlgebra k 2) g

/-- Composition with a homomorphism of affine groups on the Arthur homomorphism of `φ`. -/
@[simp]
theorem map_ofWeil (f : H' ⟶ H) :
    (ofWeil φ).map f = ofWeil ((BialgHom.mapDomain f.hom).comp φ) := by
  refine ArthurHom.ext (by simp) (CommHopfAlgCat.hom_ext <| BialgHom.ext fun x ↦ ?_)
  simp

/-- Restriction along `f : W' → W` of the Arthur homomorphism of `φ`. -/
@[simp]
theorem ofWeil_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    (ofWeil φ).comp f = ofWeil (φ.comp f) :=
  ArthurHom.ext (by simp) (by simp)

end OfWeil

/-! ### Homomorphisms trivial on `W` -/

variable (W) in
/-- An algebraic homomorphism `SL₂ → G`, as an Arthur homomorphism trivial on `W`. -/
noncomputable def ofSl2 (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) : ArthurHom W H where
  weil := 1
  sl2 := s
  weil_smul_sl2 _ := one_smul _ s

section OfSl2

variable (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2)

/-- The Arthur homomorphism of `s : SL₂ → G` is trivial on `W`. -/
@[simp]
theorem weil_ofSl2 : (ofSl2 W s).weil = 1 :=
  (rfl)

/-- The restriction to `SL₂` of the Arthur homomorphism of `s : SL₂ → G` is `s`. -/
@[simp]
theorem sl2_ofSl2 : (ofSl2 W s).sl2 = s :=
  (rfl)

/-- The values at points of `SL₂` of the Arthur homomorphism of `s` are those of `s`. -/
@[simp]
theorem sl2Points_ofSl2_apply (x : SL(2, k)) : (ofSl2 W s).sl2Points x =
    BialgHom.mapDomain s.hom ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm x) := by
  rw [sl2Points_apply, sl2_ofSl2]

/-- The value at `(w, x)` of the Arthur homomorphism of `s` is that of `s` at `x`. -/
@[simp]
theorem toMonoidHom_ofSl2_apply (x : W × SL(2, k)) : (ofSl2 W s).toMonoidHom x =
    BialgHom.mapDomain s.hom ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm x.2) := by
  rw [toMonoidHom_apply, weil_ofSl2, one_apply, one_mul, sl2Points_ofSl2_apply]

/-- Conjugating the Arthur homomorphism of `s` conjugates `s`. -/
@[simp]
theorem smul_ofSl2 (g : WithConv (H →ₐ[k] k)) : g • ofSl2 W s = ofSl2 W (g • s) :=
  ArthurHom.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- Restriction along `f : W' → W` of the Arthur homomorphism of `s`. -/
@[simp]
theorem ofSl2_comp {W' : Type*} [Monoid W'] (f : W' →* W) : (ofSl2 W s).comp f = ofSl2 W' s :=
  ArthurHom.ext (by simp) (by simp)

/-- Composition with a homomorphism of affine groups on the Arthur homomorphism of `s`. -/
@[simp]
theorem map_ofSl2 (f : H' ⟶ H) : (ofSl2 W s).map f = ofSl2 W (f ≫ s) :=
  ArthurHom.ext (MonoidHom.ext fun w ↦ by simp [-BialgHom.mapDomain_apply]) (by simp)

end OfSl2

/-! ### The restriction to the diagonal torus of `SL₂` -/

/-- The cocharacter `u ↦ ψ(diag(u, u⁻¹))` of `G`. -/
noncomputable def cocharacter (ψ : ArthurHom W H) : H →ₐc[k] LaurentPolynomial k :=
  (SpecialLinear.simpleCorootCocharacter 1 k 0).comp ψ.sl2.hom

/-- The cocharacter is the composite of `u ↦ diag(u, u⁻¹)` with `SL₂ → G`. -/
theorem cocharacter_def (ψ : ArthurHom W H) :
    ψ.cocharacter = (SpecialLinear.simpleCorootCocharacter 1 k 0).comp ψ.sl2.hom :=
  (rfl)

/-- The value of the cocharacter at a unit `u` is `ψ(diag(u, u⁻¹))`. -/
theorem pointsHom_cocharacter (ψ : ArthurHom W H) (u : kˣ) :
    pointsHom k ψ.cocharacter u =
      ψ.sl2Points (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one u) := by
  rw [sl2Points_apply,
    ← SpecialLinear.pointsMulEquiv_pointsHom_simpleCorootCocharacter_zero (R := k),
    MulEquiv.symm_apply_apply]
  simp [cocharacter_def, pointsHom_apply, AlgHom.comp_assoc]

/-- The image of `W` commutes with the values of the cocharacter. -/
theorem commute_weil_pointsHom_cocharacter (ψ : ArthurHom W H) (w : W) (u : kˣ) :
    Commute (ψ.weil w) (pointsHom k ψ.cocharacter u) := by
  rw [pointsHom_cocharacter]
  exact ψ.commute_weil_sl2Points w _

/-- Conjugation of an Arthur homomorphism conjugates its cocharacter. -/
@[simp]
theorem cocharacter_smul (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) :
    (g • ψ).cocharacter = ψ.cocharacter.conjCocharacter g := by
  rw [cocharacter_def, cocharacter_def, sl2_smul, BialgHom.comp_smul_hom_eq_conjCocharacter]

/-- The cocharacter of the composite with a homomorphism of affine groups. -/
@[simp]
theorem cocharacter_map (f : H' ⟶ H) (ψ : ArthurHom W H) :
    (ψ.map f).cocharacter = ψ.cocharacter.comp f.hom := by
  rw [cocharacter_def, cocharacter_def, sl2_map, CommHopfAlgCat.hom_comp, BialgHom.comp_assoc]

/-- Restriction along `W' → W` does not change the cocharacter. -/
@[simp]
theorem cocharacter_comp {W' : Type*} [Monoid W'] (ψ : ArthurHom W H) (f : W' →* W) :
    (ψ.comp f).cocharacter = ψ.cocharacter := by
  rw [cocharacter_def, cocharacter_def, sl2_comp]

/-- The cocharacter of an Arthur homomorphism trivial on `SL₂` is trivial. -/
@[simp]
theorem cocharacter_ofWeil (φ : W →* WithConv (H →ₐ[k] k)) :
    (ofWeil φ).cocharacter = trivialCocharacter k H := by
  refine BialgHom.ext fun x ↦ ?_
  rw [cocharacter_def, sl2_ofWeil, CommHopfAlgCat.hom_ofHom, trivialCocharacter_def,
    BialgHom.comp_apply, BialgHom.comp_apply, BialgHom.comp_apply, Bialgebra.unitBialgHom_apply,
    Bialgebra.unitBialgHom_apply, AlgHomClass.commutes]

/-- The cocharacter of the Arthur homomorphism of `s : SL₂ → G` is the restriction of `s`. -/
@[simp]
theorem cocharacter_ofSl2 (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) :
    (ofSl2 W s).cocharacter = (SpecialLinear.simpleCorootCocharacter 1 k 0).comp s.hom := by
  rw [cocharacter_def, sl2_ofSl2]

/-- The image of `W` centralizes the cocharacter. -/
@[simp]
theorem conjCocharacter_weil_cocharacter (ψ : ArthurHom W H) (w : W) :
    ψ.cocharacter.conjCocharacter (ψ.weil w) = ψ.cocharacter := by
  rw [cocharacter_def, ← BialgHom.comp_smul_hom_eq_conjCocharacter, ψ.weil_smul_sl2]

/-! ### The associated Langlands homomorphism -/

/-- The *Langlands homomorphism* `w ↦ ψ(w, diag(χ w, (χ w)⁻¹))` associated with an Arthur
homomorphism `ψ` and a character `χ : W → kˣ`, usually a square root of the norm character. -/
noncomputable def langlandsHom (ψ : ArthurHom W H) (χ : W →* kˣ) : W →* WithConv (H →ₐ[k] k) :=
  (ψ.weil.noncommCoprod (pointsHom k ψ.cocharacter) ψ.commute_weil_pointsHom_cocharacter).comp
    ((MonoidHom.id W).prod χ)

/-- The Langlands homomorphism in terms of the cocharacter. -/
theorem langlandsHom_apply (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W) :
    ψ.langlandsHom χ w = ψ.weil w * pointsHom k ψ.cocharacter (χ w) :=
  (rfl)

/-- The Langlands homomorphism is evaluation of `ψ` at `(w, diag(χ w, (χ w)⁻¹))`. -/
theorem langlandsHom_apply_eq_toMonoidHom (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W) :
    ψ.langlandsHom χ w =
      ψ.toMonoidHom (w, Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (χ w)) := by
  rw [langlandsHom_apply, pointsHom_cocharacter, toMonoidHom_apply]

/-- For the trivial character, the Langlands homomorphism is the restriction to `W`. -/
@[simp]
theorem langlandsHom_one (ψ : ArthurHom W H) : ψ.langlandsHom 1 = ψ.weil :=
  MonoidHom.ext fun w ↦ by rw [langlandsHom_apply, one_apply, map_one, mul_one]

/-- Conjugate Arthur homomorphisms have conjugate Langlands homomorphisms. -/
@[simp]
theorem langlandsHom_smul_apply (g : WithConv (H →ₐ[k] k)) (ψ : ArthurHom W H) (χ : W →* kˣ)
    (w : W) : (g • ψ).langlandsHom χ w = g * ψ.langlandsHom χ w * g⁻¹ := by
  rw [langlandsHom_apply_eq_toMonoidHom, toMonoidHom_smul_apply, langlandsHom_apply_eq_toMonoidHom]

/-- Replacing `χ` by its inverse replaces the value at `w` of the Langlands homomorphism by a
conjugate: the Weyl element of `SL₂` exchanges `diag(u, u⁻¹)` and `diag(u⁻¹, u)`. -/
theorem isConj_langlandsHom_inv (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W) :
    IsConj (ψ.langlandsHom χ w) (ψ.langlandsHom χ⁻¹ w) := by
  refine isConj_iff.mpr
    ⟨ψ.sl2Points (Matrix.SpecialLinearGroup.transvectionWeylUnit zero_ne_one 1), ?_⟩
  have hc := ψ.commute_weil_sl2Points w
    (Matrix.SpecialLinearGroup.transvectionWeylUnit zero_ne_one 1)
  simp only [langlandsHom_apply, pointsHom_cocharacter, inv_apply]
  rw [← Matrix.SpecialLinearGroup.transvectionWeylUnit_mul_diag2nUnit_mul_inv zero_ne_one 1 (χ w)]
  simp only [map_mul, map_inv, ← mul_assoc, hc.eq]

/-- The Langlands homomorphism is natural in the affine group. -/
@[simp]
theorem langlandsHom_map (f : H' ⟶ H) (ψ : ArthurHom W H) (χ : W →* kˣ) :
    (ψ.map f).langlandsHom χ = (BialgHom.mapDomain f.hom).comp (ψ.langlandsHom χ) :=
  MonoidHom.ext fun w ↦ by
    rw [langlandsHom_apply_eq_toMonoidHom, toMonoidHom_map, MonoidHom.comp_apply,
      MonoidHom.comp_apply, langlandsHom_apply_eq_toMonoidHom]

/-- The Langlands homomorphism is compatible with restriction along `W' → W`. -/
@[simp]
theorem langlandsHom_comp {W' : Type*} [Monoid W'] (ψ : ArthurHom W H) (f : W' →* W)
    (χ : W →* kˣ) : (ψ.comp f).langlandsHom (χ.comp f) = (ψ.langlandsHom χ).comp f :=
  MonoidHom.ext fun w ↦ by simp [langlandsHom_apply]

/-- For an Arthur homomorphism trivial on `SL₂`, the Langlands homomorphism is the restriction to
`W`, whatever `χ` is. -/
@[simp]
theorem langlandsHom_ofWeil (φ : W →* WithConv (H →ₐ[k] k)) (χ : W →* kˣ) :
    (ofWeil φ).langlandsHom χ = φ :=
  MonoidHom.ext fun w ↦ by rw [langlandsHom_apply, pointsHom_cocharacter]; simp

/-- For the Arthur homomorphism of `s : SL₂ → G`, the value of the Langlands homomorphism at `w` is
`s(diag(χ w, (χ w)⁻¹))`. -/
@[simp]
theorem langlandsHom_ofSl2_apply (s : H ⟶ SpecialLinear.coordinateHopfAlgebra k 2) (χ : W →* kˣ)
    (w : W) : (ofSl2 W s).langlandsHom χ w =
      BialgHom.mapDomain s.hom ((SpecialLinear.pointsMulEquiv (R := k) (A := k) 2).symm
        (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (χ w))) := by
  rw [langlandsHom_apply, pointsHom_cocharacter, sl2Points_ofSl2_apply, weil_ofSl2, one_apply,
    one_mul]

/-! ### Central twists -/

section CentralTwist

open scoped IsMulCommutative

/-- The **central twist** of an Arthur homomorphism `ψ` by a homomorphism `z` from `W` to the
centre of `G`: its restriction to `W` is `w ↦ z(w) ψ(w)`, and its restriction to `SL₂` is that of
`ψ`. The centre is that of the group scheme: its points stay central after every change of
coefficients (`TauCeti.HopfAlgebra.center`). -/
noncomputable def centralTwist (ψ : ArthurHom W H) (z : W →* HopfAlgebra.center k H k) :
    ArthurHom W H where
  weil := HopfAlgebra.centralTwist z ψ.weil
  sl2 := ψ.sl2
  weil_smul_sl2 w := by
    rw [HopfAlgebra.centralTwist_apply, mul_smul, ψ.weil_smul_sl2, CommHopfAlgCat.smul_hom_def,
      (H.innerConjugationIso_eq_refl_iff _).2 (HopfAlgebra.mem_center.1 (z w).property),
      Iso.refl_hom, Category.id_comp]

variable (ψ : ArthurHom W H) (z z' : W →* HopfAlgebra.center k H k)

/-- The restriction of a central twist to `W`. -/
@[simp]
theorem weil_centralTwist_apply (w : W) : (ψ.centralTwist z).weil w = z w * ψ.weil w :=
  HopfAlgebra.centralTwist_apply z ψ.weil w

/-- A central twist does not change the restriction to `SL₂`. -/
@[simp]
theorem sl2_centralTwist : (ψ.centralTwist z).sl2 = ψ.sl2 :=
  (rfl)

/-- A central twist does not change the values at points of `SL₂`. -/
@[simp]
theorem sl2Points_centralTwist : (ψ.centralTwist z).sl2Points = ψ.sl2Points := by
  rw [sl2Points, sl2Points, sl2_centralTwist]

/-- The values on `W × SL₂(k)` of a central twist. -/
@[simp]
theorem toMonoidHom_centralTwist_apply (x : W × SL(2, k)) :
    (ψ.centralTwist z).toMonoidHom x = z x.1 * ψ.toMonoidHom x := by
  rw [toMonoidHom_apply, toMonoidHom_apply, weil_centralTwist_apply, sl2Points_centralTwist,
    mul_assoc]

/-- A central twist does not change the cocharacter. -/
@[simp]
theorem cocharacter_centralTwist : (ψ.centralTwist z).cocharacter = ψ.cocharacter := by
  rw [cocharacter_def, cocharacter_def, sl2_centralTwist]

/-- The Langlands homomorphism of a central twist is the central twist of the Langlands
homomorphism. -/
@[simp]
theorem langlandsHom_centralTwist_apply (χ : W →* kˣ) (w : W) :
    (ψ.centralTwist z).langlandsHom χ w = z w * ψ.langlandsHom χ w := by
  rw [langlandsHom_apply, langlandsHom_apply, weil_centralTwist_apply, cocharacter_centralTwist,
    mul_assoc]

/-- The twist by the trivial homomorphism is the identity. -/
@[simp]
theorem centralTwist_one : ψ.centralTwist 1 = ψ := by
  ext1
  · exact MonoidHom.ext fun w ↦ by simp
  · exact sl2_centralTwist ψ 1

/-- Twisting by `z` and then by `z'` is twisting by `z' * z`. -/
@[simp]
theorem centralTwist_centralTwist :
    (ψ.centralTwist z).centralTwist z' = ψ.centralTwist (z' * z) := by
  ext1
  · exact MonoidHom.ext fun w ↦ by simp [mul_assoc]
  · simp only [sl2_centralTwist]

/-- Central twists commute with conjugation. -/
@[simp]
theorem smul_centralTwist (g : WithConv (H →ₐ[k] k)) :
    g • ψ.centralTwist z = (g • ψ).centralTwist z := by
  ext1
  · exact MonoidHom.ext fun w ↦ by
      simp only [weil_smul_apply, weil_centralTwist_apply, ← mul_assoc,
        ((HopfAlgebra.mem_center.1 (z w).property).commute g).eq]
  · simp only [sl2_smul, sl2_centralTwist]

/-- Restriction along `W' → W` commutes with central twists. -/
@[simp]
theorem centralTwist_comp {W' : Type*} [Monoid W'] (f : W' →* W) :
    (ψ.centralTwist z).comp f = (ψ.comp f).centralTwist (z.comp f) := by
  ext1
  · exact MonoidHom.ext fun w ↦ by simp
  · simp only [sl2_comp, sl2_centralTwist]

/-- The central twist of the Arthur homomorphism of `φ` is the Arthur homomorphism of the central
twist of `φ`. -/
@[simp]
theorem centralTwist_ofWeil (φ : W →* WithConv (H →ₐ[k] k)) :
    (ofWeil φ).centralTwist z = ofWeil (HopfAlgebra.centralTwist z φ) :=
  ArthurHom.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

end CentralTwist

section Field

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}

/-- If the number of units of `Γ` is nonzero in `k`, then `ψ(w)` and the value of the Langlands
homomorphism at `w` have the same image under every homomorphism from `G(k)` to `Γ`, since every
homomorphism from `SL₂(k)` to `Γ` is trivial. -/
theorem map_langlandsHom_eq_map_weil_of_card_units_cast_ne_zero {Γ : Type*} [Monoid Γ]
    (hΓ : (Nat.card Γˣ : k) ≠ 0) (p : WithConv (H →ₐ[k] k) →* Γ) (ψ : ArthurHom W H)
    (χ : W →* kˣ) (w : W) : p (ψ.langlandsHom χ w) = p (ψ.weil w) := by
  have h := DFunLike.congr_fun
    ((p.comp ψ.sl2Points).eq_one_of_specialLinearGroup_of_card_units_cast_ne_zero hΓ)
    (Matrix.SpecialLinearGroup.diag2nUnit zero_ne_one (χ w))
  rw [MonoidHom.comp_apply, one_apply] at h
  rw [langlandsHom_apply, pointsHom_cocharacter, map_mul, h, mul_one]

/-- In characteristic zero, `ψ(w)` and the value of the Langlands homomorphism at `w` have the same
image under every homomorphism from `G(k)` to a finite group, since `SL₂(k)` has no nontrivial
finite quotient. For an L-group with finite Galois group `Γ` this applies to the projection to
`Γ`. -/
theorem map_langlandsHom_eq_map_weil [CharZero k] {Γ : Type*} [Monoid Γ] [Finite Γˣ]
    (p : WithConv (H →ₐ[k] k) →* Γ) (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W) :
    p (ψ.langlandsHom χ w) = p (ψ.weil w) :=
  map_langlandsHom_eq_map_weil_of_card_units_cast_ne_zero
    (Nat.cast_ne_zero.mpr Nat.card_pos.ne') p ψ χ w

/-- Characters of `G` are trivial on the image of `SL₂`. -/
@[simp]
theorem characterValue_sl2Points (ψ : ArthurHom W H) (η : GroupLike k H) (s : SL(2, k)) :
    η.characterValue k (ψ.sl2Points s) = 1 := by
  rw [sl2Points_apply, GroupLike.characterValue_mapDomain,
    SpecialLinear.groupLike_eq_one k 2 (ψ.sl2.hom.mapGroupLike η),
    GroupLike.characterValue_one]

/-- A character of `G` takes the same value at `ψ(w)` and at the value of the Langlands homomorphism
at `w`. -/
@[simp]
theorem characterValue_langlandsHom (ψ : ArthurHom W H) (η : GroupLike k H) (χ : W →* kˣ) (w : W) :
    η.characterValue k (ψ.langlandsHom χ w) = η.characterValue k (ψ.weil w) := by
  rw [langlandsHom_apply, pointsHom_cocharacter, map_mul, characterValue_sl2Points, mul_one]

/-- The value of the Langlands homomorphism at `w` is semisimple exactly when `ψ(w)` is. -/
@[simp]
theorem isSemisimplePoint_langlandsHom_iff (ψ : ArthurHom W H) (χ : W →* kˣ) (w : W) :
    HopfAlgebra.IsSemisimplePoint (ψ.langlandsHom χ w) ↔
      HopfAlgebra.IsSemisimplePoint (ψ.weil w) := by
  rw [langlandsHom_apply, HopfAlgebra.isSemisimplePoint_mul_pointsHom_iff _ _
    (ψ.commute_weil_pointsHom_cocharacter w _)]

end Field

end ArthurHom

end TauCeti.Langlands
