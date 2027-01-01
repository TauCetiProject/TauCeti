/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Commutator
public import TauCeti.RingTheory.BlochGroup.Matsumoto
public import TauCeti.RingTheory.BlochGroup.RankTwoHomology.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.RepresentationTheory.Homological.GroupHomology.Functoriality
import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.MapRange
import TauCeti.RepresentationTheory.Homological.GroupHomology.Hyperhomology.ProjectiveLine.Basic

/-!
# The homology of `GL₂` of an infinite field in degrees one and two

Let `F` be an infinite field, and write `K₂(F)` for the group of symbols `TauCeti.SymbolGroup F` of
Matsumoto's presentation. This file proves

`H₁(GL₂(F), ℤ) ≃ Fˣ` and `H₂(GL₂(F), ℤ) ≃ ⋀²Fˣ × K₂(F)`.

The first isomorphism is the determinant, and holds for `GLₙ(F)` with `n > 0` as soon as `F` has
more than two elements. The first component of the second one is the map `H₂(GL₂(F), ℤ) → H₂(Fˣ, ℤ)`
induced by the determinant, and the kernel of the second component is the image of `H₂(Fˣ, ℤ)` under
`a ↦ diag(a, 1)`. So `K₂(F)` is the quotient of `H₂(GL₂(F), ℤ)` by the image of `H₂(GL₁(F), ℤ)`. The
symbol `{a, b}` is the class of the cycle
`[diag(a, 1) | diag(1, b)] - [diag(1, b) | diag(a, 1)]`.

## The proof

The group `GL₂(F)` acts on the complex `C_*` of ordered configurations of points of the projective
line, which resolves `ℤ`. Let `T = Fˣ × Fˣ` be the diagonal torus, which fixes the point `0`.

* *The torus generates.* The homology of the coinvariants of `C_*` vanishes in degree two, and
  `H₁(GL₂(F), C_2) → H₁(GL₂(F), C_1) → H₁(GL₂(F), C_0)` is exact. So every class of
  `H₂(GL₂(F), ℤ)` comes from `H₂(GL₂(F), C_0)`, which is `H₂(T, ℤ)` as `F` is infinite.
* *The relations.* A class of `H₂(GL₂(F), C_0)` vanishes in `H₂(GL₂(F), ℤ)` if and only if a zigzag
  of chains joins a class `x` of the pre-Bloch group `P(F)`, the homology of the coinvariants in
  degree three, to it. Modulo the exchange of the factors of the torus, `H₂(T, ℤ)` is
  `⋀²Fˣ × antisymSquare ℤ Fˣ`, and the end of the zigzag of `x` is `(∂x, -∂x)` for the Bloch
  boundary `∂` (`TauCeti.preBloch.exists_mem_transgressionThree`).
* *Conclusion.* The map `(v, t) ↦ (v + t, {t})` from `⋀²Fˣ × antisymSquare ℤ Fˣ` onto
  `⋀²Fˣ × K₂(F)` has the pairs `(∂x, -∂x)` as its kernel, since
  `P(F) → antisymSquare ℤ Fˣ → K₂(F) → 0` is exact.

## Main definitions

* `TauCeti.rankTwoTorusHom`: the diagonal torus, as a homomorphism `Fˣ × Fˣ →* GL₂(F)`.
* `TauCeti.generalLinearGroupH1Equiv`: `H₁(GLₙ(F), ℤ) ≃ Fˣ`.
* `TauCeti.rankTwoH2Equiv`: `H₂(GL₂(F), ℤ) ≃ ⋀²Fˣ × K₂(F)`.

## Main results

* `TauCeti.epi_map_rankTwoTorusHom_two`: the homology of the torus maps onto `H₂(GL₂(F), k)`.
* `TauCeti.map_rankTwoTorusHom_two_eq_zero_iff`: the kernel of this map for `k = ℤ`.
* `TauCeti.addMonoidHom_ext_rankTwoH2`: the classes of pairs of diagonal matrices generate
  `H₂(GL₂(F), ℤ)`.
* `TauCeti.rankTwoH2Equiv_homologicalCommutator`: the value of the isomorphism on the class of two
  diagonal matrices, and `TauCeti.rankTwoH2Equiv_homologicalCommutator_symbol` for the symbols.
* `TauCeti.rankTwoH2Equiv_fst`: the first component is the determinant.
* `TauCeti.rankTwoH2Equiv_map_inl`: the isomorphism on the image of `H₂(GL₁(F), ℤ)`.
* `TauCeti.rankTwoH2Equiv_snd_eq_zero_iff`: the kernel of the second component.
* `TauCeti.rankTwoH2Equiv_map`: naturality in the field.

## References

* A. A. Suslin, *K₃ of a field and the Bloch group*, Proc. Steklov Inst. Math. 183 (1991),
  217–239, Section 2.
* C. A. Weibel, *The K-book: an introduction to algebraic K-theory*, Graduate Studies in
  Mathematics 145, AMS, 2013, Section VI.5, Theorem 5.7.
-/

public section

noncomputable section

open CategoryTheory MulAction TauCeti.Projectivization TauCeti.groupHomology
  TauCeti.configurationComplex
open _root_.groupHomology (map H1 H2 mkH1OfIsTrivial)
open scoped LinearAlgebra.Projectivization MatrixGroups

universe u

namespace TauCeti

/-! ### Degree one -/

section DegreeOne

variable (n F : Type) [Fintype n] [DecidableEq n] [Nonempty n] [Field F] [Nontrivial Fˣ]

/-- Over a field with more than two elements, the determinant is an abelianization of the general
linear group of positive degree. -/
private theorem isAbelianization_det_of_nontrivial :
    Group.IsAbelianization (Matrix.GeneralLinearGroup.det (n := n) (R := F)) :=
  have ⟨a, ha⟩ := exists_ne (1 : Fˣ)
  Matrix.GeneralLinearGroup.isAbelianization_det a.ne_zero (Units.val_eq_one.not.2 ha)

/-- **The first homology of the general linear group**: for a field `F` with more than two elements
and `n` nonempty, the determinant identifies `H₁(GLₙ(F), ℤ)` with `Fˣ`. -/
def generalLinearGroupH1Equiv : H1 (Rep.trivial ℤ (GL n F) ℤ) ≃+ Additive Fˣ :=
  (isAbelianization_det_of_nontrivial n F).h1AddEquiv

variable {n F}

/-- The identification `H₁(GLₙ(F), ℤ) ≃ Fˣ` sends the class of `g`, with coefficient `m`, to
`det g ^ m`. -/
@[simp]
theorem generalLinearGroupH1Equiv_mkH1OfIsTrivial (g : GL n F) (m : ℤ) :
    generalLinearGroupH1Equiv n F (mkH1OfIsTrivial (Rep.trivial ℤ (GL n F) ℤ)
      (Additive.ofMul (Group.Abelianization.of g)) m) =
        Additive.ofMul (Matrix.GeneralLinearGroup.det g ^ m) :=
  (isAbelianization_det_of_nontrivial n F).h1AddEquiv_mkH1OfIsTrivial g m

end DegreeOne

/-! ### The torus -/

section Torus

variable (F : Type u) [Field F]

/-- The diagonal torus of `GL₂(F)`, as the homomorphism `(a, b) ↦ diag(a, b)`. -/
def rankTwoTorusHom : Fˣ × Fˣ →* GL (Fin 2) F :=
  (GL2Borel F).subtype.comp GL2Borel.torusHom

variable {F} in
/-- The diagonal torus sends `(a, b)` to the diagonal matrix with entries `a`, `b`. -/
@[simp]
theorem rankTwoTorusHom_apply (t : Fˣ × Fˣ) :
    rankTwoTorusHom F t = Matrix.GeneralLinearGroup.diagonal ![t.1, t.2] :=
  GL2Borel.coe_torusHom_eq_diagonal t

/-- The torus fixes the point `0`. -/
private theorem range_rankTwoTorusHom_le :
    (rankTwoTorusHom F).range ≤ stabilizer (GL (Fin 2) F) (zeroEmbedding F) := by
  rintro _ ⟨t, rfl⟩
  rw [stabilizer_zeroEmbedding]
  exact (GL2Borel.torusHom t).property

variable (k : Type u) [CommRing k]

/-- The map of the point `0`, from the homology of the torus to that of `GL₂(F)` with coefficients
in the points of the projective line, is a section of `TauCeti.rankTwoPointsToTorus`. -/
private theorem fixedPointMap_comp_rankTwoPointsToTorus (q : ℕ) :
    fixedPointMap k (rankTwoTorusHom F) (zeroEmbedding F) (range_rankTwoTorusHom_le F) q ≫
      rankTwoPointsToTorus F k q = 𝟙 _ := by
  rw [← map_torusHom_comp_inv_comp_rankTwoPointsToTorus, ofMulActionStabilizerEquivIso_inv,
    Category.assoc, map_trivial_comp_map_assoc, fixedPointMap_def, Category.assoc]
  exact congrArg (· ≫ _) (map_trivial_congr k (MonoidHom.ext fun t ↦ Subtype.ext rfl) q)

/-- For infinite `F`, the map of the point `0` is an isomorphism. -/
private theorem isIso_fixedPointMap_rankTwoTorusHom [Infinite F] (q : ℕ) :
    IsIso (fixedPointMap k (rankTwoTorusHom F) (zeroEmbedding F)
      (range_rankTwoTorusHom_le F) q) :=
  IsIso.of_isIso_fac_right (fixedPointMap_comp_rankTwoPointsToTorus F k q)

/-- The point `0`, as an equivariant map along the inclusion of the torus. -/
private def zeroHom : PUnit.{u + 1} →ₑ[rankTwoTorusHom F] ℙ F (Fin 2 → F) where
  toFun _ := zeroEmbedding F 0
  map_smul' t _ :=
    (DFunLike.congr_fun (mem_stabilizer_iff.1 (range_rankTwoTorusHom_le F ⟨t, rfl⟩)) 0).symm

/-- **The torus generates the second homology of `GL₂`.** For an infinite field `F`, the homology
`H₂(Fˣ × Fˣ, k)` of the diagonal torus maps onto `H₂(GL₂(F), k)`. -/
instance epi_map_rankTwoTorusHom_two [Infinite F] :
    Epi (map (rankTwoTorusHom F) (Rep.isIntertwiningMap_trivial (R := k) k _).toRes 2) := by
  have hi : Function.Injective (zeroHom F) := Function.injective_of_subsingleton _
  have h₀ : Epi (map (rankTwoTorusHom F) (configurationMap k 1 (zeroHom F) hi) 2) := by
    have := isIso_fixedPointMap_rankTwoTorusHom F k 2
    refine epi_of_epi_fac (fixedPointMap_comp_map_res (rankTwoTorusHom F)
      (configurationMap k 1 (zeroHom F) hi) (MonoidHom.id _) (rankTwoTorusHom F)
      (x := ⟨fun _ ↦ PUnit.unit, Function.injective_of_subsingleton _⟩) (fun _ _ ↦ rfl)
      (range_rankTwoTorusHom_le F) 1 ?_ (by simp) 2)
    rw [configurationMap_single, one_smul]
    congr 1
    exact Function.Embedding.ext fun c ↦ congrArg (zeroEmbedding F) (Subsingleton.elim 0 c)
  refine (ModuleCat.epi_iff_surjective _).2 fun y ↦ ?_
  have hy : groupHomologyToCoinvariants k (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 2 y = 0 :=
    have := ModuleCat.subsingleton_of_isZero
      (coinvariants_projectivization_exactAt k F two_ne_zero (by decide)).isZero_homology
    Subsingleton.elim _ _
  obtain ⟨z, hz⟩ := mem_range_groupHomologyMap_of_epi_map_configurationMap_one (n := 1)
    (zeroHom F) hi (fun p q h ↦ by
      obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      exact exact_homologyDifferential_two_one_projectiveLine k F) h₀ hy
  -- both maps of coefficients are the identity of `k`
  exact ⟨z, (ConcreteCategory.congr_hom
    (_root_.groupHomology.map_congr rfl (by ext; simp; rfl) 2) z).trans hz⟩

end Torus

/-! ### The relations in degree two -/

variable {F : Type} [Field F]

section Relations

variable [Infinite F]

/-- Two classes of `H₂(GL₂(F), C_0)` differ by a class which comes from the pairs of points if and
only if they agree on the torus modulo the exchange of the two factors. -/
private theorem sub_mem_range_homologyDifferential_one_two_iff
    {θ θ' : groupHomology (Rep.ofMulAction ℤ (GL (Fin 2) F) (Fin 1 ↪ ℙ F (Fin 2 → F))) 2} :
    θ - θ' ∈ LinearMap.range (homologyDifferential ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) 1 2).hom ↔
      h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ (rankTwoPointsToTorus F ℤ 2 θ) =
        h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ (rankTwoPointsToTorus F ℤ 2 θ') := by
  rw [mem_range_homologyDifferential_one_two_projectiveLine_iff, map_sub, map_sub, sub_eq_zero]

/-- **The kernel of the map from the homology of the torus.** For an infinite field `F`, a class of
`H₂(Fˣ × Fˣ, ℤ)` vanishes in `H₂(GL₂(F), ℤ)` if and only if its image in
`⋀²Fˣ × antisymSquare ℤ Fˣ`, the homology of the torus modulo the exchange of the two factors, is
`(∂x, -∂x)` for a class `x` of the pre-Bloch group with Bloch boundary `∂x`. -/
theorem map_rankTwoTorusHom_two_eq_zero_iff {z : H2 (Rep.trivial ℤ (Fˣ × Fˣ) ℤ)} :
    map (rankTwoTorusHom F) (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2 z = 0 ↔
      ∃ x : preBloch F, h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ z =
        (antisymSquare.toExterior ℤ _ (preBloch.boundary F x), -preBloch.boundary F x) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = fixedPointMap ℤ (rankTwoTorusHom F) (zeroEmbedding F)
    (range_rankTwoTorusHom_le F) 2 z := ⟨_, rfl⟩
  have hθz : rankTwoPointsToTorus F ℤ 2 θ = z := by
    rw [hθ]
    exact ConcreteCategory.congr_hom (fixedPointMap_comp_rankTwoPointsToTorus F ℤ 2) z
  have hz := ConcreteCategory.congr_hom (fixedPointMap_comp_map_permutationAugmentation (k := ℤ)
    (rankTwoTorusHom F) (zeroEmbedding F) (range_rankTwoTorusHom_le F) 2) z
  rw [ModuleCat.comp_apply, ← hθ] at hz
  rw [← hz, ← hθz]
  have hX : 3 < ENat.card (ℙ F (Fin 2 → F)) := by
    rw [ENat.card_eq_top_of_infinite]
    exact ENat.natCast_lt_top 3
  refine (exists_mk_mem_transgressionThree_iff hX).symm.trans
    ⟨fun ⟨x, hx⟩ ↦ ⟨coinvariantsHomologyThreeEquivPreBloch F x, ?_⟩, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨θ', hθ', h⟩ := preBloch.exists_mem_transgressionThree
      (coinvariantsHomologyThreeEquivPreBloch F x)
    rw [LinearEquiv.symm_apply_apply] at hθ'
    -- the two zigzags of `x` differ by one which starts at `0`
    have hd : (0, θ - θ') ∈ transgressionThree ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)) := by
      simpa using sub_mem hx hθ'
    rw [← h]
    exact sub_mem_range_homologyDifferential_one_two_iff.1 <|
      (mem_range_groupHyperhomologyToCoinvariants_three_iff_of_mem_transgressionThree
        (exact_homologyDifferential_three_two_projectiveLine ℤ F 1) hd).1 (zero_mem _)
  · obtain ⟨θ', hθ', h⟩ := preBloch.exists_mem_transgressionThree x
    obtain ⟨η, hη⟩ := sub_mem_range_homologyDifferential_one_two_iff.2 (hx.trans h.symm)
    have hd := add_mem hθ' (HomologicalComplex.zero_mk_map_mem_groupHyperhomologyTransgressionThree
      (C := configurationComplex ℤ (GL (Fin 2) F) (ℙ F (Fin 2 → F)))
      (e := fun p ↦ eqToIso (configurationComplex_X ℤ _ _ p))
      (δ := fun p ↦ configurationDifferential ℤ _ _ (p + 1)) η)
    rw [Prod.mk_add_mk, add_zero, hη, add_sub_cancel] at hd
    exact ⟨_, hd⟩

end Relations

/-! ### Degree two -/

variable (F) in
/-- The map `(v, t) ↦ (v + t, {t})` from `⋀²Fˣ × antisymSquare ℤ Fˣ` to `⋀²Fˣ × K₂(F)`, on the
homology of the torus. -/
private def torusInvariant :
    H2 (Rep.trivial ℤ (Fˣ × Fˣ) ℤ) →+ ⋀[ℤ]^2 (Additive Fˣ) × SymbolGroup F :=
  (((AddMonoidHom.id _).coprod (antisymSquare.toExterior ℤ (Additive Fˣ)).toAddMonoidHom).prod
    ((antisymSquare.toSymbolGroup F).toAddMonoidHom.comp (AddMonoidHom.snd _ _))).comp
      (h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ)

/-- The components of `torusInvariant`. -/
private theorem torusInvariant_apply (z : H2 (Rep.trivial ℤ (Fˣ × Fˣ) ℤ)) :
    torusInvariant F z =
      ((h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ z).1 +
          antisymSquare.toExterior ℤ _ (h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ z).2,
        antisymSquare.toSymbolGroup F (h2ProdSelfToExteriorSquareProdAntisymSquare Fˣ z).2) :=
  rfl

/-- Every element of `⋀²Fˣ × K₂(F)` comes from the homology of the torus. -/
private theorem torusInvariant_surjective : Function.Surjective (torusInvariant F) := by
  rintro ⟨v, s⟩
  obtain ⟨t, rfl⟩ := antisymSquare.toSymbolGroup_surjective s
  obtain ⟨z, hz⟩ :=
    h2ProdSelfToExteriorSquareProdAntisymSquare_surjective (v - antisymSquare.toExterior ℤ _ t, t)
  exact ⟨z, by rw [torusInvariant_apply, hz, sub_add_cancel]⟩

/-- The map from the homology of the torus to `⋀²Fˣ × K₂(F)` has the same kernel as the map to
`H₂(GL₂(F), ℤ)`. -/
private theorem torusInvariant_eq_zero_iff [Infinite F] {z : H2 (Rep.trivial ℤ (Fˣ × Fˣ) ℤ)} :
    torusInvariant F z = 0 ↔
      map (rankTwoTorusHom F) (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2 z = 0 := by
  rw [map_rankTwoTorusHom_two_eq_zero_iff, torusInvariant_apply, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h₁, h₂⟩
    obtain ⟨x, hx⟩ := (preBloch.exact_boundary_toSymbolGroup _).1 h₂
    refine ⟨-x, Prod.ext ?_ ?_⟩
    · rw [map_neg, map_neg, hx]
      exact eq_neg_of_add_eq_zero_left h₁
    · rw [map_neg, neg_neg, hx]
  · rintro ⟨x, hx⟩
    rw [hx]
    exact ⟨by rw [map_neg, add_neg_cancel], by rw [map_neg, preBloch.toSymbolGroup_boundary,
      neg_zero]⟩

variable [Infinite F]

variable (F) in
/-- **The second homology of `GL₂`** of an infinite field `F`: `H₂(GL₂(F), ℤ) ≃ ⋀²Fˣ × K₂(F)`, where
`K₂(F)` is given by Matsumoto's presentation. The value on the class of two diagonal matrices is
`TauCeti.rankTwoH2Equiv_homologicalCommutator`, and these classes generate `H₂(GL₂(F), ℤ)`
(`TauCeti.addMonoidHom_ext_rankTwoH2`). -/
def rankTwoH2Equiv :
    H2 (Rep.trivial ℤ (GL (Fin 2) F) ℤ) ≃+ ⋀[ℤ]^2 (Additive Fˣ) × SymbolGroup F :=
  -- The two maps are compared over `ℕ`: over `ℤ`, the module structure of `groupHomology` as an
  -- object of `ModuleCat ℤ` is not definitionally the one of its underlying additive group.
  let g := map (rankTwoTorusHom F) (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2
  (g.hom.toAddMonoidHom.toNatLinearMap.equivOfSurjectiveOfKerEq (torusInvariant F).toNatLinearMap
    ((ModuleCat.epi_iff_surjective g).1 inferInstance) torusInvariant_surjective
    (SetLike.ext fun _ ↦ torusInvariant_eq_zero_iff.symm)).toAddEquiv

/-- The isomorphism on classes coming from the torus. -/
private theorem rankTwoH2Equiv_map_rankTwoTorusHom (z : H2 (Rep.trivial ℤ (Fˣ × Fˣ) ℤ)) :
    rankTwoH2Equiv F (map (rankTwoTorusHom F) (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes
      2 z) = torusInvariant F z := by
  rw [rankTwoH2Equiv]
  -- `toNatLinearMap` and `toAddEquiv` do not change the underlying functions
  exact LinearMap.equivOfSurjectiveOfKerEq_apply _ _ _ _ _ z

/-- **The values of the isomorphism.** The class of the cycle `[x | y] - [y | x]` of two diagonal
matrices `x = diag(a, b)` and `y = diag(c, d)` goes to `det x ∧ det y` in `⋀²Fˣ` and to
`{a, d} + {b, c}` in `K₂(F)`. -/
@[simp]
theorem rankTwoH2Equiv_homologicalCommutator {a b c d : Fˣ}
    (h : Commute (Matrix.GeneralLinearGroup.diagonal ![a, b] : GL (Fin 2) F)
      (Matrix.GeneralLinearGroup.diagonal ![c, d])) :
    rankTwoH2Equiv F (homologicalCommutator ℤ h) =
      (exteriorPower.ιMulti ℤ 2 ![Additive.ofMul (a * b), Additive.ofMul (c * d)],
        SymbolGroup.symbol a d + SymbolGroup.symbol b c) := by
  rw [homologicalCommutator_congr h ((Commute.all (a, b) (c, d)).map (rankTwoTorusHom F))
      (rankTwoTorusHom_apply (a, b)).symm (rankTwoTorusHom_apply (c, d)).symm,
    ← map_trivial_homologicalCommutator _ (Commute.all (a, b) (c, d)),
    rankTwoH2Equiv_map_rankTwoTorusHom, torusInvariant_apply,
    h2ProdSelfToExteriorSquareProdAntisymSquare_homologicalCommutator]
  simp only [map_add, antisymSquare.toExterior_mk, antisymSquare.toSymbolGroup_mk, ofMul_mul,
    exteriorPower.ιMulti_two_add_left, exteriorPower.ιMulti_two_add_right]
  congr 1
  abel

/-- **The symbols in the homology of `GL₂`.** The class of the cycle
`[diag(a, 1) | diag(1, b)] - [diag(1, b) | diag(a, 1)]` goes to the symbol `{a, b}` in `K₂(F)`, and
to `a ∧ b` in `⋀²Fˣ`. -/
theorem rankTwoH2Equiv_homologicalCommutator_symbol {a b : Fˣ}
    (h : Commute (Matrix.GeneralLinearGroup.diagonal ![a, 1] : GL (Fin 2) F)
      (Matrix.GeneralLinearGroup.diagonal ![1, b])) :
    rankTwoH2Equiv F (homologicalCommutator ℤ h) =
      (exteriorPower.ιMulti ℤ 2 ![Additive.ofMul a, Additive.ofMul b],
        SymbolGroup.symbol a b) := by
  simp

/-- **Generators of the second homology of `GL₂`.** Two homomorphisms out of `H₂(GL₂(F), ℤ)` agree
if they agree on the classes of pairs of diagonal matrices. -/
theorem addMonoidHom_ext_rankTwoH2 {M : Type*} [AddMonoid M]
    {f g : H2 (Rep.trivial ℤ (GL (Fin 2) F) ℤ) →+ M}
    (hfg : ∀ (a b c d : Fˣ) (h : Commute (Matrix.GeneralLinearGroup.diagonal ![a, b] : GL (Fin 2) F)
      (Matrix.GeneralLinearGroup.diagonal ![c, d])),
        f (homologicalCommutator ℤ h) = g (homologicalCommutator ℤ h)) : f = g := by
  let i := (map (rankTwoTorusHom F)
    (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2).hom.toAddMonoidHom
  have h : f.comp i = g.comp i := addMonoidHom_ext_homologicalCommutator fun x y ↦ by
    have hi : i (homologicalCommutator ℤ (Commute.all x y)) = homologicalCommutator ℤ
        (by simpa only [rankTwoTorusHom_apply] using (Commute.all x y).map (rankTwoTorusHom F)) :=
      (map_trivial_homologicalCommutator _ _).trans
        (homologicalCommutator_congr _ _ (rankTwoTorusHom_apply x) (rankTwoTorusHom_apply y))
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hi]
    exact hfg _ _ _ _ _
  exact (AddMonoidHom.cancel_right ((ModuleCat.epi_iff_surjective (map (rankTwoTorusHom F)
    (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2)).1 inferInstance)).1 h

/-- **The first component is the determinant**: it is the map `H₂(GL₂(F), ℤ) → H₂(Fˣ, ℤ)` induced by
the determinant, read in `⋀²Fˣ`. -/
theorem rankTwoH2Equiv_fst (y : H2 (Rep.trivial ℤ (GL (Fin 2) F) ℤ)) :
    (rankTwoH2Equiv F y).1 = (exteriorSquareEquivH2 Fˣ).symm
      (map Matrix.GeneralLinearGroup.det
        (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2 y) := by
  refine DFunLike.congr_fun (f := (AddMonoidHom.fst _ _).comp (rankTwoH2Equiv F).toAddMonoidHom)
    (g := (exteriorSquareEquivH2 Fˣ).symm.toAddMonoidHom.comp (map Matrix.GeneralLinearGroup.det
      (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2).hom.toAddMonoidHom)
    (addMonoidHom_ext_rankTwoH2 fun a b c d h ↦ ?_) y
  refine (congrArg Prod.fst (rankTwoH2Equiv_homologicalCommutator h)).trans
    (Eq.trans ?_ (congrArg (exteriorSquareEquivH2 Fˣ).symm
      (map_trivial_homologicalCommutator Matrix.GeneralLinearGroup.det h)).symm)
  rw [homologicalCommutator_congr _ (Commute.all (a * b) (c * d)) (by ext; simp) (by ext; simp),
    exteriorSquareEquivH2_symm_homologicalCommutator]

/-- **Stabilization from `GL₁`**: on the classes coming from `H₂(Fˣ, ℤ) ≃ ⋀²Fˣ` along
`a ↦ diag(a, 1)`, the isomorphism is the inclusion of the first component. -/
theorem rankTwoH2Equiv_map_inl (z : H2 (Rep.trivial ℤ Fˣ ℤ)) :
    rankTwoH2Equiv F (map ((rankTwoTorusHom F).comp (MonoidHom.inl Fˣ Fˣ))
      (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2 z) =
        ((exteriorSquareEquivH2 Fˣ).symm z, 0) := by
  refine DFunLike.congr_fun (f := (rankTwoH2Equiv F).toAddMonoidHom.comp
      (map ((rankTwoTorusHom F).comp (MonoidHom.inl Fˣ Fˣ))
        (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2).hom.toAddMonoidHom)
    (g := (AddMonoidHom.inl _ _).comp (exteriorSquareEquivH2 Fˣ).symm.toAddMonoidHom)
    (addMonoidHom_ext_homologicalCommutator fun a b ↦ ?_) z
  have h := (Commute.all (a, (1 : Fˣ)) (b, 1)).map (rankTwoTorusHom F)
  rw [rankTwoTorusHom_apply, rankTwoTorusHom_apply] at h
  refine (congrArg (rankTwoH2Equiv F) ((map_trivial_homologicalCommutator
    ((rankTwoTorusHom F).comp (MonoidHom.inl Fˣ Fˣ)) (Commute.all a b)).trans
    (homologicalCommutator_congr _ h (rankTwoTorusHom_apply (a, 1))
      (rankTwoTorusHom_apply (b, 1))))).trans ((rankTwoH2Equiv_homologicalCommutator h).trans ?_)
  simp

/-- **`K₂(F)` is the cokernel of stabilization from `GL₁` to `GL₂`.** The kernel of the second
component `H₂(GL₂(F), ℤ) → K₂(F)`, which is onto, is the image of `H₂(Fˣ, ℤ)` along
`a ↦ diag(a, 1)`. -/
theorem rankTwoH2Equiv_snd_eq_zero_iff {y : H2 (Rep.trivial ℤ (GL (Fin 2) F) ℤ)} :
    (rankTwoH2Equiv F y).2 = 0 ↔
      y ∈ LinearMap.range (map ((rankTwoTorusHom F).comp (MonoidHom.inl Fˣ Fˣ))
        (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2).hom := by
  constructor
  · intro h
    refine ⟨exteriorSquareEquivH2 Fˣ (rankTwoH2Equiv F y).1, (rankTwoH2Equiv F).injective ?_⟩
    exact (rankTwoH2Equiv_map_inl _).trans
      (Prod.ext (LinearEquiv.symm_apply_apply _ _) h.symm)
  · rintro ⟨z, rfl⟩
    exact congrArg Prod.snd (rankTwoH2Equiv_map_inl z)

/-- **Naturality in the field.** For a homomorphism `f : F →+* K` of infinite fields, the
isomorphisms carry the map `H₂(GL₂(F), ℤ) → H₂(GL₂(K), ℤ)` to the product of the maps
`⋀²Fˣ → ⋀²Kˣ` and `K₂(F) → K₂(K)` induced by `f`. -/
theorem rankTwoH2Equiv_map {K : Type} [Field K] [Infinite K] (f : F →+* K)
    (y : H2 (Rep.trivial ℤ (GL (Fin 2) F) ℤ)) :
    rankTwoH2Equiv K (map (Matrix.GeneralLinearGroup.map f)
      (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2 y) =
        (exteriorPower.map 2 (Units.map (f : F →* K)).toAdditive.toIntLinearMap
            (rankTwoH2Equiv F y).1,
          SymbolGroup.map f (rankTwoH2Equiv F y).2) := by
  let φ := (exteriorPower.map 2
    (Units.map (f : F →* K)).toAdditive.toIntLinearMap).toAddMonoidHom.prodMap
      (SymbolGroup.map f).toAddMonoidHom
  refine DFunLike.congr_fun (f := (rankTwoH2Equiv K).toAddMonoidHom.comp
      (map (Matrix.GeneralLinearGroup.map f)
        (Rep.isIntertwiningMap_trivial (R := ℤ) ℤ _).toRes 2).hom.toAddMonoidHom)
    (g := φ.comp (rankTwoH2Equiv F).toAddMonoidHom)
    (addMonoidHom_ext_rankTwoH2 fun a b c d h ↦ ?_) y
  have hd (a b : Fˣ) : Matrix.GeneralLinearGroup.map f
      (Matrix.GeneralLinearGroup.diagonal ![a, b] : GL (Fin 2) F) =
        Matrix.GeneralLinearGroup.diagonal
          ![Units.map (f : F →* K) a, Units.map (f : F →* K) b] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h' := h.map (Matrix.GeneralLinearGroup.map f)
  rw [hd, hd] at h'
  refine (congrArg (rankTwoH2Equiv K) ((map_trivial_homologicalCommutator _ h).trans
    (homologicalCommutator_congr _ h' (hd a b) (hd c d)))).trans
      ((rankTwoH2Equiv_homologicalCommutator h').trans
        (Eq.trans ?_ (congrArg φ (rankTwoH2Equiv_homologicalCommutator h)).symm))
  simp [φ, exteriorPower.map_apply_ιMulti_two, -exteriorPower.map_apply_ιMulti]

end TauCeti
