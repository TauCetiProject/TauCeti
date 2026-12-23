/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.Resolution
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
public import TauCeti.RepresentationTheory.Rep.Ihom
public import TauCeti.RepresentationTheory.Rep.LeftRegularTensor
public import TauCeti.RepresentationTheory.Rep.DirectSum.Biproduct
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.Category.ModuleCat.Generator
import TauCeti.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic
import TauCeti.RepresentationTheory.Homological.Resolution
import TauCeti.RepresentationTheory.Rep.Trivial

/-!
# Resolutions by the regular representation

Let `G` be a group, `k` a commutative ring and `A` a representation of `G` whose underlying module
is projective over `k`. Tensoring the standard resolution `k[G^{•+1}] → k` of the trivial
representation with `A` gives a projective resolution `A ⊗ k[G^{•+1}] → A` of `A`
(`Rep.tensorStandardResolution`): tensoring with `A` is exact and preserves projectives
(`Rep.preservesFiniteLimits_tensorLeft`, `Rep.preservesProjectiveObjects_tensorLeft`).

Its terms are built from the regular representation. Untwisting `A ⊗ k[G] ≅ k[G] ⊗ A₀`, where the
subscript `0` denotes the trivial action, shows that `k[G] ⊗ A` is a retract of a finite sum of
copies of `k[G]` when `A` is finite projective over `k`. Splitting off the first coordinate gives
`k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]`, with diagonal actions (`Rep.diagonalSuccIsoTensorDiagonal`). So the
term `A ⊗ k[G^{n+1}] ≅ (A ⊗ k[G]) ⊗ k[Gⁿ]` of degree `n` lies in every class of representations
which contains `k[G]`, contains the unit and is closed under tensor products, finite direct sums
and retracts (`Rep.prop_tensorStandardResolution_complex_X`). The smallest such class is the class
`TauCeti.tensorPowRetractHull (Rep.leftRegular k G)` of retracts of finite sums of tensor powers of
`k[G]`. So every representation of `G` on a finite projective `k`-module has a projective
resolution, possibly of infinite length, by retracts of finite sums of tensor powers of the
regular representation (`Rep.exists_projectiveResolution_tensorPowRetractHull`). For a finite
group no hypothesis on its order is needed.

When the order of a finite group `G` is not a unit in `k`, the resolution does not stop in general:
every projective resolution of the trivial representation is nonzero in every degree
(`Rep.not_isZero_complex_X_of_not_isUnit_natCast_card`). Indeed some prime `p` dividing `|G|`
vanishes in a residue field `κ` of `k`, and `G` has a cyclic subgroup `C` of order `p`. Restricting
a projective resolution of `k` to `C` gives one over `C`, and it computes `Hⁿ(C, κ) ≅ κ ≠ 0`.

## Main definitions

* `Rep.tensorStandardResolution`: the projective resolution `A ⊗ k[G^{•+1}]` of `A`.

## Main results

* `Rep.prop_trivial`: a finite projective `k`-module with the trivial action lies in every class
  containing the unit and closed under finite direct sums and retracts.
* `Rep.prop_leftRegular_tensor`: `k[G] ⊗ A` lies in every class containing `k[G]` and closed under
  finite direct sums and retracts, if `A` is finite projective over `k`.
* `Rep.prop_diagonal`: `k[Gⁿ]` lies in every monoidal class containing `k[G]` and closed under
  isomorphisms.
* `Rep.tensorStandardResolution_complex`, `Rep.tensorStandardResolution_π_f_zero`: the complex of
  `Rep.tensorStandardResolution A` is the standard complex tensored with `A`, and its augmentation
  is the augmentation of the standard resolution tensored with `A`.
* `Rep.tensorStandardResolution_π_f_zero_tmul_single`: the augmentation sends `a ⊗ r g` to `r a`.
* `Rep.prop_tensorStandardResolution_complex_X`: the terms of `Rep.tensorStandardResolution A`
  lie in such a class.
* `Rep.exists_projectiveResolution_tensorPowRetractHull`: every representation of a group on a
  finite projective module has a projective resolution by retracts of finite sums of tensor
  powers of any representation `U` which has the regular representation among these retracts.
* `Rep.not_isZero_complex_X_of_not_isUnit_natCast_card`: if the order of a finite group is not a
  unit in `k`, every projective resolution of the trivial representation has a nonzero term in
  every degree.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter I, §5 and Chapter III, §5.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonoidAlgebra

universe u v

namespace Rep

/-! ### Classes of representations containing the regular representation -/

section Class

/-- A finite projective `k`-module with the trivial action of `G` lies in every class of
representations which contains the unit and is closed under finite direct sums and retracts. -/
theorem prop_trivial {k : Type u} {G : Type v} [CommRing k] [Monoid G]
    {P : ObjectProperty (Rep.{u} k G)} [P.ContainsUnit] [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V]
    [Module.Projective k V] : P (trivial k G V) := by
  -- `V` is a retract of `kⁿ`, a finite sum of copies of the unit.
  obtain ⟨n, ⟨r⟩⟩ := ModuleCat.exists_retract_pi_of_projective (ModuleCat.of k V)
  refine P.prop_of_retract (r.map (trivialFunctor k G)) (P.prop_of_iso
    ((trivialFunctor k G).mapIso (ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of k k).symm ≪≫
      (trivialFunctor k G).mapBiproduct _).symm ?_)
  exact P.prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ P.prop_unit

section Monoid

variable {k G : Type u} [CommRing k] [Monoid G] {P : ObjectProperty (Rep k G)}

/-- The representation `k[Gⁿ]` lies in every monoidal class of representations which contains
`k[G]` and is closed under isomorphisms. -/
theorem prop_diagonal [P.IsMonoidal] [P.IsClosedUnderIsomorphisms] (hP : P (leftRegular k G))
    (n : ℕ) : P (diagonal k G n) := by
  induction n with
  | zero =>
    exact P.prop_of_iso (ofMulActionSubsingletonIsoTrivial k G (Fin 0 → G)).symm P.prop_unit
  | succ n ih =>
    exact P.prop_of_iso (diagonalSuccIsoTensorDiagonal k G n).symm (P.prop_tensor hP ih)

end Monoid

variable {k G : Type u} [CommRing k] [Group G] {P : ObjectProperty (Rep k G)}

/-- If `A` is finite projective over `k`, then `k[G] ⊗ A` lies in every class of representations
which contains `k[G]` and is closed under finite direct sums and retracts. -/
theorem prop_leftRegular_tensor [P.IsClosedUnderFiniteProducts] [P.IsStableUnderRetracts]
    (hP : P (leftRegular k G)) (A : Rep k G) [Module.Finite k A.V] [Module.Projective k A.V] :
    P (leftRegular k G ⊗ A) := by
  -- `k[G] ⊗ A ≅ k[G] ⊗ A₀`, and the representations `X` with `P (k[G] ⊗ X)` contain the unit and
  -- are closed under finite direct sums and retracts.
  let Q := P.inverseImage (tensorLeft (leftRegular k G))
  have : Q.ContainsUnit := ⟨P.prop_of_iso (ρ_ _).symm hP⟩
  have : Q.IsClosedUnderFiniteProducts := ⟨fun _ _ ↦ inferInstance⟩
  exact P.prop_of_iso (leftRegularTensorIso A).symm (prop_trivial (P := Q) A.V)

end Class

/-! ### The standard resolution tensored with a representation -/

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G) [Module.Projective k A.V]

-- Exposed so that statements about its complex, its terms and its augmentation, such as the
-- lemmas below, elaborate.
/-- **The standard resolution tensored with `A`.** If the underlying module of `A` is projective
over `k`, tensoring the standard resolution `k[G^{•+1}] → k` of the trivial representation with `A`
gives a projective resolution `A ⊗ k[G^{•+1}] → A ⊗ k ≅ A`. -/
@[expose] noncomputable def tensorStandardResolution : ProjectiveResolution A :=
  let P := (tensorLeft A).mapProjectiveResolution (standardResolution k G)
  { complex := P.complex
    projective := P.projective
    π := P.π ≫ (ChainComplex.single₀ (Rep k G)).map (ρ_ A).hom }

/-- The complex of `Rep.tensorStandardResolution A` is the standard complex tensored with `A`. -/
theorem tensorStandardResolution_complex :
    (tensorStandardResolution A).complex =
      ((tensorLeft A).mapHomologicalComplex _).obj (standardComplex k G) :=
  rfl

/-- The term of degree `n` of `Rep.tensorStandardResolution A` is `A ⊗ k[G^{n+1}]`. -/
theorem tensorStandardResolution_complex_X (n : ℕ) :
    (tensorStandardResolution A).complex.X n = A ⊗ diagonal k G (n + 1) :=
  rfl

/-- The augmentation of `Rep.tensorStandardResolution A` is the augmentation of the standard
resolution tensored with `A`, followed by the right unitor `A ⊗ k ≅ A`. -/
theorem tensorStandardResolution_π_f_zero :
    (tensorStandardResolution A).π.f 0 = A ◁ (standardResolution k G).π.f 0 ≫ (ρ_ A).hom := by
  simp only [tensorStandardResolution, curriedTensor_obj_obj, Functor.mapProjectiveResolution,
    Functor.mapHomologicalComplex_obj_X, ChainComplex.single₀_obj_zero, Category.assoc,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, curriedTensor_obj_map,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, ChainComplex.single₀ObjXSelf,
    Iso.refl_hom, whiskerLeft_id, Iso.refl_inv, Category.comp_id, ChainComplex.single₀_map_f_zero,
    Category.id_comp]

/-- The augmentation of `Rep.tensorStandardResolution A` sends `a ⊗ r (g)` to `r a`. -/
theorem tensorStandardResolution_π_f_zero_tmul_single (a : A) (y : Fin 1 → G) (r : k) :
    ((tensorStandardResolution A).π.f 0).hom (a ⊗ₜ MonoidAlgebra.single y r) = r • a := by
  rw [tensorStandardResolution_π_f_zero]
  -- `Rep.hom_comp` and `Rep.hom_whiskerLeft` do not rewrite here, because the source of
  -- `(standardResolution k G).π.f 0` is `k[Fin 1 → G]` only up to unfolding the standard complex.
  -- This `change` performs exactly these two steps: it evaluates the composite and the whiskered
  -- map on `a ⊗ single y r`.
  change (ρ_ A).hom.hom (a ⊗ₜ ((standardResolution k G).π.f 0).hom (MonoidAlgebra.single y r)) =
    r • a
  rw [TauCeti.Rep.standardResolution_π_f_zero_single, hom_hom_rightUnitor,
    Representation.Equiv.coe_toIntertwiningMap, Representation.TensorProduct.rid_apply]

/-- For `A` finite projective over `k`, the terms of `Rep.tensorStandardResolution A` lie in every
monoidal class of representations which contains `k[G]` and is closed under finite direct sums and
retracts. -/
theorem prop_tensorStandardResolution_complex_X [Module.Finite k A.V]
    {P : ObjectProperty (Rep k G)} [P.IsMonoidal] [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] (hP : P (leftRegular k G)) (n : ℕ) :
    P ((tensorStandardResolution A).complex.X n) := by
  rw [tensorStandardResolution_complex_X]
  -- `A ⊗ k[G^{n+1}] ≅ (A ⊗ k[G]) ⊗ k[Gⁿ]`.
  refine P.prop_of_iso (whiskerLeftIso A (diagonalSuccIsoTensorDiagonal k G n) ≪≫
    (α_ _ _ _).symm).symm (P.prop_tensor (P.prop_of_iso (β_ _ _) (prop_leftRegular_tensor hP A))
      (prop_diagonal hP n))

/-- **Resolutions by the regular representation.** Let `G` be a group and `U` a representation such
that the regular representation `k[G]` is a retract of a finite sum of tensor powers of `U`, for
instance `U = k[G]`. Then every representation of `G` on a finite projective `k`-module has a
projective resolution whose terms are retracts of finite sums of tensor powers of `U`. -/
theorem exists_projectiveResolution_tensorPowRetractHull [Module.Finite k A.V]
    {U : Rep k G} (hU : TauCeti.tensorPowRetractHull U (leftRegular k G)) :
    ∃ R : ProjectiveResolution A, ∀ n, TauCeti.tensorPowRetractHull U (R.complex.X n) :=
  ⟨tensorStandardResolution A, prop_tensorStandardResolution_complex_X A hU⟩

/-! ### Resolutions of finite groups of non-invertible order do not stop -/

/-- **Resolutions need not stop.** Let `G` be a finite group whose order is not a unit in `k`.
Then every projective resolution `P` of the trivial representation `k` has a nonzero term in every
degree `n`. -/
theorem not_isZero_complex_X_of_not_isUnit_natCast_card [Finite G]
    (hk : ¬ IsUnit (Nat.card G : k)) (P : ProjectiveResolution (trivial k G k)) (n : ℕ) :
    ¬ IsZero (P.complex.X n) := by
  intro h
  -- A prime `p` dividing `|G|` vanishes in a residue field `κ = k ⧸ m` of `k`.
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.1 hk)
  let := Ideal.Quotient.field m
  have hG : (Nat.card G : k ⧸ m) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk m), Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.mem_span_singleton_self _)
  have hp : (ringChar (k ⧸ m)).Prime :=
    (CharP.char_is_prime_or_zero (k ⧸ m) _).resolve_right fun h0 ↦
      Nat.card_pos.ne' (Nat.eq_zero_of_zero_dvd (h0 ▸ ringChar.dvd hG))
  have := Fact.mk hp
  -- By Cauchy, `G` has a cyclic subgroup `C` of order `p`, so `Hⁿ(C, κ) ≅ κ`.
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' (G := G) _ (ringChar.dvd hG)
  have hM : Module.IsTorsionBy k (k ⧸ m) (Nat.card (Subgroup.zpowers g) : k) := fun x ↦ by
    rw [Nat.card_zpowers, hg, Algebra.smul_def, map_natCast, ringChar.Nat.cast_ringChar, zero_mul]
  obtain ⟨e⟩ := FiniteCyclicGroup.nonempty_linearEquiv_groupCohomology_trivial_of_isTorsionBy k
    (k ⧸ m) hM n
  -- The restriction `Q` of `P` to `C` computes `Hⁿ(C, κ)` as the cohomology of `Hom(Q, κ)`,
  -- whose term `Hom(Qₙ, κ)` of degree `n` vanishes with `Pₙ`.
  let Q := (resFunctor (Subgroup.zpowers g).subtype).mapProjectiveResolution P
  have hQ : IsZero (Q.complex.X n) := (resFunctor _).map_isZero h
  have : Subsingleton ((Q.complex.linearYonedaObj k (trivial k _ (k ⧸ m))).sc n).X₂ :=
    ⟨fun f g ↦ hQ.eq_of_src f g⟩
  have hz := ShortComplex.isZero_homology_of_isZero_X₂
    ((Q.complex.linearYonedaObj k (trivial k _ (k ⧸ m))).sc n) (ModuleCat.isZero_of_subsingleton _)
  have := ModuleCat.subsingleton_of_isZero (hz.of_iso (groupCohomologyIso _ n Q))
  exact not_subsingleton (k ⧸ m) e.symm.toEquiv.subsingleton

end Rep
