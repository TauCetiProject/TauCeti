/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.Resolution
public import TauCeti.CategoryTheory.Monoidal.TensorPow.RetractHull
public import TauCeti.RepresentationTheory.Rep.LeftRegularTensor
public import TauCeti.RepresentationTheory.Rep.DirectSum.Biproduct
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Projective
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
copies of `k[G]` when `A` is finite projective over `k`, and that `k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]`
(`Rep.diagonalSuccIsoLeftRegularTensor`). So the term `A ⊗ k[G^{n+1}] ≅ (A ⊗ k[G]) ⊗ k[Gⁿ]` of
degree `n` lies in every class of representations which contains `k[G]`, contains the unit and is
closed under tensor products, finite direct sums and retracts
(`Rep.prop_tensorStandardResolution_complex_X`). The smallest such class is the class
`TauCeti.tensorPowRetractHull (Rep.leftRegular k G)` of retracts of finite sums of tensor powers of
`k[G]`. So every representation of `G` on a finite projective `k`-module has a projective
resolution, possibly of infinite length, by retracts of finite sums of tensor powers of the
regular representation (`Rep.exists_projectiveResolution_tensorPowRetractHull`). For a finite
group no hypothesis on its order is needed. When the order is not invertible in `k` the resolution
does not stop in general: for a finite cyclic group whose order vanishes in `k`, every projective
resolution of the trivial representation is nonzero in every degree, because `Hⁿ(G, k) ≅ k` for
all `n` (`Rep.not_isZero_complex_X_of_natCast_card_eq_zero`).

## Main definitions

* `Rep.tensorStandardResolution`: the projective resolution `A ⊗ k[G^{•+1}]` of `A`.

## Main results

* `Rep.prop_trivial`: a finite projective `k`-module with the trivial action lies in every class
  containing the unit and closed under finite direct sums and retracts.
* `Rep.prop_leftRegular_tensor`: `k[G] ⊗ A` lies in every such class which is also monoidal and
  contains `k[G]`, if `A` is finite projective over `k`.
* `Rep.prop_diagonal`: `k[Gⁿ]` lies in every monoidal class containing `k[G]`.
* `Rep.tensorStandardResolution_π_f_zero_tmul_single`: the augmentation sends `a ⊗ r g` to `r a`.
* `Rep.prop_tensorStandardResolution_complex_X`: the terms of `Rep.tensorStandardResolution A`
  lie in such a class.
* `Rep.exists_projectiveResolution_tensorPowRetractHull`: every representation of a group on a
  finite projective module has a projective resolution by retracts of finite sums of tensor
  powers of any representation `U` which has the regular representation among these retracts.
* `Rep.not_isZero_complex_X_of_natCast_card_eq_zero`: if the order of a finite cyclic group
  vanishes in the nonzero ring `k`, every projective resolution of the trivial representation has a
  nonzero term in every degree.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter I, §5 and Chapter III, §5.
-/

public section

open CategoryTheory MonoidalCategory Limits
open scoped MonoidAlgebra

universe u

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

/-! ### Classes of representations containing the regular representation -/

section Class

variable {P : ObjectProperty (Rep k G)}

/-- A finite projective `k`-module with the trivial action of `G` lies in every class of
representations which contains the unit and is closed under finite direct sums and retracts: it is
a retract of a finite sum of copies of the unit. -/
theorem prop_trivial [P.ContainsUnit] [P.IsClosedUnderFiniteProducts] [P.IsStableUnderRetracts]
    (V : Type u) [AddCommGroup V] [Module k V] [Module.Finite k V] [Module.Projective k V] :
    P (trivial k G V) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective k V
  let r : Retract (ModuleCat.of k V) (ModuleCat.of k (Fin n → k)) :=
    ⟨ModuleCat.ofHom g, ModuleCat.ofHom f, by ext v; exact LinearMap.congr_fun hfg v⟩
  refine P.prop_of_retract (r.map (trivialFunctor k G)) (P.prop_of_iso
    ((trivialFunctor k G).mapIso (ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of k k).symm ≪≫
      (trivialFunctor k G).mapBiproduct _).symm ?_)
  exact P.prop_of_isLimit_fan (biproduct.isLimit _) fun _ ↦ P.prop_unit

/-- If `A` is finite projective over `k`, then `k[G] ⊗ A` lies in every monoidal class of
representations which contains `k[G]` and is closed under finite direct sums and retracts. -/
theorem prop_leftRegular_tensor [P.IsMonoidal] [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] (hP : P (leftRegular k G)) (A : Rep k G) [Module.Finite k A.V]
    [Module.Projective k A.V] : P (leftRegular k G ⊗ A) :=
  P.prop_of_iso (leftRegularTensorIso A).symm (P.prop_tensor hP (prop_trivial (P := P) A.V))

/-- The representation `k[Gⁿ]` lies in every monoidal class of representations which contains
`k[G]` and is closed under isomorphisms, by induction on `n` using
`k[G^{n+1}] ≅ k[G] ⊗ k[Gⁿ]` (`Rep.diagonalSuccIsoLeftRegularTensor`). -/
theorem prop_diagonal [P.IsMonoidal] [P.IsClosedUnderIsomorphisms] (hP : P (leftRegular k G))
    (n : ℕ) : P (diagonal k G n) := by
  induction n with
  | zero =>
    exact P.prop_of_iso (ofMulActionSubsingletonIsoTrivial k G (Fin 0 → G)).symm P.prop_unit
  | succ n ih =>
    exact P.prop_of_iso (diagonalSuccIsoLeftRegularTensor k G n).symm (P.prop_tensor hP ih)

end Class

/-! ### The standard resolution tensored with a representation -/

variable (A : Rep k G) [Module.Projective k A.V]

-- Exposed so that statements about elements of its terms, such as the augmentation lemma below,
-- elaborate.
/-- **The standard resolution tensored with `A`.** If the underlying module of `A` is projective
over `k`, tensoring the standard resolution `k[G^{•+1}] → k` of the trivial representation with `A`
gives a projective resolution `A ⊗ k[G^{•+1}] → A ⊗ k ≅ A`. -/
@[expose] noncomputable def tensorStandardResolution : ProjectiveResolution A :=
  let P := (tensorLeft A).mapProjectiveResolution (standardResolution k G)
  { complex := P.complex
    projective := P.projective
    π := P.π ≫ (ChainComplex.single₀ (Rep k G)).map (ρ_ A).hom }

/-- The term of degree `n` of `Rep.tensorStandardResolution A` is `A ⊗ k[G^{n+1}]`. -/
theorem tensorStandardResolution_complex_X (n : ℕ) :
    (tensorStandardResolution A).complex.X n = A ⊗ diagonal k G (n + 1) :=
  (rfl)

/-- The augmentation of `Rep.tensorStandardResolution A` sends `a ⊗ r (g)` to `r a`. -/
theorem tensorStandardResolution_π_f_zero_tmul_single (a : A) (y : Fin 1 → G) (r : k) :
    ((tensorStandardResolution A).π.f 0).hom (a ⊗ₜ MonoidAlgebra.single y r) = r • a := by
  simp only [tensorStandardResolution, HomologicalComplex.comp_f, ChainComplex.single₀_map_f_zero,
    hom_comp]
  -- The first map is `A ◁ (standardResolution k G).π.f 0`; its source is `k[Fin 1 → G]` only up to
  -- the definition of the standard complex, so `lTensor_apply` does not rewrite syntactically.
  change (ρ_ A).hom.hom (a ⊗ₜ ((standardResolution k G).π.f 0).hom (MonoidAlgebra.single y r)) =
    r • a
  rw [TauCeti.Rep.standardResolution_π_f_zero_single]
  rfl

/-- For `A` finite projective over `k`, the terms of `Rep.tensorStandardResolution A` lie in every
monoidal class of representations which contains `k[G]` and is closed under finite direct sums and
retracts: the term `A ⊗ k[G^{n+1}]` is isomorphic to `(A ⊗ k[G]) ⊗ k[Gⁿ]`. -/
theorem prop_tensorStandardResolution_complex_X [Module.Finite k A.V]
    {P : ObjectProperty (Rep k G)} [P.IsMonoidal] [P.IsClosedUnderFiniteProducts]
    [P.IsStableUnderRetracts] (hP : P (leftRegular k G)) (n : ℕ) :
    P ((tensorStandardResolution A).complex.X n) := by
  rw [tensorStandardResolution_complex_X]
  refine P.prop_of_iso (whiskerLeftIso A (diagonalSuccIsoLeftRegularTensor k G n) ≪≫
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

/-! ### Resolutions of finite cyclic groups do not stop -/

/-- **Resolutions need not stop.** Let `G` be a finite cyclic group whose order vanishes in the
nonzero ring `k`. Then every projective resolution `P` of the trivial representation `k` has a
nonzero term in every degree `n`: the cohomology `Hⁿ(G, k) ≅ k` is the cohomology in degree `n`
of the complex `Hom(P, k)`, so `Hom(Pₙ, k)` is nonzero. -/
theorem not_isZero_complex_X_of_natCast_card_eq_zero [Nontrivial k] [Finite G] [IsCyclic G]
    (hk : (Nat.card G : k) = 0) (P : ProjectiveResolution (trivial k G k)) (n : ℕ) :
    ¬ IsZero (P.complex.X n) := by
  intro h
  have hH : Module.finrank k (groupCohomology (trivial k G k) n) = 1 := by
    rw [FiniteCyclicGroup.finrank_groupCohomology_trivial_of_isTorsionBy k k
      (fun x ↦ by simp [hk]) n, Module.finrank_self]
  -- The term of degree `n` of `Hom(P, k)` is `Hom(Pₙ, k)`, which vanishes.
  have : Subsingleton ((P.complex.linearYonedaObj k (trivial k G k)).sc n).X₂ :=
    ⟨fun f g ↦ h.eq_of_src f g⟩
  have hz := ShortComplex.isZero_homology_of_isZero_X₂
    ((P.complex.linearYonedaObj k (trivial k G k)).sc n) (ModuleCat.isZero_of_subsingleton _)
  have := ModuleCat.subsingleton_of_isZero (hz.of_iso (groupCohomologyIso _ n P))
  rw [Module.finrank_zero_of_subsingleton] at hH
  exact zero_ne_one hH

end Rep
