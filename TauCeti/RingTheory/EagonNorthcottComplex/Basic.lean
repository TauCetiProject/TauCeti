/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import TauCeti.RingTheory.EagonNorthcottComplex.Differential
import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Invertible

/-!
# The Eagon–Northcott complex of a linear map

Let `φ : F → G` be a linear map of modules over a commutative ring `A`, and let `n` be a natural
number with `⋀ⁿ⁺¹G = 0`, for example the rank of `G` if `G` is finite projective. The
**Eagon–Northcott complex** of `φ` is the chain complex
`⋯ → ⋀ⁿ⁺¹F ⊗ (Sym¹G)^∨ ⊗ (⋀ⁿG)^∨ → ⋀ⁿF ⊗ (Sym⁰G)^∨ ⊗ (⋀ⁿG)^∨ → A`
whose last differential is given by `⋀ⁿφ`. The other differentials split one vector off a wedge and
apply `φ` to it. The zeroth homology is the quotient of `A` by the image of the last differential.
If `G` is projective, this image is the ideal of `n × n` minors of `φ`. The complex is the
candidate for a resolution of the quotient by the ideal of maximal minors. For `n = 1` and `G = A`
its terms are isomorphic to those of the Koszul complex of `φ`.

No condition of projectivity or rank is needed for the construction, only `⋀ⁿ⁺¹G = 0`.

## Main definitions

* `LinearMap.eagonNorthcottComplex φ n`: the Eagon–Northcott complex, with terms
  `LinearMap.eagonNorthcottX` and differentials `LinearMap.eagonNorthcottD`.
* `LinearMap.eagonNorthcottComplex.map`: the chain map given by `f : F → F'` and `g : G' → G` with
  `g ∘ φ' ∘ f = φ`. It is functorial. For `g = id` it is naturality in `F`.
* `LinearMap.eagonNorthcottComplex.mapIso`: the isomorphism given by linear equivalences of the
  sources and of the targets.
* `LinearMap.eagonNorthcottComplex.homologyZeroEquiv`: the zeroth homology is the quotient of `A`
  by the image of the last differential.
* `LinearMap.eagonNorthcottComplex.homologyZeroEquivMinorsIdeal`: for projective `G`, the zeroth
  homology is the quotient of `A` by the ideal of `n × n` minors of `φ`.

## Main results

* `LinearMap.eagonNorthcottComplex.isZero_X_succ_of_rankAtStalk_lt`: if `F` is finite projective
  of rank at most `m`, the terms of index larger than `m - n + 1` vanish.
* `LinearMap.eagonNorthcottComplex.homologyZeroEquiv_homologyMap_map`: a chain map given by a pair
  `(f, g)` induces the quotient map on zeroth homology.

## Implementation notes

The ring and the modules lie in one universe, since the term of index `0` is `A` and the others are
built from `F` and `G`. The differentials themselves are constructed without this restriction in
`TauCeti.RingTheory.EagonNorthcottComplex.Differential`.

## References

* J. A. Eagon, D. G. Northcott, *Ideals defined by matrices and a certain complex associated with
  them*, Proc. Roy. Soc. London Ser. A **269** (1962), 188–204.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge Tracts in Mathematics 149,
  Cambridge University Press, 2003, (6.1.6) and (6.1.7).
-/

public section

noncomputable section

universe u

open CategoryTheory Module TauCeti
open scoped TensorProduct

namespace LinearMap

variable {A : Type u} [CommRing A] {F G F' G' F'' G'' : Type u} [AddCommGroup F] [Module A F]
  [AddCommGroup G] [Module A G] [AddCommGroup F'] [Module A F'] [AddCommGroup G'] [Module A G']
  [AddCommGroup F''] [Module A F''] [AddCommGroup G''] [Module A G'']

variable (A F G) in
/-- The terms of the Eagon–Northcott complex: the ring `A` in index `0`, and
`⋀ⁿ⁺ⁱF ⊗ (SymⁱG)^∨ ⊗ (⋀ⁿG)^∨` in index `i + 1`. -/
@[expose] def eagonNorthcottX (n : ℕ) : ℕ → ModuleCat.{u} A
  | 0 => .of A A
  | i + 1 => .of A (EagonNorthcottTerm A F G n i)

/-- The differentials of the Eagon–Northcott complex, as morphisms of modules. -/
def eagonNorthcottD (φ : F →ₗ[A] G) (n : ℕ) :
    ∀ i, eagonNorthcottX A F G n (i + 1) ⟶ eagonNorthcottX A F G n i
  | 0 => ModuleCat.ofHom (φ.eagonNorthcottFirstDifferential n)
  | i + 1 => ModuleCat.ofHom (φ.eagonNorthcottTermDifferential n i)

@[simp]
theorem eagonNorthcottD_zero (φ : F →ₗ[A] G) (n : ℕ) :
    φ.eagonNorthcottD n 0 = ModuleCat.ofHom (φ.eagonNorthcottFirstDifferential n) :=
  (rfl)

@[simp]
theorem eagonNorthcottD_succ (φ : F →ₗ[A] G) (n i : ℕ) :
    φ.eagonNorthcottD n (i + 1) = ModuleCat.ofHom (φ.eagonNorthcottTermDifferential n i) :=
  (rfl)

/-- Consecutive Eagon–Northcott differentials compose to zero if `⋀ⁿ⁺¹G = 0`. -/
@[reassoc]
theorem eagonNorthcottD_comp_eagonNorthcottD (φ : F →ₗ[A] G) (n : ℕ)
    [Subsingleton (⋀[A]^(n + 1) G)] :
    ∀ i, φ.eagonNorthcottD n (i + 1) ≫ φ.eagonNorthcottD n i = 0
  | 0 => ModuleCat.hom_ext (φ.eagonNorthcottFirstDifferential_comp_eagonNorthcottTermDifferential n)
  | i + 1 => ModuleCat.hom_ext (φ.eagonNorthcottTermDifferential_comp_self n i)

/-- The **Eagon–Northcott complex** of a linear map `φ : F → G` with `⋀ⁿ⁺¹G = 0`. The term of index
`0` is `A`, the term of index `i + 1` is `⋀ⁿ⁺ⁱF ⊗ (SymⁱG)^∨ ⊗ (⋀ⁿG)^∨`, and the last differential is
given by `⋀ⁿφ`.

The body is exposed so that the terms are definitionally the modules above. -/
@[expose] def eagonNorthcottComplex (φ : F →ₗ[A] G) (n : ℕ) [Subsingleton (⋀[A]^(n + 1) G)] :
    ChainComplex (ModuleCat.{u} A) ℕ :=
  ChainComplex.of (eagonNorthcottX A F G n) (φ.eagonNorthcottD n)
    (φ.eagonNorthcottD_comp_eagonNorthcottD n)

namespace eagonNorthcottComplex

section Basic

variable (φ : F →ₗ[A] G) (n : ℕ) [Subsingleton (⋀[A]^(n + 1) G)]

/-- The term of index `0` of the Eagon–Northcott complex is the ring. -/
@[simp]
theorem X_zero : (φ.eagonNorthcottComplex n).X 0 = ModuleCat.of A A :=
  (rfl)

/-- The term of index `i + 1` of the Eagon–Northcott complex is
`⋀ⁿ⁺ⁱF ⊗ (SymⁱG)^∨ ⊗ (⋀ⁿG)^∨`. -/
@[simp]
theorem X_succ (i : ℕ) :
    (φ.eagonNorthcottComplex n).X (i + 1) = ModuleCat.of A (EagonNorthcottTerm A F G n i) :=
  (rfl)

/-- The differentials of the Eagon–Northcott complex are the maps `LinearMap.eagonNorthcottD`. -/
@[simp]
theorem d_succ (i : ℕ) : (φ.eagonNorthcottComplex n).d (i + 1) i = φ.eagonNorthcottD n i :=
  ChainComplex.of_d _ _ _

/-- If `F` is finite projective of rank less than `n + i`, the term of index `i + 1` of the
Eagon–Northcott complex is zero. So for `F` of rank `m ≥ n` the complex ends at index
`m - n + 1`. -/
theorem isZero_X_succ_of_rankAtStalk_lt [Module.Finite A F] [Projective A F] {i : ℕ}
    (h : ∀ p, rankAtStalk (R := A) F p < n + i) :
    Limits.IsZero ((φ.eagonNorthcottComplex n).X (i + 1)) := by
  have := exteriorPower.subsingleton_of_rankAtStalk_lt h
  rw [X_succ]
  exact ModuleCat.isZero_of_subsingleton _

end Basic

section Map

variable {φ : F →ₗ[A] G} {φ' : F' →ₗ[A] G'} {φ'' : F'' →ₗ[A] G''} {n : ℕ}

/-- The components of the chain map given by `f : F → F'` and `g : G' → G`. -/
private def mapX (f : F →ₗ[A] F') (g : G' →ₗ[A] G) :
    ∀ i, eagonNorthcottX A F G n i ⟶ eagonNorthcottX A F' G' n i
  | 0 => 𝟙 (ModuleCat.of A A)
  | i + 1 => ModuleCat.ofHom (EagonNorthcottTerm.map f g n i)

private theorem mapX_comp_eagonNorthcottD (f : F →ₗ[A] F') (g : G' →ₗ[A] G)
    (h : g ∘ₗ φ' ∘ₗ f = φ) :
    ∀ i, mapX f g (i + 1) ≫ φ'.eagonNorthcottD n i = φ.eagonNorthcottD n i ≫ mapX f g i
  | 0 => ModuleCat.hom_ext (eagonNorthcottFirstDifferential_comp_eagonNorthcottTerm_map n h)
  | i + 1 => ModuleCat.hom_ext (eagonNorthcottTermDifferential_comp_eagonNorthcottTerm_map n h i)

variable [Subsingleton (⋀[A]^(n + 1) G)] [Subsingleton (⋀[A]^(n + 1) G')]
  [Subsingleton (⋀[A]^(n + 1) G'')]

/-- The chain map of Eagon–Northcott complexes given by linear maps `f : F → F'` and `g : G' → G`
with `g ∘ φ' ∘ f = φ`. It is the identity in index `0` and
`⋀ⁿ⁺ⁱf ⊗ (Symⁱg)^∨ ⊗ (⋀ⁿg)^∨` in index `i + 1`. For `g = id` this is naturality in `F`. -/
def map (f : F →ₗ[A] F') (g : G' →ₗ[A] G) (h : g ∘ₗ φ' ∘ₗ f = φ) :
    φ.eagonNorthcottComplex n ⟶ φ'.eagonNorthcottComplex n :=
  ChainComplex.ofHom (mapX f g) fun i ↦ by
    rw [d_succ, d_succ]
    exact mapX_comp_eagonNorthcottD f g h i

/-- The chain map given by a pair `(f, g)` is the identity in index `0`. -/
@[simp]
theorem map_f_zero (f : F →ₗ[A] F') (g : G' →ₗ[A] G) (h : g ∘ₗ φ' ∘ₗ f = φ) :
    (map (n := n) f g h).f 0 = 𝟙 (ModuleCat.of A A) := by
  rfl

/-- In index `i + 1`, the chain map given by a pair `(f, g)` is
`⋀ⁿ⁺ⁱf ⊗ (Symⁱg)^∨ ⊗ (⋀ⁿg)^∨`. -/
@[simp]
theorem map_f_succ (f : F →ₗ[A] F') (g : G' →ₗ[A] G) (h : g ∘ₗ φ' ∘ₗ f = φ) (i : ℕ) :
    (map (n := n) f g h).f (i + 1) = ModuleCat.ofHom (EagonNorthcottTerm.map f g n i) := by
  rfl

/-- The pair of identities gives the identity of the Eagon–Northcott complex. -/
@[simp]
theorem map_id : map (φ := φ) (n := n) LinearMap.id LinearMap.id rfl = 𝟙 _ := by
  ext i : 1
  cases i with
  | zero => rfl
  | succ i =>
    rw [map_f_succ, EagonNorthcottTerm.map_id, HomologicalComplex.id_f]
    exact ModuleCat.ofHom_id

/-- The chain map given by composites is the composite of the chain maps. -/
@[reassoc]
theorem map_comp (f : F →ₗ[A] F') (g : G' →ₗ[A] G) (h : g ∘ₗ φ' ∘ₗ f = φ)
    (f' : F' →ₗ[A] F'') (g' : G'' →ₗ[A] G') (h' : g' ∘ₗ φ'' ∘ₗ f' = φ') :
    map (n := n) (φ' := φ'') (f' ∘ₗ f) (g ∘ₗ g') (by rw [← h, ← h']; rfl) =
      map f g h ≫ map f' g' h' := by
  ext i : 1
  cases i with
  | zero => exact (Category.comp_id _).symm
  | succ i =>
    rw [HomologicalComplex.comp_f, map_f_succ, map_f_succ, map_f_succ, EagonNorthcottTerm.map_comp]
    exact ModuleCat.ofHom_comp _ _

/-- The isomorphism of Eagon–Northcott complexes given by linear equivalences `e : F ≃ F'` and
`e' : G ≃ G'` with `φ' ∘ e = e' ∘ φ`. -/
def mapIso (e : F ≃ₗ[A] F') (e' : G ≃ₗ[A] G')
    (h : φ' ∘ₗ e.toLinearMap = e'.toLinearMap ∘ₗ φ) :
    φ.eagonNorthcottComplex n ≅ φ'.eagonNorthcottComplex n where
  hom := map e.toLinearMap e'.symm.toLinearMap (by
    rw [h, ← LinearMap.comp_assoc, e'.symm_comp, LinearMap.id_comp])
  inv := map e.symm.toLinearMap e'.toLinearMap (by
    rw [← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id])
  hom_inv_id := by
    rw [← map_comp, ← map_id]
    congr 1
    exacts [e.symm_comp, e'.symm_comp]
  inv_hom_id := by
    rw [← map_comp, ← map_id]
    congr 1
    exacts [e.comp_symm, e'.comp_symm]

/-- The isomorphism given by `e` and `e'` is the chain map given by `e` and `e'.symm`. -/
@[simp]
theorem mapIso_hom (e : F ≃ₗ[A] F') (e' : G ≃ₗ[A] G')
    (h : φ' ∘ₗ e.toLinearMap = e'.toLinearMap ∘ₗ φ) :
    (mapIso (n := n) e e' h).hom = map e.toLinearMap e'.symm.toLinearMap (by
      rw [h, ← LinearMap.comp_assoc, e'.symm_comp, LinearMap.id_comp]) :=
  (rfl)

/-- The inverse of the isomorphism given by `e` and `e'` is the chain map given by `e.symm` and
`e'`. -/
@[simp]
theorem mapIso_inv (e : F ≃ₗ[A] F') (e' : G ≃ₗ[A] G')
    (h : φ' ∘ₗ e.toLinearMap = e'.toLinearMap ∘ₗ φ) :
    (mapIso (n := n) e e' h).inv = map e.symm.toLinearMap e'.toLinearMap (by
      rw [← LinearMap.comp_assoc, ← h, LinearMap.comp_assoc, e.comp_symm, LinearMap.comp_id]) :=
  (rfl)

end Map

section HomologyZero

variable (φ : F →ₗ[A] G) (n : ℕ) [Subsingleton (⋀[A]^(n + 1) G)]

private theorem range_d_one_zero :
    LinearMap.range ((φ.eagonNorthcottComplex n).d 1 0).hom =
      LinearMap.range (φ.eagonNorthcottFirstDifferential n) :=
  congr(LinearMap.range ($(d_succ φ n 0)).hom)

/-- The zeroth homology of the Eagon–Northcott complex is the quotient of `A` by the image of the
last differential; see `homologyZeroEquiv_homologyπ`. -/
def homologyZeroEquiv :
    (φ.eagonNorthcottComplex n).homology 0 ≃ₗ[A]
      A ⧸ LinearMap.range (φ.eagonNorthcottFirstDifferential n) :=
  ((φ.eagonNorthcottComplex n).homologyZeroIsoCokernel ≪≫
    ModuleCat.cokernelIsoRangeQuotient _).toLinearEquiv ≪≫ₗ
      Submodule.quotEquivOfEq _ _ (range_d_one_zero φ n)

/-- For any chain complex of modules, the isomorphism of the zeroth homology with the quotient by
the image of the first differential sends the class of a cycle to its class. -/
private theorem cokernelIsoRangeQuotient_homologyπ (K : ChainComplex (ModuleCat.{u} A) ℕ)
    (z : K.cycles 0) :
    (K.homologyZeroIsoCokernel ≪≫ ModuleCat.cokernelIsoRangeQuotient (K.d 1 0)).toLinearEquiv
        (K.homologyπ 0 z) =
      Submodule.Quotient.mk (p := LinearMap.range (K.d 1 0).hom) (K.iCycles 0 z) := by
  rw [Iso.toLinearEquiv_apply, ← ModuleCat.comp_apply, Iso.trans_hom,
    ChainComplex.homologyπ_comp_homologyZeroIsoCokernel_hom_assoc,
    ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom, ModuleCat.comp_apply, ModuleCat.ofHom_apply,
    Submodule.mkQ_apply]

/-- `homologyZeroEquiv` sends the class of a cycle to the class of the corresponding scalar. -/
@[simp]
theorem homologyZeroEquiv_homologyπ (z : (φ.eagonNorthcottComplex n).cycles 0) :
    homologyZeroEquiv φ n ((φ.eagonNorthcottComplex n).homologyπ 0 z) =
      Ideal.Quotient.mk (LinearMap.range (φ.eagonNorthcottFirstDifferential n))
        ((φ.eagonNorthcottComplex n).iCycles 0 z) := by
  -- The term of index `0` is `A` by definition, so both quotients are quotients of `A`, and
  -- `Submodule.quotEquivOfEq` is the identity on representatives.
  rw [homologyZeroEquiv]
  exact (LinearEquiv.trans_apply _).trans <|
    (congrArg _ (cokernelIsoRangeQuotient_homologyπ (φ.eagonNorthcottComplex n) z)).trans <|
      Submodule.quotEquivOfEq_mk _ _ (range_d_one_zero φ n) _

/-- The chain map given by a pair `(f, g)` induces the quotient map on zeroth homology. -/
@[simp]
theorem homologyZeroEquiv_homologyMap_map {φ : F →ₗ[A] G} {φ' : F' →ₗ[A] G'} {n : ℕ}
    [Subsingleton (⋀[A]^(n + 1) G)] [Subsingleton (⋀[A]^(n + 1) G')] (f : F →ₗ[A] F')
    (g : G' →ₗ[A] G) (h : g ∘ₗ φ' ∘ₗ f = φ) (z : (φ.eagonNorthcottComplex n).homology 0) :
    homologyZeroEquiv φ' n (HomologicalComplex.homologyMap (map f g h) 0 z) =
      Ideal.Quotient.factor (range_eagonNorthcottFirstDifferential_le n h)
        (homologyZeroEquiv φ n z) := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((φ.eagonNorthcottComplex n).homologyπ 0)).mp inferInstance z
  -- The chain map is the identity in index `0`, so it does not change the scalar of a cycle.
  have hy : (φ'.eagonNorthcottComplex n).iCycles 0
      (HomologicalComplex.cyclesMap (map f g h) 0 y) = (φ.eagonNorthcottComplex n).iCycles 0 y := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, map_f_zero]
    exact ConcreteCategory.congr_hom (Category.comp_id _) y
  rw [homologyZeroEquiv_homologyπ, ← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality,
    ModuleCat.comp_apply, homologyZeroEquiv_homologyπ, hy]
  exact (Ideal.Quotient.factor_mk _ _).symm

/-- For projective `G`, the zeroth homology of the Eagon–Northcott complex is the quotient of `A`
by the ideal of `n × n` minors of `φ`. -/
def homologyZeroEquivMinorsIdeal [Projective A G] :
    (φ.eagonNorthcottComplex n).homology 0 ≃ₗ[A] A ⧸ (LinearMap.range φ).minorsIdeal n :=
  homologyZeroEquiv φ n ≪≫ₗ
    Submodule.quotEquivOfEq _ _ (φ.range_eagonNorthcottFirstDifferential n)

/-- `homologyZeroEquivMinorsIdeal` sends the class of a cycle to the class of the corresponding
scalar. -/
@[simp]
theorem homologyZeroEquivMinorsIdeal_homologyπ [Projective A G]
    (z : (φ.eagonNorthcottComplex n).cycles 0) :
    homologyZeroEquivMinorsIdeal φ n ((φ.eagonNorthcottComplex n).homologyπ 0 z) =
      Ideal.Quotient.mk ((LinearMap.range φ).minorsIdeal n)
        ((φ.eagonNorthcottComplex n).iCycles 0 z) := by
  rw [homologyZeroEquivMinorsIdeal, LinearEquiv.trans_apply, homologyZeroEquiv_homologyπ]
  exact Submodule.quotEquivOfEq_mk _ _ _ _

end HomologyZero

end eagonNorthcottComplex

end LinearMap
