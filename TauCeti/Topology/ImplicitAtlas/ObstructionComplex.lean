/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.DualLine
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.InvariantChains
public import TauCeti.SetTheory.Cardinal.Finite
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic

/-!
# The obstruction complex of an implicit atlas

Let `Γ_α` be finite groups acting on finite-dimensional real vector spaces `E_α`, the isotropy
groups and obstruction spaces of an implicit atlas, and let `B` be a finite set of indices, with
`Γ_B = ∏_(α ∈ B) Γ_α` acting on `E_B = ⊕_(α ∈ B) E_α` (`Representation.externalPi`) of dimension
`m_B`. Pardon's **obstruction complex** is the complex of invariant relative chains

`B_B^q = C_(m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)`

with coefficients in the dual `o_(E_B)^∨` of the orientation line of `E_B`
(`TauCeti.ImplicitAtlas.obstructionComplex`). The global obstruction trace of the virtual cochain
complex of an atlas of virtual dimension `d` lands in the same invariant chains in the cochain
degrees `d + m_B - •`, and the virtual fundamental class is read off from it through `H^0(B_B)`.
The invariant chains in the cochain degrees `n - •`, for any integer `n`, are the value of
`TauCeti.ImplicitAtlas.invariantChainsFunctor ρ k B n` on the obstruction pair
`TauCeti.ImplicitAtlas.obstructionPair ρ B`, and the results below are stated for every `n`.

When the orders of the `Γ_α` are units of the coefficient ring `k`, the invariant chains of
`(E_B, E_B ∖ 0)` have homology only in the degree `m_B`, where it is the top local homology
`H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)`: `Γ_B` acts trivially on it, because an element reversing the
orientation of `E_B` acts by `-1` on both the pair and the dual coefficients
(`TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.InvariantChains`). Placed in
cochain degrees, this says:

* `B_B` has cohomology only in degree `0`
  (`TauCeti.ImplicitAtlas.isZero_homology_obstructionComplex`),
* where it is `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)`
  (`TauCeti.ImplicitAtlas.obstructionComplexHomologyZeroIso`), a copy of the dual orientation
  line `o_(E_B)^∨` (`TauCeti.ImplicitAtlas.obstructionComplexHomologyZeroIsoCoefficients`), so
  an invertible `k`-module (`TauCeti.ImplicitAtlas.invertible_homology_zero_obstructionComplex`).

The invariant chains in the cochain degrees `n + d - •` are the native shift by `-d` of those in
the degrees `n - •`, naturally in the pair, through the sign `(-1)^(d (q - d))` in degree `q`
(`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`). For `n = m_B` this compares the target
`T_B^q = C_(d + m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)` of the global obstruction trace with the
shift `B_B[-d]`. The sign is `+1` in degree `q = d`, and there the comparison is the identity of the
top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)` through the identifications of `H^d(T_B)` and
`H^0(B_B)` with it
(`homologyMap_invariantChainsFunctorReindexIso_hom_app_obstructionPair_comp_shiftIso_hom_app`).

**The generator `[E_B]`.** The top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)` has the
canonical class `z ⊗ z^∨` of a local orientation `z` of `E_B` paired with its dual
(`TauCeti.dualOrientationClass`), which does not depend on `z`: reversing `z` reverses both
factors. Its preimage is the generator `[E_B]` of `H^0(B_B)`
(`TauCeti.ImplicitAtlas.obstructionComplexGenerator`), and `H^0(B_B)` is canonically a copy of
`k`, by the identification sending `[E_B]` to `1`
(`TauCeti.ImplicitAtlas.obstructionComplexHomologyZeroEquiv`,
`TauCeti.ImplicitAtlas.obstructionComplexHomologyZeroEquiv_obstructionComplexGenerator`). This
is the evaluation `ε_B : H^0(B_B) ≅ k`, `[E_B] ↦ 1`, through which the virtual class of an atlas
is read off its global obstruction trace. Every class is `ε_B(x) • [E_B]`
(`TauCeti.ImplicitAtlas.eq_smul_obstructionComplexGenerator`), and `[E_B]` is a basis of
`H^0(B_B)` (`TauCeti.ImplicitAtlas.obstructionComplexHomologyZeroBasis`). In terms of an
orientation `ω` of `E_B`, the class `[E_B]` is the preimage, under the local homology isomorphism
selected by `ω`, of the trivialization `Orientation.baseChangeOrientationModuleEquiv k ω` of
`k ⊗ o_(E_B)`, for every `ω`
(`TauCeti.ImplicitAtlas.obstructionComplexHomologyZeroIso_hom_obstructionComplexGenerator`).
When `m_B > 0` this trivialization is the dual of the local orientation selected by `ω`
(`Orientation.localHomologyIso_inv_one`). It is not an average: `Γ_B` acts trivially on
`H^0(B_B)` because an element reversing the orientation of `E_B` acts by `-1` on the pair and on
the dual coefficients.

All of this holds for the empty set `B = ∅` too, where `E_B = 0`. Then `B_B^0 = C_0(0, ∅)` is
`k`, and `[E_B]` is the class of the point with coefficient the dual of the point class of `o_0`.
For vector spaces, the cross product of the canonical classes, with coefficients carried by the
identification of dual orientation lines induced by the cross product itself
(`TauCeti.dualOrientationModuleCross`), is the canonical class of the product, and the
identifications with `k` multiply
(`TauCeti.singularHomologyCoefficientMap_singularHomologyComplZeroPairCross_dualOrientationClass`,
`dualOrientationEquivSelf_singularHomologyCoefficientMap_singularHomologyComplZeroPairCross`). The
comparison of that identification with the product of orientations
(`TauCeti.LocalOrientation.tensorIso`) is not treated, nor is the compatibility of `[E_B]` with the
product by `[E_(B' ∖ B)]` for `B ⊆ B'`, through the identification `E_B × E_(B' ∖ B) ≃ E_(B')`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.4 (the obstruction
  complex), equation (4.2.12) (the reindexing of the trace target `T_B` with the shifted obstruction
  complex `B_B[-d]`) and Section 4.1 (orientation lines).
-/

public section

noncomputable section

open CategoryTheory Limits Module
open scoped TensorProduct

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} {Γ : A → Type u} [∀ α, Group (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α))

/-- **The obstruction pair** `(E_B, E_B ∖ 0)` of a finite set `B` of indices, with the action of
`Γ_B = ∏_(α ∈ B) Γ_α` through the external direct sum `E_B = ⊕_(α ∈ B) E_α` of the obstruction
representations. -/
abbrev obstructionPair (B : Finset A) : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u} :=
  (Representation.externalPi fun α : B ↦ ρ α).complZeroPairAction

variable (k : Type u) [CommRing k]

/-- **The obstruction complex** `B_B` of a finite set `B` of indices (Pardon, Definition 4.2.4):
the complex of invariant relative chains
`B_B^q = C_(m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)`, `m_B = dim E_B`, with coefficients in the
dual orientation line of `E_B`, as a cochain complex with the singular boundary as differential.
-/
def obstructionComplex (B : Finset A) : CochainComplex (ModuleCat.{u} k) ℤ :=
  (invariantChainsFunctor ρ k B (finrank ℝ ((α : B) → E α))).obj (obstructionPair ρ B)

/-- The obstruction complex is the complex of invariant chains of the obstruction pair in the
cochain degrees `m_B - •`. -/
theorem obstructionComplex_def (B : Finset A) :
    obstructionComplex ρ k B =
      (invariantChainsFunctor ρ k B (finrank ℝ ((α : B) → E α))).obj (obstructionPair ρ B) :=
  (rfl)

variable {k} [∀ α, Finite (Γ α)] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

include hΓ in
/-- **The invariant chains of the obstruction pair in the cochain degrees `n - •` have
cohomology only in degree `n - m_B`.** -/
theorem isZero_homology_invariantChainsFunctor_obj_obstructionPair (B : Finset A) (n : ℤ) {q : ℤ}
    (hq : q ≠ n - finrank ℝ ((α : B) → E α)) :
    IsZero (((invariantChainsFunctor ρ k B n).obj (obstructionPair ρ B)).homology q) := by
  rw [invariantChainsFunctor_obj]
  by_cases h : ∃ i : ℕ, (ComplexShape.embeddingUpIntLE n).f i = q
  · obtain ⟨i, hi⟩ := h
    refine IsZero.of_iso (Representation.isZero_homology_limit_complZeroPairChains
      (Representation.externalPi fun α : B ↦ ρ α) (isUnit_natCard_pi_iff.2 fun α ↦ hΓ α) ?_)
      (HomologicalComplex.extendHomologyIso _ _ hi)
    rintro rfl
    exact hq hi.symm
  · exact (HomologicalComplex.extend_exactAt _ _ q fun i hi ↦ h ⟨i, hi⟩).isZero_homology

include hΓ in
/-- **The cohomology of the invariant chains of the obstruction pair in degree `n - m_B`** is the
top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)` of `E_B` at the origin, through the
inclusion of the invariant chains. -/
def invariantChainsFunctorObstructionPairHomologyIso (B : Finset A) (n : ℤ) {q : ℤ}
    (hq : n - finrank ℝ ((α : B) → E α) = q) :
    ((invariantChainsFunctor ρ k B n).obj (obstructionPair ρ B)).homology q ≅
      (TopPair.ofSubset (X := TopCat.of ((α : B) → E α))
        ({0}ᶜ : Set ((α : B) → E α))).singularHomology
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) (finrank ℝ ((α : B) → E α)) :=
  HomologicalComplex.extendHomologyIso (limit (TopPair.diagonalChainAction
      (partialVirtualCoefficients ρ k B) (obstructionPair ρ B))) (ComplexShape.embeddingUpIntLE n)
        hq ≪≫ Representation.limitComplZeroPairChainsHomologyIso
          (Representation.externalPi fun α : B ↦ ρ α) (isUnit_natCard_pi_iff.2 fun α ↦ hΓ α)

/-- The identification of the cohomology of the invariant chains of the obstruction pair in degree
`n - m_B` with the top local homology is the identification of the homology of an extended complex
followed by the inclusion of the invariant chains. -/
@[reassoc]
theorem invariantChainsFunctorObstructionPairHomologyIso_hom (B : Finset A) (n : ℤ) {q : ℤ}
    (hq : n - finrank ℝ ((α : B) → E α) = q) :
    (invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B n hq).hom =
      (HomologicalComplex.extendHomologyIso (limit (TopPair.diagonalChainAction
        (partialVirtualCoefficients ρ k B) (obstructionPair ρ B)))
          (ComplexShape.embeddingUpIntLE n) hq).hom ≫
        (Representation.limitComplZeroPairChainsHomologyIso (Representation.externalPi
          fun α : B ↦ ρ α) (isUnit_natCard_pi_iff.2 fun α ↦ hΓ α)).hom :=
  (rfl)

/-- The inverse identification of the top local homology with the cohomology of the invariant
chains of the obstruction pair in degree `n - m_B` is the inverse of the inclusion of the invariant
chains followed by the identification of the homology of an extended complex. -/
@[reassoc]
theorem invariantChainsFunctorObstructionPairHomologyIso_inv (B : Finset A) (n : ℤ) {q : ℤ}
    (hq : n - finrank ℝ ((α : B) → E α) = q) :
    (invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B n hq).inv =
      (Representation.limitComplZeroPairChainsHomologyIso (Representation.externalPi
          fun α : B ↦ ρ α) (isUnit_natCard_pi_iff.2 fun α ↦ hΓ α)).inv ≫
        (HomologicalComplex.extendHomologyIso (limit (TopPair.diagonalChainAction
          (partialVirtualCoefficients ρ k B) (obstructionPair ρ B)))
            (ComplexShape.embeddingUpIntLE n) hq).inv :=
  (rfl)

include hΓ in
/-- **The obstruction complex has cohomology only in degree `0`** (Pardon, Section 4.2): for
`q ≠ 0`, `H^q(B_B) = 0`. -/
theorem isZero_homology_obstructionComplex (B : Finset A) {q : ℤ} (hq : q ≠ 0) :
    IsZero ((obstructionComplex ρ k B).homology q) :=
  isZero_homology_invariantChainsFunctor_obj_obstructionPair ρ hΓ B _ (by rwa [sub_self])

include hΓ in
/-- **The cohomology of the obstruction complex in degree `0`** is the top local homology
`H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)` of `E_B` at the origin, with coefficients in the dual
orientation line, through the inclusion of the invariant chains. -/
def obstructionComplexHomologyZeroIso (B : Finset A) :
    (obstructionComplex ρ k B).homology 0 ≅
      (TopPair.ofSubset (X := TopCat.of ((α : B) → E α))
        ({0}ᶜ : Set ((α : B) → E α))).singularHomology
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) (finrank ℝ ((α : B) → E α)) :=
  invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B _ (sub_self _)

/-- The identification of the degree `0` cohomology of the obstruction complex with the top local
homology is the case `n = m_B` of `invariantChainsFunctorObstructionPairHomologyIso`, after
unfolding the obstruction complex (`obstructionComplex_def`). -/
theorem obstructionComplexHomologyZeroIso_hom (B : Finset A) :
    (obstructionComplexHomologyZeroIso ρ hΓ B).hom =
      eqToHom (by rw [obstructionComplex_def]) ≫
        (invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B _ (sub_self _)).hom :=
  (Category.id_comp _).symm

include hΓ in
/-- **The cohomology of the obstruction complex in degree `0` is a copy of the dual orientation
line** `o_(E_B)^∨`: the top local homology of `E_B` at the origin with coefficients in `o_(E_B)^∨`
is one copy of the coefficients (`TauCeti.singularHomologyComplSingletonFinrankIso`). -/
def obstructionComplexHomologyZeroIsoCoefficients (B : Finset A) :
    (obstructionComplex ρ k B).homology 0 ≅
      (partialVirtualCoefficients ρ k B).obj (SingleObj.star _) :=
  obstructionComplexHomologyZeroIso ρ hΓ B ≪≫
    singularHomologyComplSingletonFinrankIso _ (OpenPartialHomeomorph.refl _)
      (Set.mem_univ (0 : (α : B) → E α))

/-- The identification of the degree `0` cohomology of the obstruction complex with the dual
orientation line goes through the top local homology of `E_B` at the origin. -/
@[reassoc]
theorem obstructionComplexHomologyZeroIsoCoefficients_hom (B : Finset A) :
    (obstructionComplexHomologyZeroIsoCoefficients ρ hΓ B).hom =
      (obstructionComplexHomologyZeroIso ρ hΓ B).hom ≫
        (singularHomologyComplSingletonFinrankIso _ (OpenPartialHomeomorph.refl _)
          (Set.mem_univ (0 : (α : B) → E α))).hom :=
  (rfl)

include hΓ in
/-- **The cohomology of the obstruction complex in degree `0` is an invertible module**, a line
over `k`, as the dual orientation line `o_(E_B)^∨` is. -/
theorem invertible_homology_zero_obstructionComplex (B : Finset A) :
    Module.Invertible k ((obstructionComplex ρ k B).homology 0) :=
  -- The coefficients are the dual of the scalar extension of the integral orientation line.
  have : Module.Invertible k ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) :=
    inferInstanceAs (Module.Invertible k (Dual k (k ⊗[ℤ] orientationModule ((α : B) → E α))))
  .congr (obstructionComplexHomologyZeroIsoCoefficients ρ hΓ B).toLinearEquiv.symm

include hΓ in
/-- **The cohomology of the obstruction complex in degree `0` is canonically `k`** (Pardon,
Section 4.2): the evaluation `ε_B : H^0(B_B) ≅ k`, the identification of `H^0(B_B)` with the top
local homology of `E_B` followed by the identification of the latter with `k` that sends the
canonical class `z ⊗ z^∨` to `1` (`TauCeti.dualOrientationEquivSelf`). It sends the generator
`[E_B]` to `1`
(`TauCeti.ImplicitAtlas.obstructionComplexHomologyZeroEquiv_obstructionComplexGenerator`). -/
def obstructionComplexHomologyZeroEquiv (B : Finset A) :
    (obstructionComplex ρ k B).homology 0 ≃ₗ[k] k :=
  -- The coefficients of the top local homology are by definition `dualOrientationModule k E_B`
  -- (`Representation.dualOrientationLine_obj`, proved by `rfl`), so the two equivalences compose.
  (obstructionComplexHomologyZeroIso ρ hΓ B).toLinearEquiv ≪≫ₗ
    dualOrientationEquivSelf k ((α : B) → E α)

/-- The identification `H^0(B_B) ≅ k` through any orientation `ω` of `E_B`: it evaluates the
image of a class under the local homology isomorphism selected by `ω` at the preimage of `1` under
the trivialization of `k ⊗ o_(E_B)` selected by `ω`. -/
theorem obstructionComplexHomologyZeroEquiv_apply (B : Finset A)
    (ω : Orientation ℝ ((α : B) → E α) (Fin (finrank ℝ ((α : B) → E α))))
    (x : (obstructionComplex ρ k B).homology 0) :
    obstructionComplexHomologyZeroEquiv ρ hΓ B x =
      (Orientation.localHomologyIso (dualOrientationModule k ((α : B) → E α)) ω rfl).hom
        ((obstructionComplexHomologyZeroIso ρ hΓ B).hom x)
          ((Orientation.baseChangeOrientationModuleEquiv k ω).symm 1) :=
  -- The coefficients of the top local homology are by definition `dualOrientationModule k E_B`,
  -- so the composite applies definitionally.
  dualOrientationEquivSelf_apply k _ ω _

include hΓ in
/-- **The generator `[E_B]` of the cohomology of the obstruction complex** (Pardon, Section 4.2):
the class in `H^0(B_B)` of the canonical class `z ⊗ z^∨` of a local orientation `z` of `E_B` paired
with its dual (`TauCeti.dualOrientationClass`), through the identification of `H^0(B_B)` with the
top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)`. It does not depend on `z`, and it is a class
of invariant chains, so it is invariant under `Γ_B` also when elements of `Γ_B` reverse the
orientation of `E_B`: the dual coefficients `o_(E_B)^∨` compensate the sign. -/
def obstructionComplexGenerator (B : Finset A) : (obstructionComplex ρ k B).homology 0 :=
  -- The coefficients `(partialVirtualCoefficients ρ k B).obj (SingleObj.star _)` of the top local
  -- homology are by definition the dual orientation line `dualOrientationModule k E_B`
  -- (`Representation.dualOrientationLine_obj`, proved by `rfl`), so the class typechecks there.
  (obstructionComplexHomologyZeroIso ρ hΓ B).inv (dualOrientationClass k ((α : B) → E α))

/-- **`ε_B [E_B] = 1`.** -/
@[simp]
theorem obstructionComplexHomologyZeroEquiv_obstructionComplexGenerator (B : Finset A) :
    obstructionComplexHomologyZeroEquiv ρ hΓ B (obstructionComplexGenerator ρ hΓ B) = 1 :=
  -- The coefficients of the obstruction complex are by definition the dual orientation line of
  -- `E_B` (`Representation.dualOrientationLine_obj`, proved by `rfl`), so the two identifications
  -- compose.
  (congrArg (dualOrientationEquivSelf k _)
    (Iso.inv_hom_id_apply (obstructionComplexHomologyZeroIso ρ hΓ B) _)).trans
      (dualOrientationEquivSelf_dualOrientationClass k _)

/-- The generator `[E_B]` is the preimage of `1` under `ε_B`. -/
theorem obstructionComplexHomologyZeroEquiv_symm_one (B : Finset A) :
    (obstructionComplexHomologyZeroEquiv ρ hΓ B).symm 1 =
      obstructionComplexGenerator ρ hΓ B := by
  rw [LinearEquiv.symm_apply_eq,
    obstructionComplexHomologyZeroEquiv_obstructionComplexGenerator]

/-- A class of `H^0(B_B)` corresponding to `c : k` is `c • [E_B]`. -/
@[simp]
theorem obstructionComplexHomologyZeroEquiv_symm_apply (B : Finset A) (c : k) :
    (obstructionComplexHomologyZeroEquiv ρ hΓ B).symm c =
      c • obstructionComplexGenerator ρ hΓ B := by
  rw [← obstructionComplexHomologyZeroEquiv_symm_one, ← map_smul, smul_eq_mul, mul_one]

/-- **Every class of `H^0(B_B)` is a multiple of `[E_B]`**: `x = ε_B(x) • [E_B]`, for the
identification `ε_B : H^0(B_B) ≅ k`. -/
theorem eq_smul_obstructionComplexGenerator (B : Finset A)
    (x : (obstructionComplex ρ k B).homology 0) :
    x = obstructionComplexHomologyZeroEquiv ρ hΓ B x • obstructionComplexGenerator ρ hΓ B := by
  rw [← obstructionComplexHomologyZeroEquiv_symm_apply, LinearEquiv.symm_apply_apply]

/-- **`[E_B]` is a basis of `H^0(B_B)`**, the image of the basis `1` of `k` under the inverse of
`H^0(B_B) ≅ k`. -/
def obstructionComplexHomologyZeroBasis (B : Finset A) :
    Basis Unit k ((obstructionComplex ρ k B).homology 0) :=
  (Basis.singleton Unit k).map (obstructionComplexHomologyZeroEquiv ρ hΓ B).symm

/-- The vector of the basis of `H^0(B_B)` is the generator `[E_B]`. -/
@[simp]
theorem obstructionComplexHomologyZeroBasis_apply (B : Finset A) (i : Unit) :
    obstructionComplexHomologyZeroBasis ρ hΓ B i = obstructionComplexGenerator ρ hΓ B := by
  rw [obstructionComplexHomologyZeroBasis, Basis.map_apply, Basis.singleton_apply,
    obstructionComplexHomologyZeroEquiv_symm_one]

/-- **The generator `[E_B]` through any orientation of `E_B`.** For every orientation `ω` of
`E_B`, the image of `[E_B]` in the top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)` is the
preimage, under the local homology isomorphism selected by `ω`, of the trivialization of
`k ⊗ o_(E_B)` selected by `ω`. -/
theorem obstructionComplexHomologyZeroIso_hom_obstructionComplexGenerator (B : Finset A)
    (ω : Orientation ℝ ((α : B) → E α) (Fin (finrank ℝ ((α : B) → E α)))) :
    (obstructionComplexHomologyZeroIso ρ hΓ B).hom (obstructionComplexGenerator ρ hΓ B) =
      (Orientation.localHomologyIso (dualOrientationModule k ((α : B) → E α)) ω rfl).inv
        (Orientation.baseChangeOrientationModuleEquiv k ω).toLinearMap :=
  -- The coefficients of the top local homology are by definition `dualOrientationModule k E_B`
  -- (`Representation.dualOrientationLine_obj`, proved by `rfl`), so the local homology
  -- isomorphism with these coefficients applies.
  (Iso.inv_hom_id_apply (obstructionComplexHomologyZeroIso ρ hΓ B) _).trans
    (dualOrientationClass_eq k _ ω)

/-- **The reindexing of the invariant chains of the obstruction pair in cohomology.** In the degree
`q = n' - m_B`, where the invariant chains of the obstruction pair in the cochain degrees `n' - •`
have their only cohomology, the reindexing followed by the identification of the cohomology of the
shift (`(homologyFunctor _ (up ℤ) 0).shiftIso`) is `(-1)^(d q')`, `q' = n - m_B`, times the
identity of the top local homology `H_(m_B)(E_B, E_B ∖ 0; o_(E_B)^∨)`, through the identifications
of both cohomologies with it. For `n = m_B`, the obstruction complex `B_B`
(`obstructionComplex_def`), the sign is `+1`: the comparison `T_B ≅ B_B[-d]` induces the identity
of the top local homology from `H^d(T_B)` to `H^0(B_B)`. -/
theorem homologyMap_invariantChainsFunctorReindexIso_hom_app_obstructionPair_comp_shiftIso_hom_app
    (B : Finset A) {n n' : ℤ} (d : ℤ) (h : n + d = n') {q q' : ℤ}
    (hq : n' - finrank ℝ ((α : B) → E α) = q)
    (hq' : n - finrank ℝ ((α : B) → E α) = q') (hqq' : -d + q = q') :
    HomologicalComplex.homologyMap
        ((invariantChainsFunctorReindexIso ρ k B d h).hom.app (obstructionPair ρ B)) q ≫
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-d) q q' hqq').hom.app
        _ =
      (d * q').negOnePow • ((invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B n' hq).hom ≫
        (invariantChainsFunctorObstructionPairHomologyIso ρ hΓ B n hq').inv) := by
  rw [homologyMap_invariantChainsFunctorReindexIso_hom_app_comp_shiftIso_hom_app ρ k B d h _
    (i := finrank ℝ ((α : B) → E α)) hq hq' hqq']
  congr 1
  -- Both identifications with the top local homology pass through the same identification of
  -- the homology of the invariant chains in degree `m_B`, which cancels. The composite of the
  -- identifications is typed on the extended complexes, which are by definition the values of
  -- `invariantChainsFunctor` (`invariantChainsFunctor_obj`), so the cancellation is closed by
  -- `exact` rather than by a rewrite.
  rw [invariantChainsFunctorObstructionPairHomologyIso_hom_assoc,
    invariantChainsFunctorObstructionPairHomologyIso_inv]
  exact congrArg _ (Iso.hom_inv_id_assoc _ _).symm

end TauCeti.ImplicitAtlas
