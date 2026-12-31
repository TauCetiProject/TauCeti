/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.Convolution.Idempotented
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Module
public import TauCeti.RingTheory.Idempotented.Corner
public import TauCeti.RingTheory.Idempotents.Corner.TensorProduct
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Isotypic
import TauCeti.RingTheory.Idempotented.TensorProduct

/-!
# Finite-type corners of the archimedean Hecke algebra

Let `K` be a compact subgroup of a real Lie group `G`, and let `S` be a finite set of pairwise
inequivalent irreducible types of `K`. The idempotent `e_S` of the Hecke algebra `H(𝔤, K)` cuts out
the corner `e_S H(𝔤, K) e_S`, an algebra with unit `e_S`. It acts on the part `e_S M` of any module
`M` over `H(𝔤, K)`.

The corners exhaust `H(𝔤, K)`, and the parts `e_S M` exhaust a nondegenerate module `M`. For
`S ⊆ T` there are inclusions of corners and of parts, and these are compatible with the actions.

Let `V` be the `(𝔤, K)`-module of a nondegenerate module. Then `e_S V` is the sum of the isotypic
components of `V` of the types in `S`. If `V` is irreducible, then `e_S V` is zero or a simple
module over the corner.

At the finite places the same role is played by the normalized indicators `e_U` of compact open
subgroups. The elements `e_S ⊗ e_U` are idempotent local units of the tensor product of the two
algebras, and the corner at `e_S ⊗ e_U` is the tensor product of the corners at `e_S` and `e_U`.

## Main definitions

* `TauCeti.archimedeanHeckeAlgebra.finiteTypeCorner`: the unital algebra `e_S H(𝔤, K) e_S`.
* `TauCeti.archimedeanHeckeAlgebra.finiteTypePart`: the subspace `e_S M` of a module `M`.
* `TauCeti.archimedeanHeckeAlgebra.cornerAction`: the action of `e_S H(𝔤, K) e_S` on `e_S M`.
* `TauCeti.archimedeanHeckeAlgebra.finiteTypeCornerInclusion`: the inclusion of corners for `S ⊆ T`.
* `TauCeti.archimedeanHeckeAlgebra.finiteTypeCornerTensorEquiv`: the corner at `e_S ⊗ e_U` as a
  tensor product of corners.

## Main results

* `TauCeti.archimedeanHeckeAlgebra.exists_forall_mem_corner_finiteTypeIdempotent`: finitely many
  elements of `H(𝔤, K)` lie in a common corner.
* `TauCeti.archimedeanHeckeAlgebra.exists_forall_mem_finiteTypePart`: finitely many vectors of a
  nondegenerate module lie in a common part.
* `TauCeti.archimedeanHeckeAlgebra.cornerAction_finiteTypeCornerInclusion`: compatibility with
  enlarging `S`.
* `TauCeti.archimedeanHeckeAlgebra.finiteTypePart_gkCarrier`: `e_S V` is the sum of the isotypic
  components of the types in `S`.
* `TauCeti.archimedeanHeckeAlgebra.isSimpleModule_finiteTypePart`: `e_S V` is zero or
  simple for irreducible `V`.
* `TauCeti.archimedeanHeckeAlgebra.exists_tmul_normalizedIndicator_forall_mul_eq_self`: the
  elements `e_S ⊗ e_U` are local units of the tensor product with a Hecke algebra of a totally
  disconnected group.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.archimedeanHeckeAlgebra

open CompactHeckeAlgebra

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] {K : Subgroup G} [IsTopologicalGroup G] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {ι : Type*} {models : ι → IrrepModel ℂ K}

/-! ### The corners -/

/-- The element `e_S` of `H(𝔤, K)` is idempotent, for pairwise inequivalent models. -/
theorem isIdempotentElem_ofCompact_finiteTypeIdempotent
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (S : Finset ι) : IsIdempotentElem (ofCompact I K (finiteTypeIdempotent models S)) :=
  (isIdempotentElem_finiteTypeIdempotent h S).map _

/-- `e_S * e_T = e_S` in `H(𝔤, K)` for `S ⊆ T`, for pairwise inequivalent models. -/
theorem ofCompact_finiteTypeIdempotent_mul_of_subset
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) :
    ofCompact I K (finiteTypeIdempotent models S) * ofCompact I K (finiteTypeIdempotent models T) =
      ofCompact I K (finiteTypeIdempotent models S) := by
  rw [← map_mul, finiteTypeIdempotent_mul_finiteTypeIdempotent_of_subset h hST]

/-- `e_T * e_S = e_S` in `H(𝔤, K)` for `S ⊆ T`, for pairwise inequivalent models. -/
theorem ofCompact_finiteTypeIdempotent_mul_of_superset
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) :
    ofCompact I K (finiteTypeIdempotent models T) * ofCompact I K (finiteTypeIdempotent models S) =
      ofCompact I K (finiteTypeIdempotent models S) := by
  rw [← map_mul, (commute_finiteTypeIdempotent models T _).eq,
    finiteTypeIdempotent_mul_finiteTypeIdempotent_of_subset h hST]

variable (I) in
/-- **The finite-type corner** `e_S H(𝔤, K) e_S` of the archimedean Hecke algebra, for a finite set
`S` of pairwise inequivalent irreducible types of `K`. It is an algebra over `ℂ` with unit `e_S`. -/
abbrev finiteTypeCorner
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (S : Finset ι) : Type _ :=
  (isIdempotentElem_ofCompact_finiteTypeIdempotent (I := I) h S).Corner

/-- **The finite-type corners exhaust `H(𝔤, K)`**: for a skeleton of the unitary dual of `K`,
finitely many elements lie in a common corner `e_S H(𝔤, K) e_S`. -/
theorem exists_forall_mem_corner_finiteTypeIdempotent (h : IsIrrepSkeleton models)
    (s : Finset (archimedeanHeckeAlgebra I K)) :
    ∃ S, ∀ T ∈ s, T ∈ Subsemigroup.corner (ofCompact I K (finiteTypeIdempotent models S)) := by
  obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_forall_mul_eq_self h s
  exact ⟨S, fun T hT ↦ (Subsemigroup.mem_corner_iff
    (isIdempotentElem_ofCompact_finiteTypeIdempotent h.pairwise_isEmpty_equiv S)).2 (hS T hT)⟩

variable (I) in
/-- The inclusion of `e_S H(𝔤, K) e_S` in `e_T H(𝔤, K) e_T` for `S ⊆ T`. It is multiplicative, but
sends the unit `e_S` to `e_S`, which need not be the unit `e_T`. -/
def finiteTypeCornerInclusion
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) : finiteTypeCorner I h S →ₙₐ[ℂ] finiteTypeCorner I h T :=
  IsIdempotentElem.cornerInclusion ℂ _ _ (ofCompact_finiteTypeIdempotent_mul_of_subset h hST)
    (ofCompact_finiteTypeIdempotent_mul_of_superset h hST)

@[simp]
theorem val_finiteTypeCornerInclusion_apply
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) (x : finiteTypeCorner I h S) :
    (finiteTypeCornerInclusion I h hST x).val = x.val :=
  IsIdempotentElem.val_cornerInclusion_apply ..

theorem finiteTypeCornerInclusion_injective
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) : Function.Injective (finiteTypeCornerInclusion I h hST) :=
  IsIdempotentElem.cornerInclusion_injective ..

@[simp]
theorem finiteTypeCornerInclusion_self
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (S : Finset ι) : finiteTypeCornerInclusion I h (Finset.Subset.refl S) = .id ℂ _ :=
  IsIdempotentElem.cornerInclusion_self ..

/-- The inclusions of the corners for `S ⊆ T ⊆ U` compose. -/
@[simp]
theorem finiteTypeCornerInclusion_finiteTypeCornerInclusion
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T U : Finset ι} (hST : S ⊆ T) (hTU : T ⊆ U) (x : finiteTypeCorner I h S) :
    finiteTypeCornerInclusion I h hTU (finiteTypeCornerInclusion I h hST x) =
      finiteTypeCornerInclusion I h (hST.trans hTU) x :=
  IsIdempotentElem.cornerInclusion_cornerInclusion ..

/-! ### The action on the finite-type part of a module -/

section Module

variable {M : Type*} [AddCommGroup M] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]
  [Module ℂ M] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]

variable (I models M) in
/-- The part `e_S M` of a module `M` over `H(𝔤, K)`. -/
abbrev finiteTypePart (S : Finset ι) : Submodule ℂ M :=
  ((ofCompact I K (finiteTypeIdempotent models S) : archimedeanHeckeAlgebra I K) :
    Unitization ℂ (archimedeanHeckeAlgebra I K)) • ⊤

/-- The part `e_S M` consists of the vectors fixed by `e_S`, for pairwise inequivalent models. -/
theorem mem_finiteTypePart_iff
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S : Finset ι} {m : M} :
    m ∈ finiteTypePart I models M S ↔
      ((ofCompact I K (finiteTypeIdempotent models S) : archimedeanHeckeAlgebra I K) :
        Unitization ℂ (archimedeanHeckeAlgebra I K)) • m = m :=
  (Unitization.IsIdempotentElem.inr ℂ
    (isIdempotentElem_ofCompact_finiteTypeIdempotent (I := I) h S)).mem_smul_top_iff_smul_eq_self

/-- The part `e_S M` grows with `S`. -/
theorem finiteTypePart_mono : Monotone (finiteTypePart I models M) := fun _ _ hST ↦
  have ⟨_, ha⟩ := exists_finiteTypeIdempotent_mul_eq_of_subset models hST
  inr_smul_top_le_inr_smul_top (by rw [← map_mul, ha])

/-- **The parts `e_S M` exhaust a nondegenerate module**: for a skeleton of the unitary dual of `K`,
finitely many vectors lie in a common part. -/
theorem exists_forall_mem_finiteTypePart (h : IsIrrepSkeleton models)
    (hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M) (s : Finset M) :
    ∃ S, ∀ m ∈ s, m ∈ finiteTypePart I models M S := by
  obtain ⟨e, -, he⟩ := hM.exists_isIdempotentElem_forall_smul_eq s
  obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_forall_mul_eq_self h {e}
  exact ⟨S, fun m hm ↦ (mem_finiteTypePart_iff h.pairwise_isEmpty_equiv).2 <|
    inr_smul_eq_of_mul_eq (he m hm) (hS e (Finset.mem_singleton_self e)).1⟩

variable (M) in
/-- **The corner action**: the algebra `e_S H(𝔤, K) e_S` acts on `e_S M` by restricting the action
of `H(𝔤, K)` on `M`, and its unit `e_S` acts as the identity. -/
def cornerAction
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (S : Finset ι) : finiteTypeCorner I h S →ₐ[ℂ] Module.End ℂ (finiteTypePart I models M S) :=
  Algebra.lsmul ℂ ℂ _

/-- The corner action is the scalar multiplication of the module `e_S M` over the corner. -/
theorem cornerAction_apply
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S : Finset ι} (b : finiteTypeCorner I h S) (m : finiteTypePart I models M S) :
    cornerAction M h S b m = b • m :=
  (rfl)

@[simp]
theorem coe_cornerAction_apply
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S : Finset ι} (b : finiteTypeCorner I h S) (m : finiteTypePart I models M S) :
    (cornerAction M h S b m : M) =
      (b.val : Unitization ℂ (archimedeanHeckeAlgebra I K)) • (m : M) := by
  rw [cornerAction_apply, IsIdempotentElem.coe_corner_inr_smul]

/-- **Compatibility with enlarging `S`**: for `S ⊆ T`, the inclusion of `e_S M` in `e_T M`
intertwines the action of an element of the corner at `S` and of its image in the corner at `T`. -/
theorem cornerAction_finiteTypeCornerInclusion
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) (b : finiteTypeCorner I h S)
    (m : finiteTypePart I models M S) :
    cornerAction M h T (finiteTypeCornerInclusion I h hST b)
        (Submodule.inclusion (finiteTypePart_mono hST) m) =
      Submodule.inclusion (finiteTypePart_mono hST) (cornerAction M h S b m) := by
  rw [cornerAction_apply, cornerAction_apply, finiteTypeCornerInclusion]
  exact IsIdempotentElem.cornerInclusion_smul_inclusion _ _ _ _ b m

end Module

/-! ### The finite-type part of a `(𝔤, K)`-module -/

section GKModule

variable {M : Type*} [AddCommGroup M] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]
  [Module ℂ M] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) M]
  (hM : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) M)

/-- The part `e_S V` is the image of `e_S` under the action of the Hecke algebra of `K`. -/
private theorem finiteTypePart_eq_range (S : Finset ι) :
    finiteTypePart I models (GKCarrier hM) S = LinearMap.range
      ((isContinuousGFinite_gkModule hM).heckeAction (finiteTypeIdempotent models S)) := by
  ext v
  simp [Submodule.mem_smul_pointwise_iff_exists]

/-- **The part `e_S V` is the sum of the isotypic components of the types in `S`**, for the
`(𝔤, K)`-module `V` of a nondegenerate module. -/
theorem finiteTypePart_gkCarrier (S : Finset ι) :
    finiteTypePart I models (GKCarrier hM) S =
      ⨆ i ∈ S, (gkModule hM).ρ.isotypicComponent (models i).rep.toRepresentation := by
  rw [finiteTypePart_eq_range,
    (isContinuousGFinite_gkModule hM).range_heckeAction_finiteTypeIdempotent]

variable {hM}

/-- **The part `e_S V` of an irreducible `(𝔤, K)`-module is simple** over the corner
`e_S H(𝔤, K) e_S` if it is nonzero. -/
theorem isSimpleModule_finiteTypePart
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (hirr : (gkModule hM).IsIrreducible) {S : Finset ι}
    (hS : finiteTypePart I models (GKCarrier hM) S ≠ ⊥) :
    IsSimpleModule (finiteTypeCorner I h S) (finiteTypePart I models (GKCarrier hM) S) :=
  have := isSimpleModule_of_isIrreducible_gkModule hM hirr
  have : IsSimpleModule (Unitization ℂ (archimedeanHeckeAlgebra I K)) (GKCarrier hM) :=
    .congr (toGKCarrier hM).symm
  IsIdempotentElem.isSimpleModule_corner_inr_smul_top _ hS

/-- **An irreducible `(𝔤, K)`-module is determined by a nonzero part.** Two nondegenerate modules
with irreducible `(𝔤, K)`-modules are isomorphic over `H(𝔤, K)` if their parts at `e_S` are nonzero
and isomorphic over the corner `e_S H(𝔤, K) e_S`. -/
theorem nonempty_linearEquiv_of_finiteTypePart
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {N : Type*} [AddCommGroup N] [Module (Unitization ℂ (archimedeanHeckeAlgebra I K)) N]
    [Module ℂ N] [IsScalarTower ℂ (Unitization ℂ (archimedeanHeckeAlgebra I K)) N]
    {hN : IsNondegenerate ℂ (archimedeanHeckeAlgebra I K) N}
    (hirr : (gkModule hM).IsIrreducible) (hirr' : (gkModule hN).IsIrreducible) {S : Finset ι}
    (hS : finiteTypePart I models M S ≠ ⊥)
    (φ : finiteTypePart I models M S ≃ₗ[finiteTypeCorner I h S] finiteTypePart I models N S) :
    Nonempty (M ≃ₗ[Unitization ℂ (archimedeanHeckeAlgebra I K)] N) :=
  have := isSimpleModule_of_isIrreducible_gkModule hM hirr
  have := isSimpleModule_of_isIrreducible_gkModule hN hirr'
  IsIdempotentElem.nonempty_linearEquiv_of_corner_inr _ hS φ

end GKModule

/-! ### Compatibility with the idempotents at the finite places -/

section FinitePlaces

variable {G' : Type*} [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [T2Space G']
  {μ : HaarMeasureWithValues ℂ G'}

/-- **Enlarging the type and shrinking the level**: `(e_S ⊗ e_U) * (e_T ⊗ e_W) = e_S ⊗ e_U` for
`S ⊆ T` and `W ≤ U`, for pairwise inequivalent models. -/
theorem tmul_normalizedIndicator_mul_of_subset_of_ge
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) {U W : OpenSubgroup G'} {hU : IsCompact (U : Set G')}
    {hW : IsCompact (W : Set G')} (hU' : IsUnit (μ (U.toCompactOpens hU)))
    (hW' : IsUnit (μ (W.toCompactOpens hW))) (hWU : W ≤ U) :
    (ofCompact I K (finiteTypeIdempotent models S) ⊗ₜ[ℂ]
        HeckeAlgebra.normalizedIndicator μ U hU hU') *
      (ofCompact I K (finiteTypeIdempotent models T) ⊗ₜ[ℂ]
        HeckeAlgebra.normalizedIndicator μ W hW hW') =
      ofCompact I K (finiteTypeIdempotent models S) ⊗ₜ[ℂ]
        HeckeAlgebra.normalizedIndicator μ U hU hU' := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ofCompact_finiteTypeIdempotent_mul_of_subset h hST,
    HeckeAlgebra.normalizedIndicator_mul_normalizedIndicator_of_ge hU' hW' hWU]

/-- **Enlarging the type and shrinking the level**: `(e_T ⊗ e_W) * (e_S ⊗ e_U) = e_S ⊗ e_U` for
`S ⊆ T` and `W ≤ U`, for pairwise inequivalent models. -/
theorem tmul_normalizedIndicator_mul_of_superset_of_le
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S T : Finset ι} (hST : S ⊆ T) {U W : OpenSubgroup G'} {hU : IsCompact (U : Set G')}
    {hW : IsCompact (W : Set G')} (hU' : IsUnit (μ (U.toCompactOpens hU)))
    (hW' : IsUnit (μ (W.toCompactOpens hW))) (hWU : W ≤ U) :
    (ofCompact I K (finiteTypeIdempotent models T) ⊗ₜ[ℂ]
        HeckeAlgebra.normalizedIndicator μ W hW hW') *
      (ofCompact I K (finiteTypeIdempotent models S) ⊗ₜ[ℂ]
        HeckeAlgebra.normalizedIndicator μ U hU hU') =
      ofCompact I K (finiteTypeIdempotent models S) ⊗ₜ[ℂ]
        HeckeAlgebra.normalizedIndicator μ U hU hU' := by
  rw [Algebra.TensorProduct.tmul_mul_tmul, ofCompact_finiteTypeIdempotent_mul_of_superset h hST,
    HeckeAlgebra.normalizedIndicator_mul_normalizedIndicator_of_le hU' hW' hWU]

variable (I) in
/-- **The corner at `e_S ⊗ e_U` is the tensor product of the corners**: the finite-type corner
`e_S H(𝔤, K) e_S` tensored with the corner at `e_U` of the Hecke algebra of `G'`. -/
def finiteTypeCornerTensorEquiv
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    (S : Finset ι) {U : OpenSubgroup G'} {hU : IsCompact (U : Set G')}
    (hU' : IsUnit (μ (U.toCompactOpens hU))) :
    finiteTypeCorner I h S ⊗[ℂ] (HeckeAlgebra.isIdempotentElem_normalizedIndicator hU').Corner ≃ₐ[ℂ]
      ((isIdempotentElem_ofCompact_finiteTypeIdempotent (I := I) h S).tmul (k := ℂ)
        (HeckeAlgebra.isIdempotentElem_normalizedIndicator hU')).Corner :=
  IsIdempotentElem.cornerTensorEquiv _ _

@[simp]
theorem val_finiteTypeCornerTensorEquiv_tmul
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S : Finset ι} {U : OpenSubgroup G'} {hU : IsCompact (U : Set G')}
    (hU' : IsUnit (μ (U.toCompactOpens hU))) (x : finiteTypeCorner I h S)
    (y : (HeckeAlgebra.isIdempotentElem_normalizedIndicator hU').Corner) :
    (finiteTypeCornerTensorEquiv I h S hU' (x ⊗ₜ y)).val = x.val ⊗ₜ y.val :=
  IsIdempotentElem.val_cornerTensorEquiv_tmul ..

/-- The inverse of `finiteTypeCornerTensorEquiv` is the tensor product of the compressions onto the
corners at `e_S` and `e_U`. -/
@[simp]
theorem finiteTypeCornerTensorEquiv_symm_apply
    (h : Pairwise fun i j ↦ IsEmpty (_root_.ContRepresentation.Equiv (models i).rep (models j).rep))
    {S : Finset ι} {U : OpenSubgroup G'} {hU : IsCompact (U : Set G')}
    (hU' : IsUnit (μ (U.toCompactOpens hU)))
    (x : ((isIdempotentElem_ofCompact_finiteTypeIdempotent (I := I) h S).tmul (k := ℂ)
      (HeckeAlgebra.isIdempotentElem_normalizedIndicator hU')).Corner) :
    (finiteTypeCornerTensorEquiv I h S hU').symm x =
      TensorProduct.map
        (isIdempotentElem_ofCompact_finiteTypeIdempotent (I := I) h S).compressLinearMap
        (HeckeAlgebra.isIdempotentElem_normalizedIndicator hU').compressLinearMap x.val :=
  IsIdempotentElem.cornerTensorEquiv_symm_apply ..

/-- **The elements `e_S ⊗ e_U` are local units.** Let `models` be a skeleton of the unitary dual of
`K`, and let `G'` be a group with a cofinal family of compact open subgroups of invertible
pro-order. Suppose that some compact open subgroup of `G'` has invertible volume. Then finitely many
elements of the tensor product of `H(𝔤, K)` with the Hecke algebra of `G'` are fixed on both sides
by `e_S ⊗ e_U`, for some finite set `S` of types and some compact open subgroup `U` of `G'`. -/
theorem exists_tmul_normalizedIndicator_forall_mul_eq_self (h : IsIrrepSkeleton models)
    (hG' : HasCofinalUnitProOrder ℂ G') {U₀ : OpenSubgroup G'} (hU₀ : IsCompact (U₀ : Set G'))
    (h₀ : IsUnit (μ (U₀.toCompactOpens hU₀)))
    (s : Finset (archimedeanHeckeAlgebra I K ⊗[ℂ] HeckeAlgebra μ)) :
    ∃ (S : Finset ι) (U : OpenSubgroup G') (hU : IsCompact (U : Set G'))
      (hU' : IsUnit (μ (U.toCompactOpens hU))), ∀ t ∈ s,
        (ofCompact I K (finiteTypeIdempotent models S) ⊗ₜ[ℂ]
          HeckeAlgebra.normalizedIndicator μ U hU hU') * t = t ∧
        t * (ofCompact I K (finiteTypeIdempotent models S) ⊗ₜ[ℂ]
          HeckeAlgebra.normalizedIndicator μ U hU hU') = t := by
  obtain ⟨u, v, huv⟩ := exists_finset_forall_tmul_mul_eq_self s
  obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_forall_mul_eq_self h u
  obtain ⟨U, hU, hU', hv⟩ :=
    HeckeAlgebra.exists_normalizedIndicator_forall_mul_eq_self hG' hU₀ h₀ v
  exact ⟨S, U, hU, hU', huv _ _ hS hv⟩

end FinitePlaces

end TauCeti.archimedeanHeckeAlgebra
