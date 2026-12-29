/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
public import Mathlib.Topology.Specialization
public import TauCeti.Topology.Spectral.ConstructibleTopology
import Mathlib.Topology.WithTopology

/-!
# The simplicial space of specialization chains

For a topological space `X`, an `n`-simplex of the simplicial space of specialization chains
`sp(X)` is a tuple `(x₀, …, xₙ)` of points of `X` with `xᵢ ⤳ xⱼ` whenever `i ≤ j`, that is, each
`xᵢ` generalizes every later point. Repetitions are allowed. The tuple lives in the product of
copies of `X` with its constructible topology, and `sp(X) _⦋n⦌` carries the subspace topology.
A morphism `⦋m⦌ ⟶ ⦋n⦌` of the simplex category acts by reindexing coordinates, so faces delete and
degeneracies repeat a coordinate.

The first vertex `γₙ : sp(X) _⦋n⦌ → X`, valued in the original topology, is continuous on a
prespectral space. These maps do not form an augmentation: for a simplicial operator `f`, the first
vertex of `f^* x` is only a specialization of the first vertex of `x`. This makes `sp(X)` a
quasi-augmented simplicial space over `X` in the sense of Scheiderer. Scheiderer, and Kelly, Saito
and Tamme in the form with chains used here, compute the sheaf cohomology of a spectral space
through the cosimplicial sections of the pullbacks of a sheaf along the maps `γₙ`, and deduce
that it vanishes above the Krull dimension.

On a spectral space each level of `sp(X)` is profinite. The underlying simplicial set of `sp(X)` is
the nerve of the opposite of the specialization preorder. On a `T₀` space this preorder is a
partial order, so a chain is nondegenerate exactly when its vertices are pairwise distinct.

## Main declarations

* `TauCeti.specializationChains X ι`: the maps `x : ι → WithConstructibleTopology X` from a
  preorder `ι` with `x i ⤳ x j` for `i ≤ j`.
* `TauCeti.specializationChainSpace X`: the simplicial space of specialization chains, with the
  face and degeneracy formulas `TauCeti.specializationChainSpace.δ_apply_coe` and
  `TauCeti.specializationChainSpace.σ_apply_coe`.
* `TauCeti.specializationChainSpace.objZeroHomeomorph`: the degree-zero space is `X` with its
  constructible topology.
* `TauCeti.specializationChainSpace.exists_edge_of_specializes`: every specialization of
  vertices occurs as the two faces of an edge.
* `TauCeti.specializationChainSpace.firstVertex`: the first-vertex maps `γₙ`, with
  `TauCeti.specializationChainSpace.firstVertex_specializes_firstVertex_map`.
* `TauCeti.isClosed_specializationChains`: on a prespectral space the chains form a closed subset
  of the product; on a spectral space every level is compact, Hausdorff and totally disconnected.
* `TauCeti.specializationChainSpace.forgetIsoNerve`: the underlying simplicial set is the nerve of
  `(Specialization X)ᵒᵈ`.
* `TauCeti.specializationChainSpace.mem_nonDegenerate_iff_injective`: on a `T₀` space a chain is
  nondegenerate exactly when its vertices are pairwise distinct.

## References

* C. Scheiderer, *Quasi-augmented simplicial spaces, with an application to cohomological
  dimension*, J. Pure Appl. Algebra 81 (1992), §2 and §4.
* S. Kelly, S. Saito, G. Tamme, *On pro-cdh descent on derived schemes*, arXiv:2407.04378,
  proof of Lemma 6.6.
-/

public section

open CategoryTheory Opposite Simplicial Topology

universe u

namespace TauCeti

variable (X : Type u) [TopologicalSpace X]

/-- The specialization chains in `X` indexed by a preorder `ι`: the maps
`x : ι → WithConstructibleTopology X` such that `x i` specializes to `x j` in the original topology
of `X` whenever `i ≤ j`. -/
def specializationChains (ι : Type*) [Preorder ι] : Set (ι → WithConstructibleTopology X) :=
  {x | ∀ ⦃i j⦄, i ≤ j → (x i).ofTopology ⤳ (x j).ofTopology}

variable {X} in
@[simp]
theorem mem_specializationChains_iff {ι : Type*} [Preorder ι]
    {x : ι → WithConstructibleTopology X} :
    x ∈ specializationChains X ι ↔ ∀ ⦃i j⦄, i ≤ j → (x i).ofTopology ⤳ (x j).ofTopology :=
  Iff.rfl

variable {X} in
/-- Reindexing a specialization chain along a monotone map gives a specialization chain. -/
theorem comp_mem_specializationChains {ι κ : Type*} [Preorder ι] [Preorder κ]
    {x : κ → WithConstructibleTopology X} (hx : x ∈ specializationChains X κ) {f : ι → κ}
    (hf : Monotone f) : x ∘ f ∈ specializationChains X ι :=
  fun _ _ hij ↦ hx (hf hij)

/-- The simplicial space of specialization chains of `X`: its `n`-simplices are the specialization
chains `(x₀, …, xₙ)` with the subspace topology from the product of constructible topologies, and
simplicial operators act by reindexing coordinates. -/
@[expose] def specializationChainSpace : SimplicialObject TopCat.{u} where
  obj n := TopCat.of (specializationChains X (Fin (n.unop.len + 1)))
  map f := TopCat.ofHom
    { toFun x := ⟨x.val ∘ f.unop.toOrderHom,
        comp_mem_specializationChains x.property f.unop.toOrderHom.monotone⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        exact (continuous_apply (f.unop.toOrderHom i)).comp continuous_subtypeVal }

namespace specializationChainSpace

variable {X}

/-- A simplicial operator acts on a chain by reindexing its vertices. -/
@[simp]
theorem map_apply_coe {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x : (specializationChainSpace X).obj m) (i : Fin (n.unop.len + 1)) :
    ((specializationChainSpace X).map f x).val i = x.val (f.unop.toOrderHom i) :=
  rfl

/-- The `i`-th face of a chain deletes its `i`-th vertex. -/
@[simp]
theorem δ_apply_coe {n : ℕ} (i : Fin (n + 2)) (x : (specializationChainSpace X) _⦋n + 1⦌)
    (j : Fin (n + 1)) : ((specializationChainSpace X).δ i x).val j = x.val (i.succAbove j) :=
  rfl

/-- The `i`-th degeneracy of a chain repeats its `i`-th vertex. -/
@[simp]
theorem σ_apply_coe {n : ℕ} (i : Fin (n + 1)) (x : (specializationChainSpace X) _⦋n⦌)
    (j : Fin (n + 2)) : ((specializationChainSpace X).σ i x).val j = x.val (i.predAbove j) :=
  rfl

/-- Two chains of the same degree are equal when their vertices are equal. -/
@[ext]
theorem ext {n : SimplexCategoryᵒᵖ} {x y : (specializationChainSpace X).obj n}
    (h : ∀ i, x.val i = y.val i) : x = y :=
  Subtype.ext (funext h)

variable (X) in
/-- The degree-zero space of specialization chains is `X` with its constructible topology. -/
def objZeroHomeomorph : (specializationChainSpace X) _⦋0⦌ ≃ₜ WithConstructibleTopology X where
  toFun x := x.val 0
  invFun y := ⟨fun _ ↦ y, fun _ _ _ ↦ specializes_rfl⟩
  left_inv x := ext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).comp continuous_subtypeVal
  continuous_invFun := (continuous_pi fun _ ↦ continuous_id).subtype_mk _

/-- The degree-zero identification evaluates a chain at its unique vertex. -/
@[simp]
theorem objZeroHomeomorph_apply (x : (specializationChainSpace X) _⦋0⦌) :
    objZeroHomeomorph X x = x.val 0 :=
  (rfl)

/-- The inverse degree-zero identification gives the chain with the given unique vertex. -/
@[simp]
theorem objZeroHomeomorph_symm_apply_coe (y : WithConstructibleTopology X) (i : Fin 1) :
    ((objZeroHomeomorph X).symm y).val i = y :=
  (rfl)

/-- Each vertex of a chain generalizes every later vertex. -/
theorem specializes_of_le {n : SimplexCategoryᵒᵖ} (x : (specializationChainSpace X).obj n)
    {i j : Fin (n.unop.len + 1)} (hij : i ≤ j) : (x.val i).ofTopology ⤳ (x.val j).ofTopology :=
  x.property hij

/-- Every specialization between vertices occurs as the two faces of an edge. -/
theorem exists_edge_of_specializes (a b : (specializationChainSpace X) _⦋0⦌)
    (hab : (a.val 0).ofTopology ⤳ (b.val 0).ofTopology) :
    ∃ e : (specializationChainSpace X) _⦋1⦌,
      (specializationChainSpace X).map (SimplexCategory.δ (1 : Fin 2)).op e = a ∧
      (specializationChainSpace X).map (SimplexCategory.δ (0 : Fin 2)).op e = b := by
  refine ⟨⟨![a.val 0, b.val 0], mem_specializationChains_iff.mpr ?_⟩, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact specializes_rfl
    · exact hab
    · exact absurd hij (by decide : ¬ (1 : Fin 2) ≤ 0)
    · exact specializes_rfl
  -- In degree zero each face has just one coordinate.
  all_goals
    refine ext fun i ↦ ?_
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    rfl

variable [PrespectralSpace X]

variable (X) in
/-- The first-vertex map `γₙ : sp(X) _⦋n⦌ → X`, valued in the original topology of `X`. It is
continuous because the constructible topology of a prespectral space refines its topology. -/
def firstVertex (n : SimplexCategoryᵒᵖ) : (specializationChainSpace X).obj n ⟶ TopCat.of X :=
  TopCat.ofHom
    { toFun x := (x.val 0).ofTopology
      continuous_toFun := (continuous_ofTopology_withConstructibleTopology X).comp
        ((continuous_apply 0).comp continuous_subtypeVal) }

/-- The first-vertex map sends a chain to its vertex `x₀`. -/
@[simp]
theorem firstVertex_apply {n : SimplexCategoryᵒᵖ} (x : (specializationChainSpace X).obj n) :
    firstVertex X n x = (x.val 0).ofTopology :=
  (rfl)

/-- The first-vertex maps form a quasi-augmentation: the first vertex of a chain generalizes the
first vertex of each of its images under simplicial operators. -/
theorem firstVertex_specializes_firstVertex_map {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x : (specializationChainSpace X).obj m) :
    firstVertex X m x ⤳ firstVertex X n ((specializationChainSpace X).map f x) :=
  specializes_of_le x (Fin.zero_le _)

/-- A simplicial operator whose underlying map preserves the first vertex commutes with the
first-vertex maps. -/
theorem firstVertex_map_of_apply_zero {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (hf : f.unop.toOrderHom 0 = 0) (x : (specializationChainSpace X).obj m) :
    firstVertex X n ((specializationChainSpace X).map f x) = firstVertex X m x := by
  rw [firstVertex_apply, firstVertex_apply, map_apply_coe, hf]

/-- In degree zero the first-vertex map is the identification of the degree-zero space with `X`. -/
theorem firstVertex_zero_apply (x : (specializationChainSpace X) _⦋0⦌) :
    firstVertex X (op ⦋0⦌) x = (objZeroHomeomorph X x).ofTopology :=
  (rfl)

end specializationChainSpace

/-! ### Topology of the levels -/

/-- On a prespectral space the specialization chains form a closed subset of the product of
constructible topologies. -/
theorem isClosed_specializationChains [PrespectralSpace X] (ι : Type*) [Preorder ι] :
    IsClosed (specializationChains X ι) := by
  have : specializationChains X ι = ⋂ (i) (j) (_ : i ≤ j), (fun x ↦ (x i, x j)) ⁻¹'
      {p : WithConstructibleTopology X × WithConstructibleTopology X |
        p.1.ofTopology ⤳ p.2.ofTopology} := by
    ext x
    simp [specializationChains]
  rw [this]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    (isClosed_setOfPred_specializes_withConstructibleTopology X).preimage
      ((continuous_apply i).prodMk (continuous_apply j))

instance (ι : Type*) [Preorder ι] [CompactSpace X] [QuasiSober X] [PrespectralSpace X]
    [QuasiSeparatedSpace X] : CompactSpace (specializationChains X ι) :=
  isCompact_iff_compactSpace.1 (isClosed_specializationChains X ι).isCompact

instance [CompactSpace X] [QuasiSober X] [PrespectralSpace X] [QuasiSeparatedSpace X]
    (n : SimplexCategoryᵒᵖ) : CompactSpace ((specializationChainSpace X).obj n) :=
  inferInstanceAs (CompactSpace (specializationChains X _))

instance [PrespectralSpace X] [T0Space X] (n : SimplexCategoryᵒᵖ) :
    T2Space ((specializationChainSpace X).obj n) :=
  inferInstanceAs (T2Space (specializationChains X _))

instance [PrespectralSpace X] [T0Space X] (n : SimplexCategoryᵒᵖ) :
    TotallyDisconnectedSpace ((specializationChainSpace X).obj n) :=
  inferInstanceAs (TotallyDisconnectedSpace (specializationChains X _))

/-! ### The underlying simplicial set -/

namespace specializationChainSpace

variable {X}

/-- A specialization chain indexed by `Fin (n + 1)` is a monotone chain in the opposite of the
specialization order. -/
private def equivComposableArrows (n : ℕ) :
    specializationChains X (Fin (n + 1)) ≃ ComposableArrows (Specialization X)ᵒᵈ n where
  toFun x := Monotone.functor (f := fun i ↦ OrderDual.toDual (Specialization.toEquiv
    (x.val i).ofTopology)) fun _ _ hij ↦ x.property hij
  invFun F := ⟨fun i ↦ WithTopology.toTopology _ (Specialization.ofEquiv (OrderDual.ofDual
    (F.obj i))), fun _ _ hij ↦ F.monotone hij⟩
  left_inv _ := rfl
  right_inv _ := nerve.ext_of_isThin (n := op ⦋n⦌) rfl

variable (X) in
/-- The underlying simplicial set of the simplicial space of specialization chains is the nerve of
the opposite of the specialization order. -/
def forgetIsoNerve :
    specializationChainSpace X ⋙ forget TopCat ≅ nerve (Specialization X)ᵒᵈ :=
  NatIso.ofComponents (fun n ↦ (equivComposableArrows n.unop.len).toIso)
    fun _ ↦ by ext; rfl

/-- The identification with the nerve sends a chain to the chain of its vertices. -/
theorem forgetIsoNerve_hom_app_obj {n : SimplexCategoryᵒᵖ}
    (x : (specializationChainSpace X ⋙ forget TopCat).obj n) (i : Fin (n.unop.len + 1)) :
    ((forgetIsoNerve X).hom.app n x).obj i =
      OrderDual.toDual (Specialization.toEquiv (x.val i).ofTopology) :=
  (rfl)

/-- On a `T₀` space a specialization chain is nondegenerate exactly when its vertices are pairwise
distinct. In degree zero every chain is nondegenerate. -/
theorem mem_nonDegenerate_iff_injective [T0Space X] {n : ℕ}
    (x : (specializationChainSpace X ⋙ forget TopCat) _⦋n⦌) :
    x ∈ SSet.nonDegenerate (specializationChainSpace X ⋙ forget TopCat) n ↔
      Function.Injective x.val := by
  rw [← SSet.nonDegenerate_iff_of_mono (forgetIsoNerve X).hom,
    PartialOrder.mem_nerve_nonDegenerate_iff_injective]
  exact ⟨fun h _ _ hij ↦ h (congrArg (fun y ↦ OrderDual.toDual (Specialization.toEquiv
    (WithTopology.ofTopology y))) hij), fun h _ _ hij ↦ h (WithTopology.ofTopology_injective _
    hij)⟩

end specializationChainSpace

end TauCeti
