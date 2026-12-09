/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Constructions

/-!
# The fibrewise product as a closed relation

The total space of a fibrewise product has the topology induced from the product of total
spaces, so a map into it is continuous exactly when its two components are
(`FiberBundle.Prod.continuous_iff`); for a sum `Trivial B F₁ ×ᵇ E₂` with a trivial bundle, the
trivial component may be read as a map to `F₁` (`FiberBundle.Prod.continuous_trivial_prod_iff`).
Each component depends continuously on a vector. Its image consists exactly of pairs with equal
base points. Over a Hausdorff base this gives a closed embedding, useful for properness of bundle
actions. The induced topology also gives `Continuous.whitneySum_exchange` for exchanges of
fibrewise products.
-/

public section

open Bundle Set

/-- On the source base set, `Trivialization.coordChange` for product trivializations
is the pair of the transitions of the factors. -/
@[simp]
theorem Trivialization.coordChange_prod
    {B F G : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace G]
    {P Q : B → Type*} [TopologicalSpace (TotalSpace F P)] [TopologicalSpace (TotalSpace G Q)]
    [∀ b, Zero (P b)] [∀ b, Zero (Q b)]
    (e e' : Trivialization F (π F P)) (d d' : Trivialization G (π G Q))
    {b : B} (he : b ∈ e.baseSet) (hd : b ∈ d.baseSet) (v : F × G) :
    (e.prod d).coordChange (e'.prod d') b v =
      (e.coordChange e' b v.1, d.coordChange d' b v.2) := by
  rcases v with ⟨v, w⟩
  have h : (e.prod d).toOpenPartialHomeomorph.symm (b, v, w) =
      ⟨b, e.symm b v, d.symm b w⟩ := e.prod_symm_apply d b v w
  -- Compute each transition using its inverse at the common source base point.
  rw [Trivialization.coordChange, Trivialization.coordChange, Trivialization.coordChange,
    h, ← e.mk_symm he, ← d.mk_symm hd]
  -- The forward product trivialization applies each factor to its own coordinate.
  rfl

namespace FiberBundle.Prod

variable {B F₁ F₂ : Type*} {E₁ : B → Type*} {E₂ : B → Type*}
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]

/-- The diagonal map of a fibrewise product is a topological embedding. -/
theorem isEmbedding_diag :
    Topology.IsEmbedding (fun p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
      ((⟨p.proj, p.snd.1⟩ : TotalSpace F₁ E₁), (⟨p.proj, p.snd.2⟩ : TotalSpace F₂ E₂))) := by
  refine ⟨isInducing_diag F₁ E₁ F₂ E₂, ?_⟩
  rintro ⟨b, u, v⟩ ⟨b', u', v'⟩ h
  have hb := congrArg (fun q ↦ q.1.proj) h
  dsimp at hb
  subst b'
  simp only [Prod.mk.injEq, TotalSpace.mk_inj] at h
  rcases h with ⟨rfl, rfl⟩
  rfl

/-- **Continuity into a fibrewise product**: a map into the total space of `E₁ ×ᵇ E₂` is continuous
exactly when its two components, read in the total spaces of `E₁` and `E₂`, are. -/
theorem continuous_iff {Z : Type*} [TopologicalSpace Z]
    {f : Z → TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)} :
    Continuous f ↔ Continuous (fun z ↦ (⟨(f z).proj, (f z).snd.1⟩ : TotalSpace F₁ E₁)) ∧
      Continuous (fun z ↦ (⟨(f z).proj, (f z).snd.2⟩ : TotalSpace F₂ E₂)) :=
  (isInducing_diag F₁ E₁ F₂ E₂).continuous_iff.trans continuous_prodMk

/-- **Continuity into a sum with a trivial bundle**: a map into the total space of
`Trivial B F₁ ×ᵇ E₂` is continuous exactly when its base point and its trivial component are
continuous and its second component, read in the total space of `E₂`, is. -/
theorem continuous_trivial_prod_iff [TopologicalSpace B] [TopologicalSpace F₁] {Z : Type*}
    [TopologicalSpace Z] {f : Z → TotalSpace (F₁ × F₂) (Trivial B F₁ ×ᵇ E₂)} :
    Continuous f ↔ Continuous (fun z ↦ (f z).proj) ∧ Continuous (fun z ↦ (f z).snd.1) ∧
      Continuous (fun z ↦ (⟨(f z).proj, (f z).snd.2⟩ : TotalSpace F₂ E₂)) := by
  rw [continuous_iff, (Trivial.isInducing_toProd B F₁).continuous_iff, continuous_prodMk, and_assoc]
  simp only [Function.comp_apply, TotalSpace.toProd, Equiv.coe_fn_mk]

section

variable {X FE FA FC FV FW : Type*}
  {D A C V' W : X → Type*}
  [TopologicalSpace (TotalSpace FE D)] [TopologicalSpace (TotalSpace FA A)]
  [TopologicalSpace (TotalSpace FC C)] [TopologicalSpace (TotalSpace FV V')]
  [TopologicalSpace (TotalSpace FW W)]

/-- Unpack the second summand using `g`, then pair its first component with the original first
summand and apply `f`. This exchange is continuous for the Whitney sum topologies. -/
theorem _root_.Continuous.whitneySum_exchange
    {f : ∀ x, D x × A x → V' x} {g : ∀ x, W x → D x × C x}
    (hf : Continuous (fun p : TotalSpace (FE × FA) (D ×ᵇ A) ↦
      TotalSpace.mk' FV p.proj (f p.proj p.snd)))
    (hg : Continuous (fun p : TotalSpace FW W ↦
      TotalSpace.mk' (FE × FC) (E := D ×ᵇ C) p.proj (g p.proj p.snd))) :
    Continuous (fun p : TotalSpace (FA × FW) (A ×ᵇ W) ↦
      TotalSpace.mk' (FC × FV) (E := C ×ᵇ V') p.proj
        ((g p.proj p.snd.2).2, f p.proj ((g p.proj p.snd.2).1, p.snd.1))) := by
  let q (p : TotalSpace (FA × FW) (A ×ᵇ W)) : TotalSpace (FE × FC) (D ×ᵇ C) :=
    ⟨p.proj, g p.proj p.snd.2⟩
  have hp := (FiberBundle.Prod.isInducing_diag FA A FW W).continuous
  have hq : Continuous q := hg.comp (continuous_snd.comp hp)
  have hparts := (FiberBundle.Prod.isInducing_diag FE D FC C).continuous.comp hq
  have hpair : Continuous (fun p : TotalSpace (FA × FW) (A ×ᵇ W) ↦
      TotalSpace.mk' (FE × FA) (E := D ×ᵇ A) p.proj ((q p).snd.1, p.snd.1)) :=
    (FiberBundle.Prod.isInducing_diag FE D FA A).continuous_iff.2
      ((continuous_fst.comp hparts).prodMk (continuous_fst.comp hp))
  exact (FiberBundle.Prod.isInducing_diag FC C FV V').continuous_iff.2
    ((continuous_snd.comp hparts).prodMk (hf.comp hpair))

end

/-- The first component of a vector of a fibrewise product, as a point of the first bundle,
depends continuously on the vector. -/
theorem continuous_totalSpaceFst :
    Continuous fun p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦ (⟨p.proj, p.snd.1⟩ : TotalSpace F₁ E₁) :=
  (isInducing_diag F₁ E₁ F₂ E₂).continuous.fst

/-- The second component of a vector of a fibrewise product, as a point of the second bundle,
depends continuously on the vector. -/
theorem continuous_totalSpaceSnd :
    Continuous fun p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦ (⟨p.proj, p.snd.2⟩ : TotalSpace F₂ E₂) :=
  (isInducing_diag F₁ E₁ F₂ E₂).continuous.snd

omit [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)] in
/-- The image of the fibrewise product is exactly the same-base relation. -/
theorem range_diag :
    range (fun p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
      ((⟨p.proj, p.snd.1⟩ : TotalSpace F₁ E₁), (⟨p.proj, p.snd.2⟩ : TotalSpace F₂ E₂))) =
      {p | p.1.proj = p.2.proj} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    rfl
  · rcases p with ⟨⟨b, u⟩, ⟨b', v⟩⟩
    intro h
    dsimp at h
    subst b'
    exact ⟨⟨b, u, v⟩, rfl⟩

/-- Over a Hausdorff base the fibrewise product is closed in the product of total spaces. -/
theorem isClosedEmbedding_diag [TopologicalSpace B] [T2Space B]
    (h₁ : Continuous (π F₁ E₁)) (h₂ : Continuous (π F₂ E₂)) :
    Topology.IsClosedEmbedding (fun p : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂) ↦
      ((⟨p.proj, p.snd.1⟩ : TotalSpace F₁ E₁), (⟨p.proj, p.snd.2⟩ : TotalSpace F₂ E₂))) := by
  refine ⟨isEmbedding_diag, ?_⟩
  rw [range_diag]
  exact isClosed_eq (h₁.comp continuous_fst) (h₂.comp continuous_snd)

end FiberBundle.Prod
