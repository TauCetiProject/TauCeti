/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Constructions.SumProd
public import TauCeti.Topology.ImplicitAtlas.Prod
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Disjoint unions of implicit atlases

Let `𝒜₁` be an implicit atlas of virtual dimension `d` on `X₁`, indexed by `A₁`, and `𝒜₂` one of
the same virtual dimension `d` on `X₂`, indexed by `A₂`. Their *disjoint union* `𝒜₁.sum 𝒜₂` is
an implicit atlas of virtual dimension `d` on `X₁ ⊕ X₂`, indexed by `A₁ ⊕ A₂` (Pardon,
Lemma 5.2.3). A finite set `I ⊆ A₁ ⊕ A₂` has a left part `I₁ = I.toLeft ⊆ A₁` and a right part
`I₂ = I.toRight ⊆ A₂`, and at `I` the disjoint union atlas has:

* the groups `Γ_α` and obstruction representations `E_α` of the atlas that `α` comes from
  (`Sum.elim Γ₁ Γ₂`, `Sum.elim E₁ E₂` and `TauCeti.ImplicitAtlas.sumElimRep ρ₁ ρ₂`, as for the
  product atlas);
* the thickening `X₁_(I₁)` if `I` has no right indices, `X₂_(I₂)` if it has no left indices, and
  the empty space if it has both (`TauCeti.ImplicitAtlas.SumThickening`); at `I = ∅` it is
  `X₁_∅ ⊕ X₂_∅ ≅ X₁ ⊕ X₂`;
* on the summand `X₁_(I₁)` the action, Kuranishi maps, regular locus and footprint maps of `𝒜₁`,
  and on `X₂_(I₂)` those of `𝒜₂`.

The thickening at an index set with indices from both atlases must be empty. Taking `X₁_(I₁)`
there instead would let the group `Γ₂_(I₂)` act trivially over the regular locus, against the
freeness axiom when it is nontrivial, and the extra obstruction `s_(J \ I)` would have no
component in the directions of `E₂_(J₂ \ I₂)`, against the local product model.

Every axiom of `TauCeti.ImplicitAtlas.Core` holds summand by summand
(`TauCeti.ImplicitAtlas.Core.sum`). The zero sets `Z_IJ` split into those of the two atlases
(`TauCeti.ImplicitAtlas.inl_mem_kuranishiZeroSet_sumKuranishi`,
`TauCeti.ImplicitAtlas.inr_mem_kuranishiZeroSet_sumKuranishi`), and the footprint maps of the
two atlases are open maps (`TauCeti.ImplicitAtlas.Core.isOpenMap_footprintMap`), so the footprint
maps of the disjoint union are again quotient maps onto their images. The regular footprint of
the disjoint union at `I` is the copy of `V₁_(I₁)` in `X₁` when `I₂ = ∅` together with the copy
of `V₂_(I₂)` in `X₂` when `I₁ = ∅` (`TauCeti.ImplicitAtlas.Core.inl_mem_footprint_sum`,
`TauCeti.ImplicitAtlas.Core.inr_mem_footprint_sum`), so these footprints cover `X₁ ⊕ X₂`. A local
product model of `𝒜₁` is one of the disjoint union on the first summand
(`TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_sum_inl`): when `J₂ = ∅` the extra
obstruction space `E_(J \ I)` is `E₁_(J₁ \ I₁)`. Symmetrically for `𝒜₂`.

A moduli space that splits into open and closed pieces gets an atlas from atlases on the pieces
in this way, and the disjoint union atlas is the one on which the virtual class of a disjoint
union is to be compared with the classes of its pieces.

## Main definitions

* `TauCeti.ImplicitAtlas.SumThickening`: the thickenings of a disjoint union atlas.
* `TauCeti.ImplicitAtlas.sumAct`: the actions on the thickenings of a disjoint union atlas.
* `TauCeti.ImplicitAtlas.sumKuranishi`: the Kuranishi maps of a disjoint union atlas.
* `TauCeti.ImplicitAtlas.Core.sum`: the disjoint union of the data and axioms of two implicit
  atlases other than their local product models.
* `TauCeti.ImplicitAtlas.sum`: the disjoint union of two implicit atlases of the same virtual
  dimension.

## Main results

* `TauCeti.ImplicitAtlas.isOpenEmbedding_sumThickening_inl`,
  `TauCeti.ImplicitAtlas.isOpenEmbedding_sumThickening_inr`: the thickenings of the two atlases
  are the open summands of the thickenings of the disjoint union.
* `TauCeti.ImplicitAtlas.Core.footprintMap_sum_inl`,
  `TauCeti.ImplicitAtlas.Core.footprintMap_sum_inr`: the footprint maps of the disjoint union.
* `TauCeti.ImplicitAtlas.Core.inl_mem_footprint_sum`,
  `TauCeti.ImplicitAtlas.Core.inr_mem_footprint_sum`: the regular footprints of the disjoint
  union.
* `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_sum_inl`,
  `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_sum_inr`: local product models of the two
  atlases are local product models of the disjoint union.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases) and Lemma 5.2.3 (disjoint unions).
-/

public section

open Set Topology
open Finset hiding range

namespace TauCeti.ImplicitAtlas

universe u v

variable {A₁ A₂ : Type*}

/-! ### The data of a disjoint union atlas -/

/-- The thickening at `I ⊆ A₁ ⊕ A₂` of the disjoint union of atlases with thickenings `T₁` and
`T₂`: the thickening `T₁ I.toLeft` of the first atlas if `I` has no right indices, the thickening
`T₂ I.toRight` of the second if `I` has no left indices, and empty if `I` has both. -/
abbrev SumThickening (T₁ : Finset A₁ → Type*) (T₂ : Finset A₂ → Type*) (I : Finset (A₁ ⊕ A₂)) :=
  {_x : T₁ I.toLeft // I.toRight = ∅} ⊕ {_y : T₂ I.toRight // I.toLeft = ∅}

section Data

variable {Γ₁ : A₁ → Type u} {Γ₂ : A₂ → Type u} [∀ a, Group (Γ₁ a)] [∀ b, Group (Γ₂ b)]
  {T₁ : Finset A₁ → Type*} {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)]

/-- The action of `Γ_I = Γ₁_(I.toLeft) × Γ₂_(I.toRight)` on the thickening
`TauCeti.ImplicitAtlas.SumThickening T₁ T₂ I` of a disjoint union atlas: `Γ₁_(I.toLeft)` acts on
the first summand and `Γ₂_(I.toRight)` on the second. -/
def sumAct (act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I))
    (act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)) (I : Finset (A₁ ⊕ A₂)) :
    ((α : I) → Sum.elim Γ₁ Γ₂ α) →* (SumThickening T₁ T₂ I ≃ₜ SumThickening T₁ T₂ I) where
  toFun g :=
    (Homeomorph.subtype (p := fun _ ↦ I.toRight = ∅) (q := fun _ ↦ I.toRight = ∅)
        (act₁ I.toLeft ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight) g).1)
        fun _ ↦ Iff.rfl).sumCongr
      (Homeomorph.subtype (p := fun _ ↦ I.toLeft = ∅) (q := fun _ ↦ I.toLeft = ∅)
        (act₂ I.toRight ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight) g).2)
        fun _ ↦ Iff.rfl)
  map_one' := Homeomorph.ext fun
    | .inl x => congrArg Sum.inl <| Subtype.ext <|
        DFunLike.congr_fun (map_one (act₁ I.toLeft)) x.val
    | .inr y => congrArg Sum.inr <| Subtype.ext <|
        DFunLike.congr_fun (map_one (act₂ I.toRight)) y.val
  map_mul' g g' := by
    -- `Equiv.piFinsetSum` underlies the multiplicative equivalence `MulEquiv.piFinsetSum`.
    have h := map_mul (MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight) g g'
    rw [MulEquiv.coe_piFinsetSum] at h
    set e := Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight
    refine Homeomorph.ext fun
      | .inl x => congrArg Sum.inl <| Subtype.ext ?_
      | .inr y => congrArg Sum.inr <| Subtype.ext ?_
    · exact (congrArg (fun p ↦ act₁ I.toLeft p.1 x.val) h).trans
        (DFunLike.congr_fun (map_mul (act₁ I.toLeft) (e g).1 (e g').1) x.val)
    · exact (congrArg (fun p ↦ act₂ I.toRight p.2 y.val) h).trans
        (DFunLike.congr_fun (map_mul (act₂ I.toRight) (e g).2 (e g').2) y.val)

/-- On the first summand, `Γ_I` acts through its left part `Γ₁_(I.toLeft)`. -/
@[simp]
theorem sumAct_inl (act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I))
    (act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)) (I : Finset (A₁ ⊕ A₂))
    (g : (α : I) → Sum.elim Γ₁ Γ₂ α) (x : {_x : T₁ I.toLeft // I.toRight = ∅}) :
    sumAct act₁ act₂ I g (.inl x) =
      .inl ⟨act₁ I.toLeft ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight) g).1 x.val,
        x.property⟩ :=
  (rfl)

/-- On the second summand, `Γ_I` acts through its right part `Γ₂_(I.toRight)`. -/
@[simp]
theorem sumAct_inr (act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I))
    (act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)) (I : Finset (A₁ ⊕ A₂))
    (g : (α : I) → Sum.elim Γ₁ Γ₂ α) (y : {_y : T₂ I.toRight // I.toLeft = ∅}) :
    sumAct act₁ act₂ I g (.inr y) =
      .inr ⟨act₂ I.toRight ((Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) I I.toLeft I.toRight) g).2 y.val,
        y.property⟩ :=
  (rfl)

/-- If `I` has no right indices, the thickening `X₁_(I₁)` of the first atlas is an open subspace
of the thickening `TauCeti.ImplicitAtlas.SumThickening T₁ T₂ I` of a disjoint union atlas: its
first summand. -/
theorem isOpenEmbedding_sumThickening_inl {I : Finset (A₁ ⊕ A₂)} (hI : I.toRight = ∅) :
    IsOpenEmbedding fun x : T₁ I.toLeft ↦ (.inl ⟨x, hI⟩ : SumThickening T₁ T₂ I) :=
  IsOpenEmbedding.inl.comp
    ({ toFun x := ⟨x, hI⟩
       invFun := Subtype.val
       left_inv _ := rfl
       right_inv _ := rfl
       continuous_toFun := continuous_id.subtype_mk _
       continuous_invFun := continuous_subtypeVal } :
      T₁ I.toLeft ≃ₜ {_x : T₁ I.toLeft // I.toRight = ∅}).isOpenEmbedding

/-- If `I` has no left indices, the thickening `X₂_(I₂)` of the second atlas is an open subspace
of the thickening `TauCeti.ImplicitAtlas.SumThickening T₁ T₂ I` of a disjoint union atlas: its
second summand. -/
theorem isOpenEmbedding_sumThickening_inr {I : Finset (A₁ ⊕ A₂)} (hI : I.toLeft = ∅) :
    IsOpenEmbedding fun y : T₂ I.toRight ↦ (.inr ⟨y, hI⟩ : SumThickening T₁ T₂ I) :=
  IsOpenEmbedding.inr.comp
    ({ toFun y := ⟨y, hI⟩
       invFun := Subtype.val
       left_inv _ := rfl
       right_inv _ := rfl
       continuous_toFun := continuous_id.subtype_mk _
       continuous_invFun := continuous_subtypeVal } :
      T₂ I.toRight ≃ₜ {_y : T₂ I.toRight // I.toLeft = ∅}).isOpenEmbedding

end Data

section Kuranishi

variable {T₁ : Finset A₁ → Type*} {T₂ : Finset A₂ → Type*} {E₁ : A₁ → Type v} {E₂ : A₂ → Type v}

/-- The Kuranishi maps of a disjoint union atlas: for `α ∈ J`, the Kuranishi map `s_α` of the atlas
that `α` comes from, on the summand of that atlas. On the other summand, which is empty since `J`
then has indices from both atlases, its value is `0`. -/
def sumKuranishi [∀ a, Zero (E₁ a)] [∀ b, Zero (E₂ b)]
    (s₁ : ∀ (J : Finset A₁) (a : J), T₁ J → E₁ a) (s₂ : ∀ (J : Finset A₂) (b : J), T₂ J → E₂ b) :
    ∀ (J : Finset (A₁ ⊕ A₂)) (α : J), SumThickening T₁ T₂ J → Sum.elim E₁ E₂ α
  | J, ⟨.inl a, h⟩, .inl x => s₁ J.toLeft ⟨a, mem_toLeft.2 h⟩ x.val
  | _, ⟨.inl a, _⟩, .inr _ => (0 : E₁ a)
  | _, ⟨.inr b, _⟩, .inl _ => (0 : E₂ b)
  | J, ⟨.inr b, h⟩, .inr y => s₂ J.toRight ⟨b, mem_toRight.2 h⟩ y.val

variable (s₁ : ∀ (J : Finset A₁) (a : J), T₁ J → E₁ a) (s₂ : ∀ (J : Finset A₂) (b : J), T₂ J → E₂ b)

section Zero

variable [∀ a, Zero (E₁ a)] [∀ b, Zero (E₂ b)]

@[simp]
theorem sumKuranishi_inl_inl (J : Finset (A₁ ⊕ A₂)) (a : A₁) (h : .inl a ∈ J)
    (x : {_x : T₁ J.toLeft // J.toRight = ∅}) :
    sumKuranishi s₁ s₂ J ⟨.inl a, h⟩ (.inl x) = s₁ J.toLeft ⟨a, mem_toLeft.2 h⟩ x.val :=
  (rfl)

@[simp]
theorem sumKuranishi_inr_inr (J : Finset (A₁ ⊕ A₂)) (b : A₂) (h : .inr b ∈ J)
    (y : {_y : T₂ J.toRight // J.toLeft = ∅}) :
    sumKuranishi s₁ s₂ J ⟨.inr b, h⟩ (.inr y) = s₂ J.toRight ⟨b, mem_toRight.2 h⟩ y.val :=
  (rfl)

end Zero

variable [∀ a, NormedAddCommGroup (E₁ a)] [∀ b, NormedAddCommGroup (E₂ b)]

/-- A point of the first summand lies in the zero set `Z_IJ` of the disjoint union exactly when it
lies in the zero set `Z₁_(I₁J₁)` of the first atlas. -/
@[simp high]
theorem inl_mem_kuranishiZeroSet_sumKuranishi {I J : Finset (A₁ ⊕ A₂)}
    (x : {_x : T₁ J.toLeft // J.toRight = ∅}) :
    (.inl x : SumThickening T₁ T₂ J) ∈
        kuranishiZeroSet (sumKuranishi s₁ s₂) I J ↔
      x.val ∈ kuranishiZeroSet s₁ I.toLeft J.toLeft := by
  simp only [mem_kuranishiZeroSet]
  refine ⟨fun hx a ha ↦ hx ⟨.inl a, mem_toLeft.1 a.property⟩ (by simpa using ha), ?_⟩
  rintro hx ⟨α | α, hα⟩ hαI
  · exact hx ⟨α, mem_toLeft.2 hα⟩ (by simpa using hαI)
  · rfl

/-- A point of the second summand lies in the zero set `Z_IJ` of the disjoint union exactly when
it lies in the zero set `Z₂_(I₂J₂)` of the second atlas. -/
@[simp high]
theorem inr_mem_kuranishiZeroSet_sumKuranishi {I J : Finset (A₁ ⊕ A₂)}
    (y : {_y : T₂ J.toRight // J.toLeft = ∅}) :
    (.inr y : SumThickening T₁ T₂ J) ∈
        kuranishiZeroSet (sumKuranishi s₁ s₂) I J ↔
      y.val ∈ kuranishiZeroSet s₂ I.toRight J.toRight := by
  simp only [mem_kuranishiZeroSet]
  refine ⟨fun hy b hb ↦ hy ⟨.inr b, mem_toRight.1 b.property⟩ (by simpa using hb), ?_⟩
  rintro hy ⟨α | α, hα⟩ hαI
  · rfl
  · exact hy ⟨α, mem_toRight.2 hα⟩ (by simpa using hαI)

end Kuranishi

/-! ### The disjoint union of the core data -/

variable [DecidableEq A₁] [DecidableEq A₂]
  {Γ₁ : A₁ → Type u} [∀ a, Group (Γ₁ a)] [∀ a, Finite (Γ₁ a)]
  {E₁ : A₁ → Type v} [∀ a, NormedAddCommGroup (E₁ a)] [∀ a, NormedSpace ℝ (E₁ a)]
  [∀ a, FiniteDimensional ℝ (E₁ a)] {ρ₁ : ∀ a, Representation ℝ (Γ₁ a) (E₁ a)}
  {T₁ : Finset A₁ → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset A₁, ((a : I) → Γ₁ a) →* (T₁ I ≃ₜ T₁ I)}
  {X₁ : Type*} [TopologicalSpace X₁]
  {Γ₂ : A₂ → Type u} [∀ b, Group (Γ₂ b)] [∀ b, Finite (Γ₂ b)]
  {E₂ : A₂ → Type v} [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
  [∀ b, FiniteDimensional ℝ (E₂ b)] {ρ₂ : ∀ b, Representation ℝ (Γ₂ b) (E₂ b)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((b : I) → Γ₂ b) →* (T₂ I ≃ₜ T₂ I)}
  {X₂ : Type*} [TopologicalSpace X₂]

namespace Core

variable (𝒜₁ : ImplicitAtlas.Core Γ₁ E₁ ρ₁ T₁ act₁ X₁) (𝒜₂ : ImplicitAtlas.Core Γ₂ E₂ ρ₂ T₂ act₂ X₂)

/-- The footprint map of a disjoint union atlas on the points of `Z_IJ` in the first summand. -/
private def sumFootprintMapInl {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x : {x : {_x : T₁ J.toLeft // J.toRight = ∅} // (.inl x : SumThickening T₁ T₂ J) ∈
      kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J}) :
    {_x : T₁ I.toLeft // I.toRight = ∅} :=
  ⟨𝒜₁.footprintMap (toLeft_subset_toLeft h)
      ⟨x.val.val, (inl_mem_kuranishiZeroSet_sumKuranishi _ _ _).1 x.property⟩,
    subset_empty.1 (x.val.property ▸ toRight_subset_toRight h)⟩

/-- The footprint map of a disjoint union atlas on the points of `Z_IJ` in the second summand. -/
private def sumFootprintMapInr {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (y : {y : {_y : T₂ J.toRight // J.toLeft = ∅} // (.inr y : SumThickening T₁ T₂ J) ∈
      kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J}) :
    {_y : T₂ I.toRight // I.toLeft = ∅} :=
  ⟨𝒜₂.footprintMap (toRight_subset_toRight h)
      ⟨y.val.val, (inr_mem_kuranishiZeroSet_sumKuranishi _ _ _).1 y.property⟩,
    subset_empty.1 (y.val.property ▸ toLeft_subset_toLeft h)⟩

/-- The footprint map `ψ_IJ` of a disjoint union atlas: `ψ₁_(I₁J₁)` on the first summand and
`ψ₂_(I₂J₂)` on the second. -/
private def sumFootprintMap {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J) :
    kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J → SumThickening T₁ T₂ I :=
  Sum.map (sumFootprintMapInl 𝒜₁ 𝒜₂ h) (sumFootprintMapInr 𝒜₁ 𝒜₂ h) ∘ Homeomorph.subtypeSum

private theorem sumFootprintMap_inl {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x : {_x : T₁ J.toLeft // J.toRight = ∅})
    (hx : (.inl x : SumThickening T₁ T₂ J) ∈
      kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J) :
    sumFootprintMap 𝒜₁ 𝒜₂ h ⟨.inl x, hx⟩ =
      .inl ⟨𝒜₁.footprintMap (toLeft_subset_toLeft h)
          ⟨x.val, (inl_mem_kuranishiZeroSet_sumKuranishi _ _ _).1 hx⟩,
        subset_empty.1 (x.property ▸ toRight_subset_toRight h)⟩ := by
  rw [sumFootprintMap, Function.comp_apply, Homeomorph.subtypeSum_apply_inl, Sum.map_inl]
  -- This is the definition of `sumFootprintMapInl`.
  rfl

private theorem sumFootprintMap_inr {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (y : {_y : T₂ J.toRight // J.toLeft = ∅})
    (hy : (.inr y : SumThickening T₁ T₂ J) ∈
      kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J) :
    sumFootprintMap 𝒜₁ 𝒜₂ h ⟨.inr y, hy⟩ =
      .inr ⟨𝒜₂.footprintMap (toRight_subset_toRight h)
          ⟨y.val, (inr_mem_kuranishiZeroSet_sumKuranishi _ _ _).1 hy⟩,
        subset_empty.1 (y.property ▸ toLeft_subset_toLeft h)⟩ := by
  rw [sumFootprintMap, Function.comp_apply, Homeomorph.subtypeSum_apply_inr, Sum.map_inr]
  -- This is the definition of `sumFootprintMapInr`.
  rfl

private theorem continuous_sumFootprintMap {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J) :
    Continuous (sumFootprintMap 𝒜₁ 𝒜₂ h) :=
  (((𝒜₁.continuous_footprintMap _).comp (by fun_prop)).subtype_mk _ |>.sumMap
    (((𝒜₂.continuous_footprintMap _).comp (by fun_prop)).subtype_mk _)).comp
      Homeomorph.subtypeSum.continuous

/-- The footprint map of a disjoint union atlas is an open map. If `J` has no right indices, the
points of `Z_IJ` in the first summand form a copy of `Z₁_(I₁J₁)`, on which it is `ψ₁_(I₁J₁)`;
otherwise there are none. -/
private theorem isOpenMap_sumFootprintMap {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J) :
    IsOpenMap (sumFootprintMap 𝒜₁ 𝒜₂ h) := by
  refine (IsOpenMap.sumMap ?_ ?_).comp Homeomorph.subtypeSum.isOpenMap
  · by_cases hJ : J.toRight = ∅
    · let e : {x : {_x : T₁ J.toLeft // J.toRight = ∅} // (.inl x : SumThickening T₁ T₂ J) ∈
          kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J} ≃ₜ
            kuranishiZeroSet 𝒜₁.kuranishi I.toLeft J.toLeft :=
        { toFun x := ⟨x.val.val, (inl_mem_kuranishiZeroSet_sumKuranishi _ _ _).1 x.property⟩
          invFun z := ⟨⟨z.val, hJ⟩, (inl_mem_kuranishiZeroSet_sumKuranishi _ _ _).2 z.property⟩
          left_inv _ := rfl
          right_inv _ := rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact ((𝒜₁.isOpenMap_footprintMap _).comp e.isOpenMap).subtype_mk _
    · have : IsEmpty {x : {_x : T₁ J.toLeft // J.toRight = ∅} // (.inl x : SumThickening T₁ T₂ J) ∈
          kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J} :=
        ⟨fun x ↦ hJ x.val.property⟩
      exact fun U _ ↦ by simp [Set.eq_empty_of_isEmpty U]
  · by_cases hJ : J.toLeft = ∅
    · let e : {y : {_y : T₂ J.toRight // J.toLeft = ∅} // (.inr y : SumThickening T₁ T₂ J) ∈
          kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J} ≃ₜ
            kuranishiZeroSet 𝒜₂.kuranishi I.toRight J.toRight :=
        { toFun y := ⟨y.val.val, (inr_mem_kuranishiZeroSet_sumKuranishi _ _ _).1 y.property⟩
          invFun z := ⟨⟨z.val, hJ⟩, (inr_mem_kuranishiZeroSet_sumKuranishi _ _ _).2 z.property⟩
          left_inv _ := rfl
          right_inv _ := rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact ((𝒜₂.isOpenMap_footprintMap _).comp e.isOpenMap).subtype_mk _
    · have : IsEmpty {y : {_y : T₂ J.toRight // J.toLeft = ∅} // (.inr y : SumThickening T₁ T₂ J) ∈
          kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J} :=
        ⟨fun y ↦ hJ y.val.property⟩
      exact fun U _ ↦ by simp [Set.eq_empty_of_isEmpty U]

/-- A point of the first summand of `X_I` lies in the image `U_IJ` of the footprint map of a
disjoint union atlas exactly when `J` has no right indices and the point lies in `U₁_(I₁J₁)`. -/
private theorem inl_mem_range_sumFootprintMap {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x : {_x : T₁ I.toLeft // I.toRight = ∅}) :
    .inl x ∈ range (sumFootprintMap 𝒜₁ 𝒜₂ h) ↔
      J.toRight = ∅ ∧ x.val ∈ range (𝒜₁.footprintMap (toLeft_subset_toLeft h)) := by
  constructor
  · rintro ⟨⟨z | z, hz⟩, hzx⟩
    · rw [sumFootprintMap_inl, Sum.inl.injEq] at hzx
      exact ⟨z.property, _, congrArg Subtype.val hzx⟩
    · simp [sumFootprintMap_inr] at hzx
  · rintro ⟨hJ, z, hzx⟩
    exact ⟨⟨.inl ⟨z.val, hJ⟩, (inl_mem_kuranishiZeroSet_sumKuranishi _ _ _).2 z.property⟩, by
      rw [sumFootprintMap_inl]
      exact congrArg Sum.inl (Subtype.ext hzx)⟩

/-- A point of the second summand of `X_I` lies in the image `U_IJ` of the footprint map of a
disjoint union atlas exactly when `J` has no left indices and the point lies in `U₂_(I₂J₂)`. -/
private theorem inr_mem_range_sumFootprintMap {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (y : {_y : T₂ I.toRight // I.toLeft = ∅}) :
    .inr y ∈ range (sumFootprintMap 𝒜₁ 𝒜₂ h) ↔
      J.toLeft = ∅ ∧ y.val ∈ range (𝒜₂.footprintMap (toRight_subset_toRight h)) := by
  constructor
  · rintro ⟨⟨z | z, hz⟩, hzy⟩
    · simp [sumFootprintMap_inl] at hzy
    · rw [sumFootprintMap_inr, Sum.inr.injEq] at hzy
      exact ⟨z.property, _, congrArg Subtype.val hzy⟩
  · rintro ⟨hJ, z, hzy⟩
    exact ⟨⟨.inr ⟨z.val, hJ⟩, (inr_mem_kuranishiZeroSet_sumKuranishi _ _ _).2 z.property⟩, by
      rw [sumFootprintMap_inr]
      exact congrArg Sum.inr (Subtype.ext hzy)⟩

/-- `U_IJ₁ ∩ U_IJ₂ = U_I(J₁ ∪ J₂)` for the footprint maps of a disjoint union atlas: on each summand
this is the same identity for the atlas of that summand, and `J₁ ∪ J₂` has no right (left)
indices exactly when `J₁` and `J₂` have none. -/
private theorem range_sumFootprintMap_inter {I J₁ J₂ : Finset (A₁ ⊕ A₂)} (h₁ : I ⊆ J₁)
    (h₂ : I ⊆ J₂) :
    range (sumFootprintMap 𝒜₁ 𝒜₂ h₁) ∩ range (sumFootprintMap 𝒜₁ 𝒜₂ h₂) =
      range (sumFootprintMap 𝒜₁ 𝒜₂ (h₁.trans (Finset.subset_union_left (s₂ := J₂)))) := by
  have h₁₂ := 𝒜₁.range_footprintMap_inter (toLeft_subset_toLeft h₁) (toLeft_subset_toLeft h₂)
  have h₁₂' := 𝒜₂.range_footprintMap_inter (toRight_subset_toRight h₁)
    (toRight_subset_toRight h₂)
  rw [𝒜₁.range_footprintMap_eq_of_eq _ (toLeft_subset_toLeft (h₁.trans subset_union_left))
    toLeft_union.symm] at h₁₂
  rw [𝒜₂.range_footprintMap_eq_of_eq _ (toRight_subset_toRight (h₁.trans subset_union_left))
    toRight_union.symm] at h₁₂'
  ext (x | y)
  · simp only [mem_inter_iff, inl_mem_range_sumFootprintMap, toRight_union, union_eq_empty,
      ← h₁₂]
    tauto
  · simp only [mem_inter_iff, inr_mem_range_sumFootprintMap, toLeft_union, union_eq_empty,
      ← h₁₂']
    tauto

/-- The fibres of the footprint map `ψ_IJ` of a disjoint union atlas are the orbits of
`Γ_(J \ I)`: on the first summand `J` has no right indices, so `Γ_(J \ I)` is `Γ₁_(J₁ \ I₁)` and
the fibres are those of `ψ₁_(I₁J₁)`, and symmetrically on the second summand. -/
private theorem sumFootprintMap_eq_sumFootprintMap_iff {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x y : kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J) :
    sumFootprintMap 𝒜₁ 𝒜₂ h x = sumFootprintMap 𝒜₁ 𝒜₂ h y ↔
      ∃ g : (α : J) → Sum.elim Γ₁ Γ₂ α,
        Finset.restrict₂ (π := Sum.elim Γ₁ Γ₂) h g = 1 ∧ sumAct act₁ act₂ J g x = y := by
  let e := Equiv.piFinsetSum (Sum.elim Γ₁ Γ₂) J J.toLeft J.toRight
  obtain ⟨x | x, hx⟩ := x <;> obtain ⟨y | y, hy⟩ := y
  · rw [sumFootprintMap_inl, sumFootprintMap_inl, Sum.inl.injEq, Subtype.mk.injEq,
      𝒜₁.footprintMap_eq_footprintMap_iff]
    constructor
    · rintro ⟨g₁, hg₁, hgx⟩
      refine ⟨e.symm (g₁, 1), (restrict₂_eq_one_iff_piFinsetSum h _).2 ?_, ?_⟩
      · rw [e.apply_symm_apply]
        exact ⟨hg₁, rfl⟩
      · rw [sumAct_inl]
        exact congrArg Sum.inl (Subtype.ext (by rw [e.apply_symm_apply]; exact hgx))
    · rintro ⟨g, hg, hgx⟩
      rw [sumAct_inl, Sum.inl.injEq] at hgx
      exact ⟨(e g).1, ((restrict₂_eq_one_iff_piFinsetSum h g).1 hg).1, congrArg Subtype.val hgx⟩
  · simp [sumFootprintMap_inl, sumFootprintMap_inr]
  · simp [sumFootprintMap_inl, sumFootprintMap_inr]
  · rw [sumFootprintMap_inr, sumFootprintMap_inr, Sum.inr.injEq, Subtype.mk.injEq,
      𝒜₂.footprintMap_eq_footprintMap_iff]
    constructor
    · rintro ⟨g₂, hg₂, hgy⟩
      refine ⟨e.symm (1, g₂), (restrict₂_eq_one_iff_piFinsetSum h _).2 ?_, ?_⟩
      · rw [e.apply_symm_apply]
        exact ⟨rfl, hg₂⟩
      · rw [sumAct_inr]
        exact congrArg Sum.inr (Subtype.ext (by rw [e.apply_symm_apply]; exact hgy))
    · rintro ⟨g, hg, hgy⟩
      rw [sumAct_inr, Sum.inr.injEq] at hgy
      exact ⟨(e g).2, ((restrict₂_eq_one_iff_piFinsetSum h g).1 hg).2, congrArg Subtype.val hgy⟩

/-- `Γ_(J \ I)` acts freely on the points of `Z_IJ` of a disjoint union atlas over the regular
locus of `X_I`: on the first summand `J` has no right indices, so `Γ_(J \ I)` is `Γ₁_(J₁ \ I₁)`,
which acts freely there, and symmetrically on the second summand. -/
private theorem eq_one_of_sumAct_eq {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x : kuranishiZeroSet (sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi) I J)
    (hx : sumFootprintMap 𝒜₁ 𝒜₂ h x ∈ {z | Sum.elim (fun x ↦ x.val ∈ 𝒜₁.regLocus I.toLeft)
      (fun y ↦ y.val ∈ 𝒜₂.regLocus I.toRight) z})
    (g : (α : J) → Sum.elim Γ₁ Γ₂ α) (hg : Finset.restrict₂ (π := Sum.elim Γ₁ Γ₂) h g = 1)
    (hgx : sumAct act₁ act₂ J g x = x) : g = 1 := by
  obtain ⟨hg₁, hg₂⟩ := (restrict₂_eq_one_iff_piFinsetSum h g).1 hg
  refine (MulEquiv.piFinsetSum (Sum.elim Γ₁ Γ₂) J J.toLeft J.toRight).map_eq_one_iff.1 ?_
  rw [MulEquiv.coe_piFinsetSum]
  obtain ⟨x | x, hx'⟩ := x
  · rw [sumFootprintMap_inl] at hx
    rw [sumAct_inl, Sum.inl.injEq, Subtype.mk.injEq] at hgx
    -- `J` has no right indices, so the right part of `g` is trivial.
    have : IsEmpty J.toRight := by rw [x.property]; infer_instance
    exact Prod.ext (𝒜₁.eq_one_of_act_eq (toLeft_subset_toLeft h) ⟨x.val, _⟩ hx _ hg₁ hgx)
      (Subsingleton.elim _ _)
  · rw [sumFootprintMap_inr] at hx
    rw [sumAct_inr, Sum.inr.injEq, Subtype.mk.injEq] at hgx
    have : IsEmpty J.toLeft := by rw [x.property]; infer_instance
    exact Prod.ext (Subsingleton.elim _ _)
      (𝒜₂.eq_one_of_act_eq (toRight_subset_toRight h) ⟨x.val, _⟩ hx _ hg₂ hgx)

/-- The **disjoint union** of the data and axioms, other than the local product models, of
implicit atlases `𝒜₁` on `X₁` and `𝒜₂` on `X₂`, indexed by `A₁ ⊕ A₂`. At a finite
`I ⊆ A₁ ⊕ A₂` its thickening is `X₁_(I.toLeft)` if `I` has no right indices, `X₂_(I.toRight)` if
it has no left indices, and empty otherwise; on each summand its Kuranishi maps, regular locus and
footprint maps are those of the atlas the summand comes from. -/
def sum : ImplicitAtlas.Core (Sum.elim Γ₁ Γ₂) (Sum.elim E₁ E₂) (sumElimRep ρ₁ ρ₂)
    (SumThickening T₁ T₂) (sumAct act₁ act₂) (X₁ ⊕ X₂) where
  -- `T₁ (∅.toLeft)` is `T₁ ∅` by definition, since `Finset.toLeft ∅` is `∅` by `rfl`.
  baseHomeomorph :=
    { toFun := Sum.map (fun x ↦ 𝒜₁.baseHomeomorph x.val) fun y ↦ 𝒜₂.baseHomeomorph y.val
      invFun := Sum.map (fun x ↦ ⟨𝒜₁.baseHomeomorph.symm x, rfl⟩)
        fun y ↦ ⟨𝒜₂.baseHomeomorph.symm y, rfl⟩
      left_inv
        | .inl x => congrArg Sum.inl (Subtype.ext (𝒜₁.baseHomeomorph.symm_apply_apply x.val))
        | .inr y => congrArg Sum.inr (Subtype.ext (𝒜₂.baseHomeomorph.symm_apply_apply y.val))
      right_inv
        | .inl x => congrArg Sum.inl (𝒜₁.baseHomeomorph.apply_symm_apply x)
        | .inr y => congrArg Sum.inr (𝒜₂.baseHomeomorph.apply_symm_apply y)
      continuous_toFun := (𝒜₁.baseHomeomorph.continuous.comp continuous_subtypeVal).sumMap
        (𝒜₂.baseHomeomorph.continuous.comp continuous_subtypeVal)
      continuous_invFun := (𝒜₁.baseHomeomorph.symm.continuous.subtype_mk _).sumMap
        (𝒜₂.baseHomeomorph.symm.continuous.subtype_mk _) }
  kuranishi := sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi
  continuous_kuranishi
    | _, ⟨.inl _, _⟩ => continuous_sum_dom.2
        ⟨(𝒜₁.continuous_kuranishi _ _).comp continuous_subtypeVal, continuous_const⟩
    | _, ⟨.inr _, _⟩ => continuous_sum_dom.2
        ⟨continuous_const, (𝒜₂.continuous_kuranishi _ _).comp continuous_subtypeVal⟩
  kuranishi_act
    | _, ⟨.inl _, _⟩, _, .inl _ => by
      simp only [sumAct_inl, sumKuranishi_inl_inl, sumElimRep_inl]
      exact 𝒜₁.kuranishi_act _ _ _ _
    | _, ⟨.inl _, _⟩, _, .inr _ => (map_zero _).symm
    | _, ⟨.inr _, _⟩, _, .inl _ => (map_zero _).symm
    | _, ⟨.inr _, _⟩, _, .inr _ => by
      simp only [sumAct_inr, sumKuranishi_inr_inr, sumElimRep_inr]
      exact 𝒜₂.kuranishi_act _ _ _ _
  regLocus I := {z | Sum.elim (fun x ↦ x.val ∈ 𝒜₁.regLocus I.toLeft)
    (fun y ↦ y.val ∈ 𝒜₂.regLocus I.toRight) z}
  isOpen_regLocus I := isOpen_sum_iff.2
    ⟨(𝒜₁.isOpen_regLocus _).preimage continuous_subtypeVal,
      (𝒜₂.isOpen_regLocus _).preimage continuous_subtypeVal⟩
  act_mem_regLocus
    | _, _, .inl _, hx => 𝒜₁.act_mem_regLocus _ _ _ hx
    | _, _, .inr _, hy => 𝒜₂.act_mem_regLocus _ _ _ hy
  footprintMap _ _ := sumFootprintMap 𝒜₁ 𝒜₂
  continuous_footprintMap _ _ := continuous_sumFootprintMap 𝒜₁ 𝒜₂
  footprintMap_act I J h g x hx := by
    obtain ⟨x | x, hx'⟩ := x
    · simp only [sumAct_inl, sumFootprintMap_inl]
      exact congrArg Sum.inl (Subtype.ext
        (𝒜₁.footprintMap_act (toLeft_subset_toLeft h) _ ⟨x.val, _⟩ _))
    · simp only [sumAct_inr, sumFootprintMap_inr]
      exact congrArg Sum.inr (Subtype.ext
        (𝒜₂.footprintMap_act (toRight_subset_toRight h) _ ⟨x.val, _⟩ _))
  footprintMap_self I x := by
    obtain x | x := x
    · rw [sumFootprintMap_inl]
      exact congrArg Sum.inl (Subtype.ext (𝒜₁.footprintMap_self _ x.val))
    · rw [sumFootprintMap_inr]
      exact congrArg Sum.inr (Subtype.ext (𝒜₂.footprintMap_self _ x.val))
  footprintMap_footprintMap I J K hIJ hJK x hx hx' := by
    obtain ⟨x | x, hx₀⟩ := x
    · simp only [sumFootprintMap_inl]
      exact congrArg Sum.inl (Subtype.ext
        (𝒜₁.footprintMap_footprintMap (toLeft_subset_toLeft hIJ) (toLeft_subset_toLeft hJK)
          ⟨x.val, _⟩ _ _))
    · simp only [sumFootprintMap_inr]
      exact congrArg Sum.inr (Subtype.ext
        (𝒜₂.footprintMap_footprintMap (toRight_subset_toRight hIJ) (toRight_subset_toRight hJK)
          ⟨x.val, _⟩ _ _))
  kuranishi_footprintMap
    | _, _, h, ⟨.inl x, _⟩, ⟨.inl a, _⟩ => by
      rw [sumFootprintMap_inl, sumKuranishi_inl_inl, sumKuranishi_inl_inl]
      exact 𝒜₁.kuranishi_footprintMap (toLeft_subset_toLeft h) ⟨x.val, _⟩ ⟨a, _⟩
    -- An index of the other atlas: both sides are `0`, on summands that are in fact empty.
    | _, _, h, ⟨.inl x, _⟩, ⟨.inr b, _⟩ => by
      rw [sumFootprintMap_inl]
      rfl
    | _, _, h, ⟨.inr y, _⟩, ⟨.inl a, _⟩ => by
      rw [sumFootprintMap_inr]
      rfl
    | _, _, h, ⟨.inr y, _⟩, ⟨.inr b, _⟩ => by
      rw [sumFootprintMap_inr, sumKuranishi_inr_inr, sumKuranishi_inr_inr]
      exact 𝒜₂.kuranishi_footprintMap (toRight_subset_toRight h) ⟨y.val, _⟩ ⟨b, _⟩
  isOpen_range_footprintMap I J h := by
    refine isOpen_sum_iff.2 ⟨?_, ?_⟩
    · rw [show Sum.inl ⁻¹' range (sumFootprintMap 𝒜₁ 𝒜₂ h) = {_x | J.toRight = ∅} ∩
          Subtype.val ⁻¹' range (𝒜₁.footprintMap (toLeft_subset_toLeft h)) from
        ext (inl_mem_range_sumFootprintMap 𝒜₁ 𝒜₂ h)]
      exact isOpen_const.inter ((𝒜₁.isOpen_range_footprintMap _).preimage continuous_subtypeVal)
    · rw [show Sum.inr ⁻¹' range (sumFootprintMap 𝒜₁ 𝒜₂ h) = {_y | J.toLeft = ∅} ∩
          Subtype.val ⁻¹' range (𝒜₂.footprintMap (toRight_subset_toRight h)) from
        ext (inr_mem_range_sumFootprintMap 𝒜₁ 𝒜₂ h)]
      exact isOpen_const.inter ((𝒜₂.isOpen_range_footprintMap _).preimage continuous_subtypeVal)
  range_footprintMap_inter _ _ _ := range_sumFootprintMap_inter 𝒜₁ 𝒜₂
  footprintMap_mem_range_iff I J K hIJ hJK x := by
    obtain ⟨x | x, hx⟩ := x
    · rw [sumFootprintMap_inl, inl_mem_range_sumFootprintMap, inl_mem_range_sumFootprintMap]
      exact and_congr_right fun _ ↦ 𝒜₁.footprintMap_mem_range_iff (toLeft_subset_toLeft hIJ)
        (toLeft_subset_toLeft hJK) ⟨x.val, _⟩
    · rw [sumFootprintMap_inr, inr_mem_range_sumFootprintMap, inr_mem_range_sumFootprintMap]
      exact and_congr_right fun _ ↦ 𝒜₂.footprintMap_mem_range_iff (toRight_subset_toRight hIJ)
        (toRight_subset_toRight hJK) ⟨x.val, _⟩
  isQuotientMap_footprintMap _ _ h :=
    IsOpenQuotientMap.isQuotientMap
      ⟨rangeFactorization_surjective, (continuous_sumFootprintMap 𝒜₁ 𝒜₂ h).rangeFactorization,
        (isOpenMap_sumFootprintMap 𝒜₁ 𝒜₂ h).subtype_mk _⟩
  footprintMap_eq_footprintMap_iff _ _ := sumFootprintMap_eq_sumFootprintMap_iff 𝒜₁ 𝒜₂
  mem_regLocus_of_footprintMap_mem I J h x hx := by
    obtain ⟨x | x, hx'⟩ := x
    · rw [sumFootprintMap_inl] at hx
      exact 𝒜₁.mem_regLocus_of_footprintMap_mem (toLeft_subset_toLeft h) ⟨x.val, _⟩ hx
    · rw [sumFootprintMap_inr] at hx
      exact 𝒜₂.mem_regLocus_of_footprintMap_mem (toRight_subset_toRight h) ⟨x.val, _⟩ hx
  eq_one_of_act_eq _ _ := eq_one_of_sumAct_eq 𝒜₁ 𝒜₂
  exists_footprintMap_eq
    | .inl y => by
      obtain ⟨I₁, x₁, hx₁, hy₁⟩ := 𝒜₁.exists_footprintMap_eq y
      -- The left part of `I₁ ⊔ ∅` is `I₁`.
      obtain ⟨x₁, hx₁, hy₁⟩ :
          ∃ x : kuranishiZeroSet 𝒜₁.kuranishi ∅ (I₁.disjSum (∅ : Finset A₂)).toLeft,
          x.val ∈ 𝒜₁.regLocus _ ∧
            𝒜₁.baseHomeomorph (𝒜₁.footprintMap (Finset.empty_subset _) x) = y := by
        rw [toLeft_disjSum]
        exact ⟨x₁, hx₁, hy₁⟩
      exact ⟨I₁.disjSum (∅ : Finset A₂), ⟨.inl ⟨x₁.val, toRight_disjSum⟩,
        (inl_mem_kuranishiZeroSet_sumKuranishi _ _ _).2 x₁.property⟩, hx₁,
        by rw [sumFootprintMap_inl]; exact congrArg Sum.inl hy₁⟩
    | .inr y => by
      obtain ⟨I₂, x₂, hx₂, hy₂⟩ := 𝒜₂.exists_footprintMap_eq y
      obtain ⟨x₂, hx₂, hy₂⟩ :
          ∃ x : kuranishiZeroSet 𝒜₂.kuranishi ∅ ((∅ : Finset A₁).disjSum I₂).toRight,
          x.val ∈ 𝒜₂.regLocus _ ∧
            𝒜₂.baseHomeomorph (𝒜₂.footprintMap (Finset.empty_subset _) x) = y := by
        rw [toRight_disjSum]
        exact ⟨x₂, hx₂, hy₂⟩
      exact ⟨(∅ : Finset A₁).disjSum I₂, ⟨.inr ⟨x₂.val, toLeft_disjSum⟩,
        (inr_mem_kuranishiZeroSet_sumKuranishi _ _ _).2 x₂.property⟩, hx₂,
        by rw [sumFootprintMap_inr]; exact congrArg Sum.inr hy₂⟩

@[simp]
theorem baseHomeomorph_sum_inl
    (x : {_x : T₁ (∅ : Finset (A₁ ⊕ A₂)).toLeft // (∅ : Finset (A₁ ⊕ A₂)).toRight = ∅}) :
    (𝒜₁.sum 𝒜₂).baseHomeomorph (.inl x) = .inl (𝒜₁.baseHomeomorph x.val) :=
  (rfl)

@[simp]
theorem baseHomeomorph_sum_inr
    (y : {_y : T₂ (∅ : Finset (A₁ ⊕ A₂)).toRight // (∅ : Finset (A₁ ⊕ A₂)).toLeft = ∅}) :
    (𝒜₁.sum 𝒜₂).baseHomeomorph (.inr y) = .inr (𝒜₂.baseHomeomorph y.val) :=
  (rfl)

@[simp]
theorem baseHomeomorph_sum_symm_inl (x : X₁) :
    (𝒜₁.sum 𝒜₂).baseHomeomorph.symm (.inl x) = .inl ⟨𝒜₁.baseHomeomorph.symm x, rfl⟩ :=
  (rfl)

@[simp]
theorem baseHomeomorph_sum_symm_inr (y : X₂) :
    (𝒜₁.sum 𝒜₂).baseHomeomorph.symm (.inr y) = .inr ⟨𝒜₂.baseHomeomorph.symm y, rfl⟩ :=
  (rfl)

@[simp]
theorem kuranishi_sum : (𝒜₁.sum 𝒜₂).kuranishi = sumKuranishi 𝒜₁.kuranishi 𝒜₂.kuranishi :=
  (rfl)

/-- A point of the first summand lies in the zero set `Z_IJ` of the disjoint union exactly when it
lies in the zero set `Z₁_(I₁J₁)` of the first atlas. -/
theorem inl_mem_kuranishiZeroSet_sum {I J : Finset (A₁ ⊕ A₂)}
    (x : {_x : T₁ J.toLeft // J.toRight = ∅}) :
    .inl x ∈ kuranishiZeroSet (𝒜₁.sum 𝒜₂).kuranishi I J ↔
      x.val ∈ kuranishiZeroSet 𝒜₁.kuranishi I.toLeft J.toLeft := by
  rw [kuranishi_sum]
  exact inl_mem_kuranishiZeroSet_sumKuranishi _ _ x

/-- A point of the second summand lies in the zero set `Z_IJ` of the disjoint union exactly when
it lies in the zero set `Z₂_(I₂J₂)` of the second atlas. -/
theorem inr_mem_kuranishiZeroSet_sum {I J : Finset (A₁ ⊕ A₂)}
    (y : {_y : T₂ J.toRight // J.toLeft = ∅}) :
    .inr y ∈ kuranishiZeroSet (𝒜₁.sum 𝒜₂).kuranishi I J ↔
      y.val ∈ kuranishiZeroSet 𝒜₂.kuranishi I.toRight J.toRight := by
  rw [kuranishi_sum]
  exact inr_mem_kuranishiZeroSet_sumKuranishi _ _ y

/-- A point of the first summand of `X_I` is regular for the disjoint union exactly when it is
regular for the first atlas. -/
@[simp]
theorem inl_mem_regLocus_sum {I : Finset (A₁ ⊕ A₂)} (x : {_x : T₁ I.toLeft // I.toRight = ∅}) :
    .inl x ∈ (𝒜₁.sum 𝒜₂).regLocus I ↔ x.val ∈ 𝒜₁.regLocus I.toLeft :=
  Iff.rfl

/-- A point of the second summand of `X_I` is regular for the disjoint union exactly when it is
regular for the second atlas. -/
@[simp]
theorem inr_mem_regLocus_sum {I : Finset (A₁ ⊕ A₂)} (y : {_y : T₂ I.toRight // I.toLeft = ∅}) :
    .inr y ∈ (𝒜₁.sum 𝒜₂).regLocus I ↔ y.val ∈ 𝒜₂.regLocus I.toRight :=
  Iff.rfl

/-- On the first summand, the footprint map `ψ_IJ` of the disjoint union is `ψ₁_(I₁J₁)`. -/
@[simp]
theorem footprintMap_sum_inl {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x : {_x : T₁ J.toLeft // J.toRight = ∅})
    (hx : .inl x ∈ kuranishiZeroSet (𝒜₁.sum 𝒜₂).kuranishi I J) :
    (𝒜₁.sum 𝒜₂).footprintMap h ⟨.inl x, hx⟩ =
      .inl ⟨𝒜₁.footprintMap (toLeft_subset_toLeft h)
          ⟨x.val, (𝒜₁.inl_mem_kuranishiZeroSet_sum 𝒜₂ x).1 hx⟩,
        subset_empty.1 (x.property ▸ toRight_subset_toRight h)⟩ :=
  sumFootprintMap_inl 𝒜₁ 𝒜₂ h x hx

/-- On the second summand, the footprint map `ψ_IJ` of the disjoint union is `ψ₂_(I₂J₂)`. -/
@[simp]
theorem footprintMap_sum_inr {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (y : {_y : T₂ J.toRight // J.toLeft = ∅})
    (hy : .inr y ∈ kuranishiZeroSet (𝒜₁.sum 𝒜₂).kuranishi I J) :
    (𝒜₁.sum 𝒜₂).footprintMap h ⟨.inr y, hy⟩ =
      .inr ⟨𝒜₂.footprintMap (toRight_subset_toRight h)
          ⟨y.val, (𝒜₁.inr_mem_kuranishiZeroSet_sum 𝒜₂ y).1 hy⟩,
        subset_empty.1 (y.property ▸ toLeft_subset_toLeft h)⟩ :=
  sumFootprintMap_inr 𝒜₁ 𝒜₂ h y hy

/-- A point of the first summand of `X_I` lies in the image `U_IJ` of the footprint map of the
disjoint union exactly when `J` has no right indices and the point lies in `U₁_(I₁J₁)`. -/
@[simp high]
theorem inl_mem_range_footprintMap_sum {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (x : {_x : T₁ I.toLeft // I.toRight = ∅}) :
    .inl x ∈ range ((𝒜₁.sum 𝒜₂).footprintMap h) ↔
      J.toRight = ∅ ∧ x.val ∈ range (𝒜₁.footprintMap (toLeft_subset_toLeft h)) :=
  inl_mem_range_sumFootprintMap 𝒜₁ 𝒜₂ h x

/-- A point of the second summand of `X_I` lies in the image `U_IJ` of the footprint map of the
disjoint union exactly when `J` has no left indices and the point lies in `U₂_(I₂J₂)`. -/
@[simp high]
theorem inr_mem_range_footprintMap_sum {I J : Finset (A₁ ⊕ A₂)} (h : I ⊆ J)
    (y : {_y : T₂ I.toRight // I.toLeft = ∅}) :
    .inr y ∈ range ((𝒜₁.sum 𝒜₂).footprintMap h) ↔
      J.toLeft = ∅ ∧ y.val ∈ range (𝒜₂.footprintMap (toRight_subset_toRight h)) :=
  inr_mem_range_sumFootprintMap 𝒜₁ 𝒜₂ h y

/-- The regular footprint `V_I` of the disjoint union meets `X₁` in the regular footprint
`V₁_(I₁)` of the first atlas when `I` has no right indices, and not at all otherwise. -/
@[simp high]
theorem inl_mem_footprint_sum {I : Finset (A₁ ⊕ A₂)} {y : X₁} :
    .inl y ∈ (𝒜₁.sum 𝒜₂).footprint I ↔ I.toRight = ∅ ∧ y ∈ 𝒜₁.footprint I.toLeft := by
  simp only [mem_footprint]
  constructor
  · rintro ⟨⟨x | x, hx⟩, hreg, hxy⟩
    · rw [footprintMap_sum_inl, baseHomeomorph_sum_inl, Sum.inl.injEq] at hxy
      exact ⟨x.property, _, (𝒜₁.inl_mem_regLocus_sum 𝒜₂ x).1 hreg, hxy⟩
    · rw [footprintMap_sum_inr, baseHomeomorph_sum_inr] at hxy
      exact (Sum.inr_ne_inl hxy).elim
  · rintro ⟨hI, x, hreg, hxy⟩
    exact ⟨⟨.inl ⟨x.val, hI⟩, (𝒜₁.inl_mem_kuranishiZeroSet_sum 𝒜₂ _).2 x.property⟩,
      (𝒜₁.inl_mem_regLocus_sum 𝒜₂ _).2 hreg, by
        rw [footprintMap_sum_inl, baseHomeomorph_sum_inl]
        exact congrArg Sum.inl hxy⟩

/-- The regular footprint `V_I` of the disjoint union meets `X₂` in the regular footprint
`V₂_(I₂)` of the second atlas when `I` has no left indices, and not at all otherwise. -/
@[simp high]
theorem inr_mem_footprint_sum {I : Finset (A₁ ⊕ A₂)} {y : X₂} :
    .inr y ∈ (𝒜₁.sum 𝒜₂).footprint I ↔ I.toLeft = ∅ ∧ y ∈ 𝒜₂.footprint I.toRight := by
  simp only [mem_footprint]
  constructor
  · rintro ⟨⟨x | x, hx⟩, hreg, hxy⟩
    · rw [footprintMap_sum_inl, baseHomeomorph_sum_inl] at hxy
      exact (Sum.inl_ne_inr hxy).elim
    · rw [footprintMap_sum_inr, baseHomeomorph_sum_inr, Sum.inr.injEq] at hxy
      exact ⟨x.property, _, (𝒜₁.inr_mem_regLocus_sum 𝒜₂ x).1 hreg, hxy⟩
  · rintro ⟨hI, x, hreg, hxy⟩
    exact ⟨⟨.inr ⟨x.val, hI⟩, (𝒜₁.inr_mem_kuranishiZeroSet_sum 𝒜₂ _).2 x.property⟩,
      (𝒜₁.inr_mem_regLocus_sum 𝒜₂ _).2 hreg, by
        rw [footprintMap_sum_inr, baseHomeomorph_sum_inr]
        exact congrArg Sum.inr hxy⟩

end Core

/-! ### Charts of a disjoint union -/

omit [∀ a, NormedSpace ℝ (E₁ a)] [∀ a, FiniteDimensional ℝ (E₁ a)]
  [∀ I, T2Space (T₁ I)] [∀ b, NormedSpace ℝ (E₂ b)] [∀ b, FiniteDimensional ℝ (E₂ b)]
  [∀ I, T2Space (T₂ I)] in
/-- **Charts of a disjoint union on the first summand.** If `J` has no right indices, a chart `e₁`
of `X₁_(J₁)` with values in `M × E₁_(J₁ \ I₁)`, whose second coordinate is the extra obstruction
of the first atlas, is a chart of the thickening `X_J` of the disjoint union with values in
`M × E_(J \ I)`, whose second coordinate is the extra obstruction of the disjoint union: as `J`
has no right indices, neither has `J \ I`, and `E_(J \ I)` is `E₁_(J₁ \ I₁)`. Its source is the
copy of `e₁.source` in the first summand, and its first coordinate is that of `e₁`. -/
theorem exists_openPartialHomeomorph_sum_inl {I J : Finset (A₁ ⊕ A₂)} (hJ : J.toRight = ∅)
    {s₁ : ∀ (J : Finset A₁) (a : J), T₁ J → E₁ a} {s₂ : ∀ (J : Finset A₂) (b : J), T₂ J → E₂ b}
    {M : Type*} [TopologicalSpace M] [Nonempty M]
    (e₁ : OpenPartialHomeomorph (T₁ J.toLeft) (M × ∀ a : ↥(J.toLeft \ I.toLeft), E₁ a))
    (he₁ : ∀ y ∈ e₁.source, (e₁ y).2 = kuranishiSdiff s₁ I.toLeft J.toLeft y) :
    ∃ e : OpenPartialHomeomorph (SumThickening T₁ T₂ J) (M × ∀ α : ↥(J \ I), Sum.elim E₁ E₂ α),
      e.source = (fun y ↦ .inl ⟨y, hJ⟩) '' e₁.source ∧ (∀ y, (e (.inl y)).1 = (e₁ y.val).1) ∧
        ∀ y ∈ e.source, (e y).2 = kuranishiSdiff (sumKuranishi s₁ s₂) I J y := by
  -- `J \ I` has no right indices, so `E_(J \ I)` is `E₁_(J₁ \ I₁)` times a point.
  have hr (b : A₂) : .inr b ∈ J \ I ↔ b ∈ (∅ : Finset A₂) :=
    iff_of_false (fun hb ↦ notMem_empty b (hJ ▸ mem_toRight.2 (mem_sdiff.1 hb).1))
      (notMem_empty b)
  let G : (∀ a : ↥(J.toLeft \ I.toLeft), E₁ a) ≃ₜ ∀ α : ↥(J \ I), Sum.elim E₁ E₂ α :=
    (Homeomorph.prodUnique _ (∀ b : ↥(∅ : Finset A₂), E₂ b)).symm.trans
      (Homeomorph.piFinsetSum (Sum.elim E₁ E₂) (J \ I) (J.toLeft \ I.toLeft) ∅ (by simp) hr).symm
  -- `G` glues a family on `J₁ \ I₁` with the empty family on the right indices. This is stated
  -- with the pair typed as the domain of `Homeomorph.piFinsetSum`, which mentions
  -- `Sum.elim E₁ E₂ (.inl a)` where `G` mentions `E₁ a`, so that its apply lemmas rewrite.
  have hG (v : ∀ a : ↥(J.toLeft \ I.toLeft), E₁ a) : G v =
      (Homeomorph.piFinsetSum (Sum.elim E₁ E₂) (J \ I) (J.toLeft \ I.toLeft) ∅ (by simp) hr).symm
        ((v, default) : (∀ a : ↥(J.toLeft \ I.toLeft), Sum.elim E₁ E₂ (.inl a)) ×
          ∀ b : ↥(∅ : Finset A₂), Sum.elim E₁ E₂ (.inr b)) :=
    (rfl)
  -- The first summand of `X_J` is a copy of `X₁_(J₁)`.
  have hι := isOpenEmbedding_sumThickening_inl (T₁ := T₁) (T₂ := T₂) hJ
  refine ⟨(e₁.transHomeomorph ((Homeomorph.refl M).prodCongr G)).lift_openEmbedding hι, rfl,
    fun y ↦ ?_, ?_⟩
  · rw [← Subtype.coe_eta y hJ, OpenPartialHomeomorph.lift_openEmbedding_apply]
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.coe_prodCongr, Prod.map_fst, Homeomorph.refl_apply, id_eq]
  · rintro _ ⟨y, hy, rfl⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    refine funext fun ⟨α, hα⟩ ↦ ?_
    cases α with
    | inl a =>
      simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
        Homeomorph.coe_prodCongr, Prod.map_snd, he₁ y hy]
      rw [hG, Homeomorph.coe_piFinsetSum_symm, Equiv.piFinsetSum_symm_apply_inl]
      simp only [kuranishiSdiff_apply, sumKuranishi_inl_inl]
      -- Both sides are `s₁ J₁ ⟨a, _⟩ y`, with different proofs of `a ∈ J₁`.
      rfl
    | inr b => exact ((hr b).1 hα |> notMem_empty b).elim

omit [∀ a, NormedSpace ℝ (E₁ a)] [∀ a, FiniteDimensional ℝ (E₁ a)]
  [∀ I, T2Space (T₁ I)] [∀ b, NormedSpace ℝ (E₂ b)] [∀ b, FiniteDimensional ℝ (E₂ b)]
  [∀ I, T2Space (T₂ I)] in
/-- **Charts of a disjoint union on the second summand.** If `J` has no left indices, a chart `e₂`
of `X₂_(J₂)` with values in `M × E₂_(J₂ \ I₂)`, whose second coordinate is the extra obstruction
of the second atlas, is a chart of the thickening `X_J` of the disjoint union with values in
`M × E_(J \ I)`, whose second coordinate is the extra obstruction of the disjoint union. Its source
is the copy of `e₂.source` in the second summand, and its first coordinate is that of `e₂`. -/
theorem exists_openPartialHomeomorph_sum_inr {I J : Finset (A₁ ⊕ A₂)} (hJ : J.toLeft = ∅)
    {s₁ : ∀ (J : Finset A₁) (a : J), T₁ J → E₁ a} {s₂ : ∀ (J : Finset A₂) (b : J), T₂ J → E₂ b}
    {M : Type*} [TopologicalSpace M] [Nonempty M]
    (e₂ : OpenPartialHomeomorph (T₂ J.toRight) (M × ∀ b : ↥(J.toRight \ I.toRight), E₂ b))
    (he₂ : ∀ y ∈ e₂.source, (e₂ y).2 = kuranishiSdiff s₂ I.toRight J.toRight y) :
    ∃ e : OpenPartialHomeomorph (SumThickening T₁ T₂ J) (M × ∀ α : ↥(J \ I), Sum.elim E₁ E₂ α),
      e.source = (fun y ↦ .inr ⟨y, hJ⟩) '' e₂.source ∧ (∀ y, (e (.inr y)).1 = (e₂ y.val).1) ∧
        ∀ y ∈ e.source, (e y).2 = kuranishiSdiff (sumKuranishi s₁ s₂) I J y := by
  -- `J \ I` has no left indices, so `E_(J \ I)` is a point times `E₂_(J₂ \ I₂)`.
  have hl (a : A₁) : .inl a ∈ J \ I ↔ a ∈ (∅ : Finset A₁) :=
    iff_of_false (fun ha ↦ notMem_empty a (hJ ▸ mem_toLeft.2 (mem_sdiff.1 ha).1))
      (notMem_empty a)
  let G : (∀ b : ↥(J.toRight \ I.toRight), E₂ b) ≃ₜ ∀ α : ↥(J \ I), Sum.elim E₁ E₂ α :=
    (Homeomorph.uniqueProd (∀ a : ↥(∅ : Finset A₁), E₁ a) _).symm.trans
      (Homeomorph.piFinsetSum (Sum.elim E₁ E₂) (J \ I) ∅ (J.toRight \ I.toRight) hl (by simp)).symm
  -- As for `TauCeti.ImplicitAtlas.exists_openPartialHomeomorph_sum_inl`, the pair is typed as the
  -- domain of `Homeomorph.piFinsetSum` so that its apply lemmas rewrite.
  have hG (v : ∀ b : ↥(J.toRight \ I.toRight), E₂ b) : G v =
      (Homeomorph.piFinsetSum (Sum.elim E₁ E₂) (J \ I) ∅ (J.toRight \ I.toRight) hl (by simp)).symm
        ((default, v) : (∀ a : ↥(∅ : Finset A₁), Sum.elim E₁ E₂ (.inl a)) ×
          ∀ b : ↥(J.toRight \ I.toRight), Sum.elim E₁ E₂ (.inr b)) :=
    (rfl)
  -- The second summand of `X_J` is a copy of `X₂_(J₂)`.
  have hι := isOpenEmbedding_sumThickening_inr (T₁ := T₁) (T₂ := T₂) hJ
  refine ⟨(e₂.transHomeomorph ((Homeomorph.refl M).prodCongr G)).lift_openEmbedding hι, rfl,
    fun y ↦ ?_, ?_⟩
  · rw [← Subtype.coe_eta y hJ, OpenPartialHomeomorph.lift_openEmbedding_apply]
    simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
      Homeomorph.coe_prodCongr, Prod.map_fst, Homeomorph.refl_apply, id_eq]
  · rintro _ ⟨y, hy, rfl⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_apply]
    refine funext fun ⟨α, hα⟩ ↦ ?_
    cases α with
    | inl a => exact ((hl a).1 hα |> notMem_empty a).elim
    | inr b =>
      simp only [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply,
        Homeomorph.coe_prodCongr, Prod.map_snd, he₂ y hy]
      rw [hG, Homeomorph.coe_piFinsetSum_symm, Equiv.piFinsetSum_symm_apply_inr]
      simp only [kuranishiSdiff_apply, sumKuranishi_inr_inr]
      -- Both sides are `s₂ J₂ ⟨b, _⟩ y`, with different proofs of `b ∈ J₂`.
      rfl

/-! ### The disjoint union atlas -/

variable {d : ℤ}

/-- The **disjoint union** of implicit atlases `𝒜₁` on `X₁`, indexed by `A₁`, and `𝒜₂` on `X₂`,
indexed by `A₂`, both of virtual dimension `d`: an implicit atlas of virtual dimension `d` on
`X₁ ⊕ X₂`, indexed by `A₁ ⊕ A₂` (Pardon, Lemma 5.2.3). Its data and all axioms but the local
product models are `TauCeti.ImplicitAtlas.Core.sum`; its local product models are those of `𝒜₁`
on the first summand and those of `𝒜₂` on the second. -/
noncomputable def sum (𝒜₁ : ImplicitAtlas Γ₁ E₁ ρ₁ T₁ act₁ X₁ d)
    (𝒜₂ : ImplicitAtlas Γ₂ E₂ ρ₂ T₂ act₂ X₂ d) :
    ImplicitAtlas (Sum.elim Γ₁ Γ₂) (Sum.elim E₁ E₂) (sumElimRep ρ₁ ρ₂) (SumThickening T₁ T₂)
      (sumAct act₁ act₂) (X₁ ⊕ X₂) d where
  toCore := 𝒜₁.toCore.sum 𝒜₂.toCore
  exists_openPartialHomeomorph I J h x hx := by
    obtain ⟨x | x, hx'⟩ := x
    · rw [Core.footprintMap_sum_inl, Core.inl_mem_regLocus_sum] at hx
      obtain ⟨n, hn, e₁, hxe₁, he₁⟩ :=
        𝒜₁.exists_openPartialHomeomorph (toLeft_subset_toLeft h) ⟨x.val, _⟩ hx
      obtain ⟨e, hes, -, he⟩ := exists_openPartialHomeomorph_sum_inl x.property
        (s₂ := 𝒜₂.kuranishi) e₁ he₁
      -- `I` has no right indices, since `J` has none.
      have hI : I.toRight = ∅ := subset_empty.1 (x.property ▸ toRight_subset_toRight h)
      refine ⟨n, ?_, e, hes ▸ ⟨x.val, hxe₁, rfl⟩, he⟩
      rw [sum_finrank_sumElim, hI, hn, Finset.sum_empty, add_zero]
    · rw [Core.footprintMap_sum_inr, Core.inr_mem_regLocus_sum] at hx
      obtain ⟨n, hn, e₂, hxe₂, he₂⟩ :=
        𝒜₂.exists_openPartialHomeomorph (toRight_subset_toRight h) ⟨x.val, _⟩ hx
      obtain ⟨e, hes, -, he⟩ := exists_openPartialHomeomorph_sum_inr x.property
        (s₁ := 𝒜₁.kuranishi) e₂ he₂
      -- `I` has no left indices, since `J` has none.
      have hI : I.toLeft = ∅ := subset_empty.1 (x.property ▸ toLeft_subset_toLeft h)
      refine ⟨n, ?_, e, hes ▸ ⟨x.val, hxe₂, rfl⟩, he⟩
      rw [sum_finrank_sumElim, hI, hn, Finset.sum_empty, zero_add]

@[simp]
theorem toCore_sum (𝒜₁ : ImplicitAtlas Γ₁ E₁ ρ₁ T₁ act₁ X₁ d)
    (𝒜₂ : ImplicitAtlas Γ₂ E₂ ρ₂ T₂ act₂ X₂ d) :
    (𝒜₁.sum 𝒜₂).toCore = 𝒜₁.toCore.sum 𝒜₂.toCore :=
  (rfl)

end TauCeti.ImplicitAtlas
