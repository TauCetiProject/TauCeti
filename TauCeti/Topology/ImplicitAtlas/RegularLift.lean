/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.Basic
public import Mathlib.Topology.Sets.Opens
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# Regular lifts of points to the thickenings of an implicit atlas

Let `𝒜` be an implicit atlas on `X`, with or without boundary. A **regular lift** of a point `y` of
`X` (`TauCeti.ImplicitAtlas.Core.RegularLift`) is a finite set `I` of indices and a zero `x` of
`s_I` in the regular locus of `X_I` whose image in `X` is `y`. Every point has one, and any two are
dominated by a third, with a larger set of indices
(`TauCeti.ImplicitAtlas.Core.RegularLift.exists_idx_subset`).

The regular lifts to one thickening `X_I` of the points of an open subset `U` of `X` form an open
subset of the zero set of `s_I` (`TauCeti.ImplicitAtlas.Core.regularZerosOver`), whose map to `U` is
continuous and open (`TauCeti.ImplicitAtlas.Core.regularZerosOver.continuous_base`,
`TauCeti.ImplicitAtlas.Core.regularZerosOver.isOpenMap_base`).

These notions use only `TauCeti.ImplicitAtlas.Core`, the axioms shared by atlases with and without
boundary. In an atlas without boundary, of virtual dimension `d`, the expected dimension
`d + dim E_I` of a thickening containing a regular lift is a natural number, and these numbers
differ by `dim E_(J ∖ I)` for lifts with index sets `I ⊆ J`
(`TauCeti.ImplicitAtlas.Core.RegularLift.finrank_add_toNat`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases).
-/

public section

open Module Set TopologicalSpace Topology

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X]

/-- A **regular lift** of a point `y` of `X`: a finite set `idx` of indices and a zero of `s_idx` in
the regular locus of the thickening `X_idx`, whose image in `X` under the footprint map is `y`. -/
structure RegularLift (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (y : X) where
  /-- The set of indices of the thickening containing the lift. -/
  idx : Finset A
  /-- The lift, as a zero of the Kuranishi map of its thickening. -/
  pt : kuranishiZeroSet 𝒜.kuranishi ∅ idx
  /-- The lift lies in the regular locus. -/
  mem_regLocus : pt.val ∈ 𝒜.regLocus idx
  /-- The lift lies over `y`. -/
  baseHomeomorph_footprintMap : 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset idx) pt) = y

namespace RegularLift

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {y : X}

/-- Two regular lifts of `y` have the same image under the footprint maps. -/
theorem footprintMap_eq (p q : 𝒜.RegularLift y) :
    𝒜.footprintMap (Finset.empty_subset p.idx) p.pt =
      𝒜.footprintMap (Finset.empty_subset q.idx) q.pt :=
  𝒜.baseHomeomorph.injective
    (p.baseHomeomorph_footprintMap.trans q.baseHomeomorph_footprintMap.symm)

instance : Nonempty (𝒜.RegularLift y) :=
  let ⟨I, x, hx, hxy⟩ := 𝒜.exists_footprintMap_eq y
  ⟨⟨I, x, hx, hxy⟩⟩

/-- **Regular lifts are directed.** Two regular lifts of `y` have a common refinement: a regular
lift whose set of indices contains both of theirs. -/
theorem exists_idx_subset (p q : 𝒜.RegularLift y) :
    ∃ r : 𝒜.RegularLift y, p.idx ⊆ r.idx ∧ q.idx ⊆ r.idx := by
  obtain ⟨x, hx, hxy⟩ := 𝒜.mem_footprint.1 (𝒜.footprint_inter_footprint_subset_footprint_union
    p.idx q.idx ⟨𝒜.mem_footprint.2 ⟨p.pt, p.mem_regLocus, p.baseHomeomorph_footprintMap⟩,
      𝒜.mem_footprint.2 ⟨q.pt, q.mem_regLocus, q.baseHomeomorph_footprintMap⟩⟩)
  exact ⟨⟨_, x, hx, hxy⟩, Finset.subset_union_left, Finset.subset_union_right⟩

end RegularLift

/-! ### Regular zeros over an open set -/

/-- The points of `X_I` lying over an open subset `U` of `X`: the zeros of `s_I` in the regular
locus of `X_I` whose image in `X` lies in `U`. -/
def regularZerosOver (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (I : Finset A) (U : Opens X) :
    Set (kuranishiZeroSet 𝒜.kuranishi ∅ I) :=
  {z | z.val ∈ 𝒜.regLocus I ∧ 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) z) ∈ U}

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {I : Finset A} {U V : Opens X}

/-- Membership in `TauCeti.ImplicitAtlas.Core.regularZerosOver`. -/
theorem mem_regularZerosOver {z : kuranishiZeroSet 𝒜.kuranishi ∅ I} :
    z ∈ 𝒜.regularZerosOver I U ↔ z.val ∈ 𝒜.regLocus I ∧
      𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) z) ∈ U := Iff.rfl

/-- The regular zeros over `U` are open in `Z_∅I`. -/
theorem isOpen_regularZerosOver : IsOpen (𝒜.regularZerosOver I U) :=
  ((𝒜.isOpen_regLocus I).preimage continuous_subtypeVal).inter
    (U.isOpen.preimage (𝒜.baseHomeomorph.continuous.comp
      (𝒜.continuous_footprintMap (Finset.empty_subset I))))

/-- The regular zeros over a smaller open set are regular zeros over the larger one. -/
@[gcongr]
theorem regularZerosOver_mono (h : V ≤ U) :
    𝒜.regularZerosOver I V ⊆ 𝒜.regularZerosOver I U := fun _ hz ↦ ⟨hz.1, h hz.2⟩

/-- The image in `U` of a regular zero over `U`. -/
abbrev regularZerosOver.base (z : 𝒜.regularZerosOver I U) : U :=
  ⟨𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) z),
    (mem_regularZerosOver.1 z.property).2⟩

/-- The map from the regular zeros over `U` to `U` is open. -/
theorem regularZerosOver.isOpenMap_base :
    IsOpenMap (regularZerosOver.base (𝒜 := 𝒜) (I := I) (U := U)) :=
  (𝒜.baseHomeomorph.isOpenMap.comp ((𝒜.isOpenMap_footprintMap (Finset.empty_subset I)).comp
    isOpen_regularZerosOver.isOpenMap_subtypeVal)).subtype_mk _

/-- The map from the regular zeros over `U` to `U` is continuous. -/
theorem regularZerosOver.continuous_base :
    Continuous (regularZerosOver.base (𝒜 := 𝒜) (I := I) (U := U)) :=
  (𝒜.baseHomeomorph.continuous.comp ((𝒜.continuous_footprintMap (Finset.empty_subset I)).comp
    continuous_subtypeVal)).subtype_mk _

/-- A regular zero over `U`, as a regular lift of its image. -/
abbrev regularZerosOver.lift (z : 𝒜.regularZerosOver I U) :
    𝒜.RegularLift (regularZerosOver.base z).val where
  idx := I
  pt := z
  mem_regLocus := (mem_regularZerosOver.1 z.property).1
  baseHomeomorph_footprintMap := rfl

/-- A regular lift of a point of `U`, as a regular zero over `U`. -/
abbrev RegularLift.toZerosOver {y : X} (p : 𝒜.RegularLift y) (hy : y ∈ U) :
    𝒜.regularZerosOver p.idx U :=
  ⟨p.pt, mem_regularZerosOver.2 ⟨p.mem_regLocus, p.baseHomeomorph_footprintMap.symm ▸ hy⟩⟩

/-! ### Expected dimensions -/

namespace RegularLift

variable {d : ℤ} {𝒜 : ImplicitAtlas Γ E ρ T act X d} {y : X}

/-- The expected dimension `d + dim E_I` of a thickening `X_I` containing a regular lift is a
natural number. -/
theorem natCast_toNat (p : 𝒜.RegularLift y) :
    ((d + ∑ α ∈ p.idx, (finrank ℝ (E α) : ℤ)).toNat : ℤ) =
      d + ∑ α ∈ p.idx, (finrank ℝ (E α) : ℤ) :=
  Int.toNat_of_nonneg (𝒜.nonneg_of_mem_regLocus p.mem_regLocus)

/-- For regular lifts `p` and `q` with index sets `I ⊆ J`, the expected dimensions of the
thickenings satisfy `dim E_(J ∖ I) + (d + dim E_I) = d + dim E_J`. -/
theorem finrank_add_toNat {p q : 𝒜.RegularLift y} (h : p.idx ⊆ q.idx) :
    finrank ℝ ((α : ↥(q.idx \ p.idx)) → E α) +
        (d + ∑ α ∈ p.idx, (finrank ℝ (E α) : ℤ)).toNat =
      (d + ∑ α ∈ q.idx, (finrank ℝ (E α) : ℤ)).toNat := by
  have hdim := congrArg (Nat.cast : ℕ → ℤ)
    (Module.finrank_pi_sdiff_add_sum_finrank (R := ℝ) (M := E) h)
  have hp := p.natCast_toNat
  have hq := q.natCast_toNat
  push_cast at hdim
  lia

end RegularLift

end TauCeti.ImplicitAtlas.Core
