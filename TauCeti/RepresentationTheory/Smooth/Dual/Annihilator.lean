/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Annihilators in the smooth dual, and the smooth dual of an irreducible representation

Let `V` be a representation of a topological group `G`, with smooth dual `V^∨`. A
subrepresentation `S` of `V` has an annihilator in `V^∨`, the smooth linear forms vanishing on `S`,
and a subrepresentation `T` of `V^∨` has a coannihilator in `V`, the vectors on which all forms in
`T` vanish. These form an antitone Galois connection.

Let the coefficients be a field `k`, and suppose that the compact open subgroups of `G` of
pro-order invertible in `k` form a neighbourhood basis of `1`, as for `k = ℂ` and `G` locally
profinite. If `V` is smooth, then `S` is the coannihilator of its annihilator, because the smooth
dual of `V ⧸ S` separates points. If `V` is admissible, then `T` is also the annihilator of its
coannihilator, because every smooth linear form on `V^∨` is evaluation at a vector of `V`. So
the subrepresentations of `V` and of `V^∨` correspond, with inclusions reversed, and `V^∨` is
irreducible exactly when `V` is.

## Main definitions

* `Subrepresentation.smoothDualAnnihilator`: the smooth linear forms vanishing on a
  subrepresentation of `V`.
* `Subrepresentation.smoothDualCoannihilator`: the vectors on which a subrepresentation of `V^∨`
  vanishes.
* `Representation.IsAdmissible.smoothDualAnnihilatorOrderIso`: for admissible `V`, the inclusion
  reversing bijection between the subrepresentations of `V` and those of `V^∨`.

## Main results

* `Representation.IsAdmissible.smoothDual`, `Representation.isAdmissible_smoothDual_iff`: a smooth
  representation is admissible exactly when its smooth dual is.
* `Representation.IsAdmissible.isIrreducible_smoothDual_iff`,
  `Representation.IsIrreducible.smoothDual`: the smooth dual of an admissible representation is
  irreducible exactly when the representation is.

The isomorphism `V ≅ V^∨∨` for admissible `V` is
`Representation.smoothDualEval_bijective_iff_isAdmissible`, and the simplicity of `V^K` over the
Hecke algebra of level `K` is `TauCeti.HeckeAlgebraLevel.isSimpleModule_invariants`.

## References

* J. Bernstein, *Representations of p-adic groups*, Chapter I, §2.2, Propositions 6–7.
* C. J. Bushnell and G. Henniart, *The local Langlands conjecture for GL(2)*, §§2.8–2.10.
-/

public section

open Module Representation

namespace Subrepresentation

section Basic

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module A V] {ρ : Representation A G V}

/-- The *annihilator* of a subrepresentation `S` of `V` in the smooth dual `V^∨`: the smooth linear
forms vanishing on `S`. -/
def smoothDualAnnihilator (S : Subrepresentation ρ) : Subrepresentation ρ.smoothDual where
  toSubmodule := S.dualAnnihilator.toSubmodule.comap ρ.dual.smoothVectors.toSubmodule.subtype
  apply_mem_toSubmodule g _ hl := S.dualAnnihilator.apply_mem_toSubmodule g hl

/-- A smooth linear form lies in the annihilator of `S` exactly when it vanishes on `S`. -/
@[simp]
theorem mem_smoothDualAnnihilator {S : Subrepresentation ρ}
    {l : ρ.dual.smoothVectors.toSubmodule} :
    l ∈ S.smoothDualAnnihilator ↔ ∀ v ∈ S, (l : Dual A V) v = 0 :=
  mem_dualAnnihilator

/-- The *coannihilator* of a subrepresentation `T` of the smooth dual `V^∨`: the vectors of `V` on
which all linear forms in `T` vanish. -/
def smoothDualCoannihilator (T : Subrepresentation ρ.smoothDual) : Subrepresentation ρ where
  toSubmodule := (T.toSubmodule.map ρ.dual.smoothVectors.toSubmodule.subtype).dualCoannihilator
  apply_mem_toSubmodule g v hv := by
    simp only [Submodule.mem_dualCoannihilator, Submodule.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, Submodule.subtype_apply] at hv ⊢
    intro l hl
    simpa [Module.Dual.transpose_apply] using hv _ (T.apply_mem_toSubmodule g⁻¹ hl)

/-- A vector lies in the coannihilator of `T` exactly when all linear forms in `T` vanish on it. -/
@[simp]
theorem mem_smoothDualCoannihilator {T : Subrepresentation ρ.smoothDual} {v : V} :
    v ∈ T.smoothDualCoannihilator ↔ ∀ l ∈ T, (l : Dual A V) v = 0 := by
  rw [← mem_toSubmodule, smoothDualCoannihilator, Submodule.mem_dualCoannihilator]
  simp

/-- Annihilators in `V^∨` and coannihilators in `V` form an antitone Galois connection. -/
theorem le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator {S : Subrepresentation ρ}
    {T : Subrepresentation ρ.smoothDual} :
    S ≤ T.smoothDualCoannihilator ↔ T ≤ S.smoothDualAnnihilator := by
  simp only [IsMemLE.le_iff_mem_imp_mem, mem_smoothDualCoannihilator, mem_smoothDualAnnihilator]
  exact ⟨fun h l hl v hv ↦ h hv l hl, fun h v hv l hl ↦ h hl v hv⟩

/-- A larger subrepresentation has a smaller annihilator in the smooth dual. -/
theorem smoothDualAnnihilator_anti {S S' : Subrepresentation ρ} (h : S ≤ S') :
    S'.smoothDualAnnihilator ≤ S.smoothDualAnnihilator := fun _ hl ↦
  mem_smoothDualAnnihilator.2 fun v hv ↦ mem_smoothDualAnnihilator.1 hl v (h hv)

/-- A larger subrepresentation of the smooth dual has a smaller coannihilator. -/
theorem smoothDualCoannihilator_anti {T T' : Subrepresentation ρ.smoothDual} (h : T ≤ T') :
    T'.smoothDualCoannihilator ≤ T.smoothDualCoannihilator := fun _ hv ↦
  mem_smoothDualCoannihilator.2 fun l hl ↦ mem_smoothDualCoannihilator.1 hv l (h hl)

/-- Every smooth linear form vanishes on the zero subrepresentation. -/
@[simp]
theorem smoothDualAnnihilator_bot : (⊥ : Subrepresentation ρ).smoothDualAnnihilator = ⊤ :=
  top_le_iff.1 <| le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator.1 bot_le

/-- Only the zero form vanishes on the whole representation. -/
@[simp]
theorem smoothDualAnnihilator_top : (⊤ : Subrepresentation ρ).smoothDualAnnihilator = ⊥ :=
  eq_bot_iff.2 fun _ hl ↦ mem_bot.2 <| Subtype.ext <| LinearMap.ext fun v ↦
    mem_smoothDualAnnihilator.1 hl v mem_top

/-- Every vector is annihilated by the zero form. -/
@[simp]
theorem smoothDualCoannihilator_bot :
    (⊥ : Subrepresentation ρ.smoothDual).smoothDualCoannihilator = ⊤ :=
  top_le_iff.1 <| le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator.2 bot_le

end Basic

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- **A subrepresentation of a smooth representation is the coannihilator of its annihilator in the
smooth dual**, over a field and if the compact open subgroups of invertible pro-order form a
neighbourhood basis of `1`: the smooth dual of the quotient separates points. -/
theorem smoothDualCoannihilator_smoothDualAnnihilator [IsSmooth ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) (S : Subrepresentation ρ) :
    S.smoothDualAnnihilator.smoothDualCoannihilator = S := by
  refine le_antisymm (fun v hv ↦ ?_)
    (le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator.2 le_rfl)
  rw [← mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero]
  refine S.quotient.smoothDualEval_injective hG (Subtype.ext (LinearMap.ext fun l ↦ ?_))
  have h := mem_smoothDualCoannihilator.1 hv (S.mkQ.smoothDualMap l)
    (mem_smoothDualAnnihilator.2 fun w hw ↦ by
      simp [(Submodule.Quotient.mk_eq_zero S.toSubmodule).2 hw])
  simpa using h

/-- The smooth dual separates points: only `0` is annihilated by all smooth linear forms, over a
field and if the compact open subgroups of invertible pro-order form a neighbourhood basis
of `1`. -/
theorem smoothDualCoannihilator_top [IsSmooth ρ] (hG : TauCeti.HasCofinalUnitProOrder k G) :
    (⊤ : Subrepresentation ρ.smoothDual).smoothDualCoannihilator = ⊥ := by
  rw [← smoothDualAnnihilator_bot, smoothDualCoannihilator_smoothDualAnnihilator hG]

/-- **A subrepresentation of the smooth dual of an admissible representation is the annihilator of
its coannihilator**, over a field and if the compact open subgroups of invertible pro-order form a
neighbourhood basis of `1`. -/
theorem smoothDualAnnihilator_smoothDualCoannihilator [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) (T : Subrepresentation ρ.smoothDual) :
    T.smoothDualCoannihilator.smoothDualAnnihilator = T := by
  refine le_antisymm (fun l hl ↦ ?_)
    (le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator.1 le_rfl)
  -- By the previous result for `V^∨`, it is enough that every smooth linear form on `V^∨` that
  -- vanishes on `T` vanishes at `l`. By biduality it is evaluation at a vector of `V`.
  rw [← smoothDualCoannihilator_smoothDualAnnihilator
    (V := ρ.dual.smoothVectors.toSubmodule) hG T, mem_smoothDualCoannihilator]
  intro b hb
  obtain ⟨v, rfl⟩ := ((ρ.smoothDualEval_bijective_iff_isAdmissible hG).2 inferInstance).2 b
  simp only [mem_smoothDualAnnihilator, smoothDualEval_apply_coe] at hb ⊢
  exact mem_smoothDualAnnihilator.1 hl v (mem_smoothDualCoannihilator.2 hb)

end Field

end Subrepresentation

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- **The smooth dual of an admissible representation is admissible**: `(V^∨)^U` is the dual of
`V^U` for a compact open subgroup `U` of invertible pro-order. -/
theorem IsAdmissible.smoothDual [IsAdmissible ρ] (hG : TauCeti.HasCofinalUnitProOrder k G) :
    IsAdmissible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual := by
  apply IsAdmissible.of_hasBasis (U := fun U : OpenSubgroup G ↦ U.toSubgroup) hG.hasBasis_nhds_one
  rintro U ⟨hUc, hU⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  have := IsAdmissible.finite_invariants (ρ := ρ) U hUc
  exact Module.Finite.equiv (ρ.smoothDualInvariantsEquiv U hU).symm

/-- A smooth representation is admissible exactly when its smooth dual is, over a field and if the
compact open subgroups of invertible pro-order form a neighbourhood basis of `1`. -/
theorem isAdmissible_smoothDual_iff [IsSmooth ρ] (hG : TauCeti.HasCofinalUnitProOrder k G) :
    IsAdmissible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ↔ IsAdmissible ρ := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ .smoothDual hG⟩
  have := IsAdmissible.smoothDual (V := ρ.dual.smoothVectors.toSubmodule) (ρ := ρ.smoothDual) hG
  exact .of_injective (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
    (σ := ρ.smoothDual.smoothDual) ρ.smoothDualEval (ρ.smoothDualEval_injective hG)

/-- **The subrepresentations of an admissible representation `V` correspond to those of `V^∨`**,
with inclusions reversed: `S` corresponds to the smooth linear forms vanishing on `S`, and `T` to
the vectors on which `T` vanishes. The coefficients are a field in which the pro-orders of
arbitrarily small compact open subgroups are invertible. -/
def IsAdmissible.smoothDualAnnihilatorOrderIso [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    Subrepresentation ρ ≃o (Subrepresentation ρ.smoothDual)ᵒᵈ :=
  Equiv.toOrderIso
    { toFun S := OrderDual.toDual S.smoothDualAnnihilator
      invFun T := (OrderDual.ofDual T).smoothDualCoannihilator
      left_inv S := S.smoothDualCoannihilator_smoothDualAnnihilator hG
      right_inv T := congrArg OrderDual.toDual
        ((OrderDual.ofDual T).smoothDualAnnihilator_smoothDualCoannihilator hG) }
    (fun _ _ ↦ Subrepresentation.smoothDualAnnihilator_anti)
    (fun _ _ ↦ Subrepresentation.smoothDualCoannihilator_anti)

@[simp]
theorem IsAdmissible.smoothDualAnnihilatorOrderIso_apply [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) (S : Subrepresentation ρ) :
    smoothDualAnnihilatorOrderIso hG S = OrderDual.toDual S.smoothDualAnnihilator :=
  (rfl)

@[simp]
theorem IsAdmissible.smoothDualAnnihilatorOrderIso_symm_apply [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) (T : (Subrepresentation ρ.smoothDual)ᵒᵈ) :
    (smoothDualAnnihilatorOrderIso hG).symm T = (OrderDual.ofDual T).smoothDualCoannihilator :=
  (rfl)

/-- **The smooth dual of an admissible representation is irreducible exactly when the
representation is**, over a field and if the compact open subgroups of invertible pro-order form a
neighbourhood basis of `1`. -/
theorem IsAdmissible.isIrreducible_smoothDual_iff [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    IsIrreducible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual ↔ ρ.IsIrreducible :=
  isSimpleOrder_iff_isSimpleOrder_orderDual.trans
    (smoothDualAnnihilatorOrderIso hG).isSimpleOrder_iff.symm

/-- **The smooth dual of an irreducible admissible representation is irreducible.** For the
finite-dimensional case, without a topology, see `Representation.IsIrreducible.dual`. -/
theorem IsIrreducible.smoothDual [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    IsIrreducible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual :=
  (IsAdmissible.isIrreducible_smoothDual_iff hG).2 hρ

end Representation
