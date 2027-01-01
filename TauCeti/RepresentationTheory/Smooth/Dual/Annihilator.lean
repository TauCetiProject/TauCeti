/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Dual.Biduality
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# Annihilators in the smooth dual, and the smooth dual of an irreducible representation

Let `V` be a representation of a topological group `G`, with smooth dual `V^∨`. A
subrepresentation `S` of `V` has an annihilator in `V^∨`, the smooth linear forms vanishing on `S`,
and a subrepresentation `T` of `V^∨` has a coannihilator in `V`, the vectors on which all forms in
`T` vanish. These form an antitone Galois connection.

Let the coefficients be a field `k`. If `V` is smooth and `G` has a compact open subgroup of
pro-order invertible in `k`, then `S` is the coannihilator of its annihilator, because the smooth
dual of `V ⧸ S` separates points. Suppose now that such subgroups form a neighbourhood basis of `1`,
as for `k = ℂ` and `G` locally profinite. If `V` is admissible, then `T` is also the annihilator of
its coannihilator, because every smooth linear form on `V^∨` is evaluation at a vector of `V`. So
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

* `Subrepresentation.smoothDualAnnihilator_gc`: annihilators and coannihilators form an antitone
  Galois connection.
* `Subrepresentation.smoothDualAnnihilator_smoothDualCoannihilator_eq`,
  `Subrepresentation.smoothDualCoannihilator_smoothDualAnnihilator_eq`: over a field, the two maps
  are mutually inverse for admissible `V`, if the compact open subgroups of invertible pro-order
  form a neighbourhood basis of `1`. The first identity needs only `V` smooth and one such subgroup.
* `Representation.IsAdmissible.isIrreducible_smoothDual_iff`,
  `Representation.IsIrreducible.smoothDual`: under the same neighbourhood basis hypothesis, the
  smooth dual of an admissible representation is irreducible exactly when the representation is.

If the compact open subgroups of invertible pro-order form a neighbourhood basis of `1`, the smooth
dual of an admissible representation is admissible by `Representation.IsAdmissible.smoothDual`, and
the isomorphism `V ≅ V^∨∨` for admissible `V` is `Representation.smoothBidualEquiv`, with
`TauCeti.SmoothRep.smoothBidualIso` for bundled smooth representations. The simplicity of `V^K` over
the Hecke algebra of level `K` is `TauCeti.HeckeAlgebraLevel.isSimpleModule_invariants`.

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

/-- The underlying submodule of the annihilator of `S` in the smooth dual is the preimage of the
annihilator of `S` in the full dual. -/
@[simp]
theorem toSubmodule_smoothDualAnnihilator (S : Subrepresentation ρ) :
    S.smoothDualAnnihilator.toSubmodule =
      S.toSubmodule.dualAnnihilator.comap ρ.dual.smoothVectors.toSubmodule.subtype :=
  congrArg (Submodule.comap _) S.toSubmodule_dualAnnihilator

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

/-- The underlying submodule of the coannihilator of `T` is the coannihilator of the image of `T` in
the full dual. -/
@[simp]
theorem toSubmodule_smoothDualCoannihilator (T : Subrepresentation ρ.smoothDual) :
    T.smoothDualCoannihilator.toSubmodule =
      (T.toSubmodule.map ρ.dual.smoothVectors.toSubmodule.subtype).dualCoannihilator :=
  (rfl)

/-- A vector lies in the coannihilator of `T` exactly when all linear forms in `T` vanish on it. -/
@[simp]
theorem mem_smoothDualCoannihilator {T : Subrepresentation ρ.smoothDual} {v : V} :
    v ∈ T.smoothDualCoannihilator ↔ ∀ l ∈ T, (l : Dual A V) v = 0 := by
  rw [← mem_toSubmodule, smoothDualCoannihilator, Submodule.mem_dualCoannihilator]
  simp

variable (ρ) in
/-- Annihilators in `V^∨` and coannihilators in `V` form an antitone Galois connection. -/
theorem smoothDualAnnihilator_gc :
    GaloisConnection
      (OrderDual.toDual ∘ (smoothDualAnnihilator : Subrepresentation ρ → _))
      (smoothDualCoannihilator ∘ OrderDual.ofDual) := by
  intro S T
  induction T using OrderDual.rec with | toDual T
  simp only [Function.comp_apply, OrderDual.toDual_le_toDual, OrderDual.ofDual_toDual,
    IsMemLE.le_iff_mem_imp_mem, mem_smoothDualCoannihilator, mem_smoothDualAnnihilator]
  exact ⟨fun h v hv l hl ↦ h hl v hv, fun h l hl v hv ↦ h hv l hl⟩

/-- A subrepresentation `S` of `V` lies in the coannihilator of `T` exactly when `T` lies in the
annihilator of `S`. -/
theorem le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator {S : Subrepresentation ρ}
    {T : Subrepresentation ρ.smoothDual} :
    S ≤ T.smoothDualCoannihilator ↔ T ≤ S.smoothDualAnnihilator :=
  (smoothDualAnnihilator_gc ρ).le_iff_le.symm

/-- A larger subrepresentation has a smaller annihilator in the smooth dual. -/
@[gcongr]
theorem smoothDualAnnihilator_anti {S S' : Subrepresentation ρ} (h : S ≤ S') :
    S'.smoothDualAnnihilator ≤ S.smoothDualAnnihilator :=
  (smoothDualAnnihilator_gc ρ).monotone_l h

/-- A larger subrepresentation of the smooth dual has a smaller coannihilator. -/
@[gcongr]
theorem smoothDualCoannihilator_anti {T T' : Subrepresentation ρ.smoothDual} (h : T ≤ T') :
    T'.smoothDualCoannihilator ≤ T.smoothDualCoannihilator :=
  (smoothDualAnnihilator_gc ρ).monotone_u h

/-- Every smooth linear form vanishes on the zero subrepresentation. -/
@[simp]
theorem smoothDualAnnihilator_bot : (⊥ : Subrepresentation ρ).smoothDualAnnihilator = ⊤ :=
  (smoothDualAnnihilator_gc ρ).l_bot

/-- Only the zero form vanishes on the whole representation. -/
@[simp]
theorem smoothDualAnnihilator_top : (⊤ : Subrepresentation ρ).smoothDualAnnihilator = ⊥ :=
  eq_bot_iff.2 fun _ hl ↦ mem_bot.2 <| Subtype.ext <| LinearMap.ext fun v ↦
    mem_smoothDualAnnihilator.1 hl v mem_top

/-- Every vector is annihilated by the zero form. -/
@[simp]
theorem smoothDualCoannihilator_bot :
    (⊥ : Subrepresentation ρ.smoothDual).smoothDualCoannihilator = ⊤ :=
  (smoothDualAnnihilator_gc ρ).u_top

end Basic

/-- The smooth dual separates points: only `0` is annihilated by all smooth linear forms, for a
smooth representation on a projective module and if some compact open subgroup has invertible
pro-order. -/
theorem smoothDualCoannihilator_top {A G V : Type*} [CommRing A] [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] [AddCommGroup V] [Module A V] [Module.Projective A V]
    {ρ : Representation A G V} [IsSmooth ρ] {U₀ : OpenSubgroup G} (hU₀ : IsCompact (U₀ : Set G))
    (hA : TauCeti.HasUnitProOrder A U₀) :
    (⊤ : Subrepresentation ρ.smoothDual).smoothDualCoannihilator = ⊥ := by
  refine eq_bot_iff.2 fun v hv ↦ mem_bot.2 <| ρ.smoothDualEval_injective hU₀ hA ?_
  exact Subtype.ext <| LinearMap.ext fun l ↦ by
    simpa using mem_smoothDualCoannihilator.1 hv l mem_top

section Field

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

/-- **A subrepresentation of a smooth representation is the coannihilator of its annihilator in the
smooth dual**, over a field and if some compact open subgroup has invertible pro-order: the smooth
dual of the quotient separates points. -/
theorem smoothDualAnnihilator_smoothDualCoannihilator_eq [IsSmooth ρ] {U₀ : OpenSubgroup G}
    (hU₀ : IsCompact (U₀ : Set G)) (hA : TauCeti.HasUnitProOrder k U₀) (S : Subrepresentation ρ) :
    S.smoothDualAnnihilator.smoothDualCoannihilator = S := by
  refine le_antisymm (fun v hv ↦ ?_)
    (le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator.2 le_rfl)
  rw [← mem_toSubmodule, ← Submodule.Quotient.mk_eq_zero]
  refine S.quotient.smoothDualEval_injective hU₀ hA (Subtype.ext (LinearMap.ext fun l ↦ ?_))
  have h := mem_smoothDualCoannihilator.1 hv (S.mkQ.smoothDualMap l)
    (mem_smoothDualAnnihilator.2 fun w hw ↦ by
      simp [(Submodule.Quotient.mk_eq_zero S.toSubmodule).2 hw])
  simpa using h

/-- **A subrepresentation of the smooth dual of an admissible representation is the annihilator of
its coannihilator**, over a field and if the compact open subgroups of invertible pro-order form a
neighbourhood basis of `1`. -/
theorem smoothDualCoannihilator_smoothDualAnnihilator_eq [IsAdmissible ρ]
    (hG : TauCeti.HasCofinalUnitProOrder k G) (T : Subrepresentation ρ.smoothDual) :
    T.smoothDualCoannihilator.smoothDualAnnihilator = T := by
  refine le_antisymm (fun l hl ↦ ?_)
    (le_smoothDualCoannihilator_iff_le_smoothDualAnnihilator.1 le_rfl)
  obtain ⟨U₀, hU₀, hA, -⟩ := hG.exists_le ⊤
  -- By the previous result for `V^∨`, it is enough that every smooth linear form on `V^∨` that
  -- vanishes on `T` vanishes at `l`. By biduality it is evaluation at a vector of `V`.
  rw [← smoothDualAnnihilator_smoothDualCoannihilator_eq
    (V := ρ.dual.smoothVectors.toSubmodule) hU₀ hA T, mem_smoothDualCoannihilator]
  intro b hb
  obtain ⟨v, rfl⟩ := ((ρ.smoothDualEval_bijective_iff_isAdmissible hG).2 inferInstance).2 b
  simp only [mem_smoothDualAnnihilator, smoothDualEval_apply_coe] at hb ⊢
  exact mem_smoothDualAnnihilator.1 hl v (mem_smoothDualCoannihilator.2 hb)

end Field

end Subrepresentation

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [AddCommGroup V] [Module k V] {ρ : Representation k G V}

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
      left_inv S :=
        have ⟨_, hU₀, hA, _⟩ := hG.exists_le ⊤
        S.smoothDualAnnihilator_smoothDualCoannihilator_eq hU₀ hA
      right_inv T := congrArg OrderDual.toDual
        ((OrderDual.ofDual T).smoothDualCoannihilator_smoothDualAnnihilator_eq hG) }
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

/-- **The smooth dual of an irreducible admissible representation is irreducible**, over a field and
if the compact open subgroups of invertible pro-order form a neighbourhood basis of `1`. For the
finite-dimensional case, without a topology, see `Representation.IsIrreducible.dual`. -/
theorem IsIrreducible.smoothDual [IsAdmissible ρ] (hρ : ρ.IsIrreducible)
    (hG : TauCeti.HasCofinalUnitProOrder k G) :
    IsIrreducible (V := ρ.dual.smoothVectors.toSubmodule) ρ.smoothDual :=
  (IsAdmissible.isIrreducible_smoothDual_iff hG).2 hρ

end Representation
