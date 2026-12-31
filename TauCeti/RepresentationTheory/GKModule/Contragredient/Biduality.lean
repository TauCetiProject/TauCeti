/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GKModule.Contragredient
public import TauCeti.RepresentationTheory.GKModule.Irreducible.Basic
import TauCeti.RepresentationTheory.GFinite.Dual
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Biduality of admissible `(𝔤, K)`-modules

Let `M` be a `(𝔤, K)`-module on `V`, for a finite-dimensional Lie algebra `𝔤`, on which `K` acts
semisimply, as a compact group does on a compatible module. This file shows that the contragredient
`M^∨` is a duality on such modules, as long as they are admissible.

The action of `K` on `M^∨` is again semisimple, and `M^∨` is admissible exactly when `M` is. The
evaluation map `M → M^∨∨` is injective, and it is an isomorphism for admissible `M`. Consequently
the `(𝔤, K)`-submodules of an admissible `M` correspond to those of `M^∨` with inclusions reversed,
a submodule corresponding to the forms which vanish on it. In particular `M^∨` is irreducible
exactly when `M` is.

The evaluation map and the annihilators follow the analogues for the smooth dual,
`Representation.smoothDualEval` (`TauCeti/RepresentationTheory/Smooth/Dual/Basic.lean`) and
`Representation.IsAdmissible.smoothDualAnnihilatorOrderIso`
(`TauCeti/RepresentationTheory/Smooth/Dual/Annihilator.lean`).

## Main definitions

* `TauCeti.GKModule.contragredientEval M`: the evaluation map `M → M^∨∨`, a morphism of
  `(𝔤, K)`-modules.
* `TauCeti.GKSubmodule.contragredientAnnihilator N`: the forms in `M^∨` which vanish on `N`.
* `TauCeti.GKSubmodule.contragredientCoannihilator T`: the vectors of `M` on which the forms in `T`
  vanish.
* `TauCeti.GKModule.contragredientAnnihilatorOrderIso`: the inclusion reversing bijection between
  the `(𝔤, K)`-submodules of an admissible `M` and those of `M^∨`.

## Main statements

* `TauCeti.GKModule.hasFiniteMultiplicities_contragredient_iff`: `M^∨` is admissible exactly when
  `M` is.
* `TauCeti.GKModule.contragredientEval_bijective`: an admissible `M` is isomorphic to `M^∨∨` by
  evaluation.
* `TauCeti.GKSubmodule.contragredientAnnihilator_gc`: annihilators and coannihilators form an
  antitone Galois connection, for every `M`.
* `TauCeti.GKModule.isIrreducible_contragredient_iff`: for admissible `M`, the contragredient is
  irreducible exactly when `M` is.

## References

* J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, Israel J.
  Math. 199 (2014), 45–111, §4.1.
* N. R. Wallach, *Real Reductive Groups I*, Academic Press (1988), Chapter 3.
-/

public section

namespace TauCeti

open Representation Module

variable {k 𝔤 K : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤] [FiniteDimensional k 𝔤] [Group K]
  {Ad : Representation k K 𝔤} [IsLieAction Ad]
  {V : Type*} [AddCommGroup V] [Module k V] [LieRingModule 𝔤 V] [LieModule k 𝔤 V]
  {W : Type*} [AddCommGroup W] [Module k W] [LieRingModule 𝔤 W] [LieModule k 𝔤 W]

namespace GKModule

variable (M : GKModule Ad V)

/-- The inclusion of the contragredient in the full dual, as a map of representations of `K`. -/
private def contragredientIncl : IntertwiningMap M.contragredient.ρ M.ρ.dual where
  toLinearMap := M.contragredientSubmodule.toSubmodule.subtype
  isIntertwining' g := LinearMap.ext fun f ↦ M.contragredient_ρ_apply_coe g f

private theorem contragredientIncl_apply (f : M.contragredientSubmodule) :
    M.contragredientIncl f = (f : Dual k V) :=
  rfl

private theorem contragredientIncl_injective : Function.Injective M.contragredientIncl :=
  Subtype.val_injective

/-- The action of `K` on the contragredient is semisimple if it is on the module. -/
instance isSemisimpleRepresentation_contragredient [M.ρ.IsSemisimpleRepresentation] :
    M.contragredient.ρ.IsSemisimpleRepresentation :=
  M.contragredientIncl.isSemisimpleRepresentation_of_injective_dual M.contragredientIncl_injective
    M.contragredient.isGFinite

/-- **The contragredient of an admissible module is admissible**, if the action of `K` is
semisimple. -/
theorem hasFiniteMultiplicities_contragredient [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) : M.contragredient.ρ.HasFiniteMultiplicities :=
  hM.of_injective_dual M.contragredientIncl M.contragredientIncl_injective
    M.contragredient.isGFinite

/-! ### The evaluation map -/

/-- **The evaluation map** `M → M^∨∨`, `v ↦ (f ↦ f v)`, a morphism of `(𝔤, K)`-modules. -/
def contragredientEval : Hom M M.contragredient.contragredient where
  toFun v := ⟨M.contragredientIncl.toLinearMap.flip v,
    M.contragredient.mem_contragredientSubmodule.2 <| by
      have h : dualHomEquiv M.contragredient.ρ M.ρ M.contragredientIncl v =
          M.contragredientIncl.toLinearMap.flip v := LinearMap.ext fun f ↦ by simp
      exact h ▸ (M.isGFinite v).map (dualHomEquiv M.contragredient.ρ M.ρ M.contragredientIncl)⟩
  map_add' v w := Subtype.ext (map_add _ v w)
  map_smul' c v := Subtype.ext (map_smul _ c v)
  map_lie' {x v} := Subtype.ext <| LinearMap.ext fun f ↦ by simp [contragredientIncl_apply]
  map_ρ g v := Subtype.ext <| LinearMap.ext fun f ↦ by
    simp [contragredientIncl_apply, Dual.transpose_apply]

@[simp]
theorem coe_contragredientEval_apply (v : V) (f : M.contragredientSubmodule) :
    (M.contragredientEval v : Dual k M.contragredientSubmodule) f = (f : Dual k V) v :=
  (rfl)

variable {M}

/-- **The evaluation map to the double contragredient is natural.** -/
theorem contragredientEval_comp {N : GKModule Ad W} (φ : Hom M N) :
    N.contragredientEval.comp φ = φ.dualMap.dualMap.comp M.contragredientEval :=
  Hom.ext fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp

/-- The `K`-finite linear forms separate the points of a `(𝔤, K)`-module on which `K` acts
semisimply. -/
theorem contragredientEval_injective [M.ρ.IsSemisimpleRepresentation] :
    Function.Injective M.contragredientEval := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  by_contra h0
  obtain ⟨f, hf, hfv⟩ := (M.isGFinite v).exists_dual_apply_ne_zero h0
  refine hfv ?_
  rw [← M.coe_contragredientEval_apply v ⟨f, M.mem_contragredientSubmodule.2 hf⟩, hv]
  simp

/-- **Biduality.** An admissible `(𝔤, K)`-module on which `K` acts semisimply is isomorphic to its
double contragredient, by evaluation. The inverse morphism is
`TauCeti.GKModule.Hom.inverse`. -/
theorem contragredientEval_bijective [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) : Function.Bijective M.contragredientEval := by
  refine ⟨contragredientEval_injective, fun l ↦ ?_⟩
  obtain ⟨v, hv⟩ := hM.exists_forall_apply_eq M.contragredientIncl M.contragredientIncl_injective
    M.contragredient.isGFinite (M.contragredient.mem_contragredientSubmodule.1 l.property)
  exact ⟨v, Subtype.ext (LinearMap.ext fun f ↦
    (M.coe_contragredientEval_apply v f).trans (hv f))⟩

/-- For a semisimple action of `K`, the contragredient is admissible exactly when the module is. -/
theorem hasFiniteMultiplicities_contragredient_iff [M.ρ.IsSemisimpleRepresentation] :
    M.contragredient.ρ.HasFiniteMultiplicities ↔ M.ρ.HasFiniteMultiplicities :=
  ⟨fun h ↦ (M.contragredient.hasFiniteMultiplicities_contragredient h).of_injective
    M.contragredientEval.toIntertwiningMap
    (by simpa only [Hom.coe_toIntertwiningMap] using contragredientEval_injective),
    M.hasFiniteMultiplicities_contragredient⟩

end GKModule

/-! ### Annihilators -/

namespace GKSubmodule

variable {M : GKModule Ad V}

/-- The **annihilator** in the contragredient `M^∨` of a `(𝔤, K)`-submodule `N` of `M`: the
`K`-finite linear forms which vanish on `N`. -/
def contragredientAnnihilator (N : GKSubmodule M) : GKSubmodule M.contragredient :=
  N.incl.dualMap.ker

@[simp]
theorem mem_contragredientAnnihilator {N : GKSubmodule M} {f : M.contragredientSubmodule} :
    f ∈ N.contragredientAnnihilator ↔ ∀ v ∈ N, (f : Dual k V) v = 0 := by
  rw [contragredientAnnihilator, GKModule.Hom.mem_ker, Subtype.ext_iff, LinearMap.ext_iff]
  simp

/-- The **coannihilator** in `M` of a `(𝔤, K)`-submodule `T` of the contragredient `M^∨`: the
vectors on which all linear forms in `T` vanish. -/
def contragredientCoannihilator (T : GKSubmodule M.contragredient) : GKSubmodule M :=
  T.contragredientAnnihilator.comap M.contragredientEval

@[simp]
theorem mem_contragredientCoannihilator {T : GKSubmodule M.contragredient} {v : V} :
    v ∈ T.contragredientCoannihilator ↔ ∀ f ∈ T, (f : Dual k V) v = 0 := by
  simp [contragredientCoannihilator]

variable (M) in
/-- Annihilators in `M^∨` and coannihilators in `M` form an antitone Galois connection. -/
theorem contragredientAnnihilator_gc :
    GaloisConnection (OrderDual.toDual ∘ (contragredientAnnihilator : GKSubmodule M → _))
      (contragredientCoannihilator ∘ OrderDual.ofDual) := by
  intro N T
  induction T using OrderDual.rec with | toDual T
  simp only [Function.comp_apply, OrderDual.toDual_le_toDual, OrderDual.ofDual_toDual,
    IsMemLE.le_iff_mem_imp_mem, mem_contragredientCoannihilator, mem_contragredientAnnihilator]
  exact ⟨fun h v hv f hf ↦ h hf v hv, fun h f hf v hv ↦ h hv f hf⟩

/-- A submodule `N` of `M` lies in the coannihilator of `T` exactly when `T` lies in the annihilator
of `N`. -/
theorem le_contragredientCoannihilator_iff_le_contragredientAnnihilator {N : GKSubmodule M}
    {T : GKSubmodule M.contragredient} :
    N ≤ T.contragredientCoannihilator ↔ T ≤ N.contragredientAnnihilator :=
  (contragredientAnnihilator_gc M).le_iff_le.symm

/-- A larger submodule has a smaller annihilator. -/
@[gcongr]
theorem contragredientAnnihilator_anti {N N' : GKSubmodule M} (h : N ≤ N') :
    N'.contragredientAnnihilator ≤ N.contragredientAnnihilator :=
  (contragredientAnnihilator_gc M).monotone_l h

/-- A larger submodule of the contragredient has a smaller coannihilator. -/
@[gcongr]
theorem contragredientCoannihilator_anti {T T' : GKSubmodule M.contragredient} (h : T ≤ T') :
    T'.contragredientCoannihilator ≤ T.contragredientCoannihilator :=
  (contragredientAnnihilator_gc M).monotone_u h

@[simp]
theorem contragredientAnnihilator_bot : (⊥ : GKSubmodule M).contragredientAnnihilator = ⊤ :=
  (contragredientAnnihilator_gc M).l_bot

@[simp]
theorem contragredientAnnihilator_top : (⊤ : GKSubmodule M).contragredientAnnihilator = ⊥ :=
  eq_bot_iff.2 fun _ hf ↦ mem_bot.2 <| Subtype.ext <| LinearMap.ext fun v ↦
    mem_contragredientAnnihilator.1 hf v (mem_top v)

@[simp]
theorem contragredientCoannihilator_bot :
    (⊥ : GKSubmodule M.contragredient).contragredientCoannihilator = ⊤ :=
  (contragredientAnnihilator_gc M).u_top

/-- **A submodule is the coannihilator of its annihilator**, if the action of `K` is
semisimple. -/
@[simp]
theorem contragredientAnnihilator_contragredientCoannihilator_eq [M.ρ.IsSemisimpleRepresentation]
    (N : GKSubmodule M) : N.contragredientAnnihilator.contragredientCoannihilator = N := by
  refine le_antisymm (fun v hv ↦ ?_)
    (le_contragredientCoannihilator_iff_le_contragredientAnnihilator.2 le_rfl)
  -- The `K`-finite linear forms on the quotient `M ⧸ N` separate points.
  have : (M.quotient N).ρ.IsSemisimpleRepresentation :=
    N.mkQ.toIntertwiningMap.isSemisimpleRepresentation_of_surjective
      (by simpa only [GKModule.Hom.coe_toIntertwiningMap] using N.mkQ_surjective)
  rw [← N.ker_mkQ, GKModule.Hom.mem_ker]
  refine (injective_iff_map_eq_zero (M.quotient N).contragredientEval).1
    GKModule.contragredientEval_injective _ (Subtype.ext (LinearMap.ext fun f ↦ ?_))
  have h := mem_contragredientCoannihilator.1 hv (N.mkQ.dualMap f)
    (mem_contragredientAnnihilator.2 fun w hw ↦ by
      rw [← N.ker_mkQ, GKModule.Hom.mem_ker] at hw
      rw [GKModule.Hom.coe_dualMap_apply, hw, map_zero])
  rw [GKModule.Hom.coe_dualMap_apply] at h
  rw [GKModule.coe_contragredientEval_apply, h]
  simp

/-- Only `0` is annihilated by all `K`-finite linear forms, if the action of `K` is semisimple. -/
@[simp]
theorem contragredientCoannihilator_top [M.ρ.IsSemisimpleRepresentation] :
    (⊤ : GKSubmodule M.contragredient).contragredientCoannihilator = ⊥ := by
  rw [← contragredientAnnihilator_bot, contragredientAnnihilator_contragredientCoannihilator_eq]

/-- **A submodule of the contragredient of an admissible module is the annihilator of its
coannihilator**, if the action of `K` is semisimple. -/
theorem contragredientCoannihilator_contragredientAnnihilator_eq [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) (T : GKSubmodule M.contragredient) :
    T.contragredientCoannihilator.contragredientAnnihilator = T := by
  refine le_antisymm (fun f hf ↦ ?_)
    (le_contragredientCoannihilator_iff_le_contragredientAnnihilator.1 le_rfl)
  -- By the previous result for `M^∨`, it is enough that every `K`-finite linear form on `M^∨` which
  -- vanishes on `T` vanishes at `f`. By biduality it is evaluation at a vector of `M`.
  rw [← contragredientAnnihilator_contragredientCoannihilator_eq T, mem_contragredientCoannihilator]
  intro l hl
  obtain ⟨v, rfl⟩ := (GKModule.contragredientEval_bijective hM).2 l
  simp only [mem_contragredientAnnihilator, GKModule.coe_contragredientEval_apply] at hl ⊢
  exact mem_contragredientAnnihilator.1 hf v (mem_contragredientCoannihilator.2 hl)

end GKSubmodule

namespace GKModule

variable {M : GKModule Ad V}

/-- **The submodules of an admissible module `M` correspond to those of `M^∨`**, with inclusions
reversed, if the action of `K` is semisimple: `N` corresponds to the `K`-finite linear forms which
vanish on `N`, and `T` to the vectors on which `T` vanishes. -/
def contragredientAnnihilatorOrderIso [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) : GKSubmodule M ≃o (GKSubmodule M.contragredient)ᵒᵈ :=
  Equiv.toOrderIso
    { toFun N := OrderDual.toDual N.contragredientAnnihilator
      invFun T := (OrderDual.ofDual T).contragredientCoannihilator
      left_inv N := N.contragredientAnnihilator_contragredientCoannihilator_eq
      right_inv T := congrArg OrderDual.toDual
        ((OrderDual.ofDual T).contragredientCoannihilator_contragredientAnnihilator_eq hM) }
    (fun _ _ ↦ GKSubmodule.contragredientAnnihilator_anti)
    (fun _ _ ↦ GKSubmodule.contragredientCoannihilator_anti)

@[simp]
theorem contragredientAnnihilatorOrderIso_apply [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) (N : GKSubmodule M) :
    contragredientAnnihilatorOrderIso hM N = OrderDual.toDual N.contragredientAnnihilator :=
  (rfl)

@[simp]
theorem contragredientAnnihilatorOrderIso_symm_apply [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) (T : (GKSubmodule M.contragredient)ᵒᵈ) :
    (contragredientAnnihilatorOrderIso hM).symm T =
      (OrderDual.ofDual T).contragredientCoannihilator :=
  (rfl)

/-- **The contragredient of an admissible module is irreducible exactly when the module is**, if the
action of `K` is semisimple. -/
theorem isIrreducible_contragredient_iff [M.ρ.IsSemisimpleRepresentation]
    (hM : M.ρ.HasFiniteMultiplicities) : M.contragredient.IsIrreducible ↔ M.IsIrreducible :=
  isSimpleOrder_iff_isSimpleOrder_orderDual.trans
    (contragredientAnnihilatorOrderIso hM).isSimpleOrder_iff.symm

end GKModule

end TauCeti
