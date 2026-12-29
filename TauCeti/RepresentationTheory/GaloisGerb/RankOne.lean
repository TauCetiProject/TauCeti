/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Map
public import TauCeti.RepresentationTheory.GaloisGerb.Basic

/-!
# Rank-one representations of a Galois gerb

At a fixed weight, the obstruction to a line is the extension class pushed forward
by evaluation at that weight. A nonzero vector on the line gives a homomorphism
into the split extension of the Galois group by the units. Conversely the two
components of such a homomorphism act on the coefficient field by scaling and
Galois conjugation. This criterion concerns one extension, before passage to a tower.
-/

public section

open TauCeti

namespace GroupExtension.GerbRep

universe u

variable {F K X : Type} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {E : Type u} [Group E] {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
  [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} {x : X}

attribute [local instance] Units.mulDistribMulActionRight

/-- In a basis of a line, the extension acts by a scalar followed by Galois conjugation. -/
private lemma exists_scalar (V : GerbRep S ρ) (hr : Module.finrank K V.toEquivariant = 1)
    (hx : V.grading.piece x ≠ ⊥) :
    ∃ c : E → Kˣ, (∀ a b, c (a * b) = c a * S.rightHom a • c b) ∧
      ∀ d, c (S.inl d) = d (.ofAdd x) := by
  obtain ⟨v, hmem, hv⟩ := (V.grading.piece x).ne_bot_iff.mp hx
  choose r hr' using fun a : E ↦ exists_smul_eq_of_finrank_eq_one hr hv (a • v)
  have hn (a : E) : r a ≠ 0 := by
    intro h
    exact ((smul_ne_zero_iff_ne a).mpr hv) (by rw [← hr', h, zero_smul])
  refine ⟨fun a ↦ Units.mk0 (r a) (hn a), ?_, ?_⟩
  · intro a b
    apply Units.ext
    rw [Units.val_mul]
    apply smul_left_injective K hv
    let := MulSemiringAction.compHom K S.rightHom
    -- Coercing the induced action on units to the field gives the Galois action.
    calc
      r (a * b) • v = (a * b) • v := hr' _
      _ = a • (r b • v) := by rw [hr', mul_smul]
      _ = (S.rightHom a • r b) • (a • v) := by
        rw [smul_distrib_smul, MulAction.compHom_smul_def S.rightHom]
      _ = (r a * S.rightHom a • r b) • v := by rw [← hr' a, smul_smul, mul_comm]
  · intro d
    apply Units.ext
    rw [Units.val_mk0]
    exact smul_left_injective K hv ((hr' _).trans (V.inl_smul x d v hmem))

/-- A crossed scalar with the prescribed restriction gives a line of the fixed weight. -/
private lemma exists_line (hx : ∀ g, ρ g x = x) (c : E → Kˣ)
    (hm : ∀ a b, c (a * b) = c a * S.rightHom a • c b)
    (hd : ∀ d, c (S.inl d) = d (.ofAdd x)) :
    ∃ V : GerbRep.{0, 0, 0, u, 0} S ρ,
      Module.finrank K V.toEquivariant = 1 ∧ V.grading.piece x ≠ ⊥ := by
  -- The action is being defined, so its laws use the defining function before any rewrite.
  let op (a : E) (t : K) := (c a : K) * S.rightHom a t
  let act : DistribMulAction E K :=
    { smul := op
      one_smul := by
        intro t
        have h1 := hd 1
        simp only [map_one, one_apply] at h1
        -- The action is under construction, so there is no action formula to rewrite yet.
        change op 1 t = t
        simp [op, h1]
      mul_smul := by
        intro a b t
        -- Unfold the same action before proving its multiplication law.
        change op (a * b) t = op a (op b t)
        simp [op, hm, mul_assoc]
      smul_zero := fun a ↦ show op a 0 = 0 by simp [op]
      smul_add := fun a t s ↦ show op a (t + s) = op a t + op a s by simp [op, mul_add] }
  let := MulSemiringAction.compHom K S.rightHom
  let M : GerbModule S :=
    { carrier := K
      isDistribMulAction := act
      isSMulDistribClass := by
        -- The two actions on K differ, so supply the scalar and vector slots separately.
        refine @SMulDistribClass.mk E K K _ ⟨op⟩ _ ?_
        intro a r t
        change (c a : K) * S.rightHom a (r * t) = S.rightHom a r * ((c a : K) * S.rightHom a t)
        rw [map_mul, mul_left_comm] }
  let V : GerbRep S ρ :=
    { toEquivariant := M
      finite := inferInstanceAs (Module.Finite K K)
      grading := InternalGrading.concentrated K K x
      inl_smul := by
        intro y d v hv
        rcases (InternalGrading.mem_concentrated_piece K K).mp hv with h | hz
        · subst y
          -- On the carrier K the constructed action is op, with no separate rewrite rule.
          change (c (S.inl d) : K) * S.rightHom (S.inl d) v = (d (.ofAdd x) : K) * v
          rw [hd, rightHom_inl, AlgEquiv.one_apply]
        · rw [hz, smul_zero]
          exact act.smul_zero (S.inl d)
      smul_mem := by
        intro a y v hv
        rcases (InternalGrading.mem_concentrated_piece K K).mp hv with h | hz
        · exact (InternalGrading.mem_concentrated_piece K K).mpr (.inl (by rw [h, hx]))
        · rw [hz]
          exact (InternalGrading.mem_concentrated_piece K K).mpr (.inr (act.smul_zero a)) }
  exact ⟨V, Module.finrank_self K, by
    -- The local structure V records the concentrated grading as its grading field.
    rw [show V.grading.piece x = ⊤ from InternalGrading.concentrated_piece_self K K x]
    exact (top_ne_bot : (⊤ : Submodule K K) ≠ ⊥)⟩

variable [MulDistribMulAction (K ≃ₐ[F] K) (Multiplicative X →* Kˣ)]

/-- Evaluation at a fixed weight as an equivariant character of the band. -/
def weightEval (x : X) (he : ∀ (g : K ≃ₐ[F] K) (d : Multiplicative X →* Kˣ),
      (g • d) (.ofAdd x) = g • d (.ofAdd x)) :
    (Multiplicative X →* Kˣ) →*[(K ≃ₐ[F] K)] Kˣ :=
  { MonoidHom.eval (.ofAdd x) with map_smul' := he }

omit [DecidableEq X] in
/-- Applying the equivariant character evaluates the band element at the given weight. -/
@[simp] theorem weightEval_apply (x : X)
    (he : ∀ (g : K ≃ₐ[F] K) (d : Multiplicative X →* Kˣ),
      (g • d) (.ofAdd x) = g • d (.ofAdd x)) (d : Multiplicative X →* Kˣ) :
    weightEval x he d = d (.ofAdd x) := by
  -- Expose only the underlying evaluation so its generated application lemma applies.
  change MonoidHom.eval (.ofAdd x) d = d (.ofAdd x)
  simp

/-- A fixed weight occurs on a line exactly when evaluation kills the extension class.
The equivariance hypothesis only concerns evaluation at this weight. -/
theorem exists_rankOne_iff (hx : ∀ g, ρ g x = x)
    (he : ∀ (g : K ≃ₐ[F] K) (d : Multiplicative X →* Kˣ),
      (g • d) (.ofAdd x) = g • d (.ofAdd x))
    (σ : S.Section) (hσ : σ 1 = 1) (hS : S.InducesAction) :
    (∃ V : GerbRep.{0, 0, 0, u, 0} S ρ,
      Module.finrank K V.toEquivariant = 1 ∧ V.grading.piece x ≠ ⊥) ↔
      groupCohomology.map (MonoidHom.id (K ≃ₐ[F] K)) (weightEval x he).toRepHom 2
        (TauCeti.GroupExtension.factorSet σ hσ hS).cohomologyClass = 0 := by
  let T := FactorSet.trivial (K ≃ₐ[F] K) Kˣ
  have h := TauCeti.GroupExtension.exists_hom_iff_map_cohomologyClass_eq (weightEval x he)
    σ T.canonicalSection hσ T.canonicalSection_one hS T.inducesAction_groupExtension
  rw [TauCeti.GroupExtension.factorSet_canonicalSection] at h
  simp only [T, FactorSet.cohomologyClass_trivial] at h
  rw [← h]
  constructor
  · rintro ⟨V, hr, hv⟩
    obtain ⟨c, hm, hd⟩ := exists_scalar V hr hv
    let f : E →* T.Extension := MonoidHom.mk' (fun a ↦ ⟨c a, S.rightHom a⟩) (by
      intro a b
      apply FactorSet.Extension.ext
      · simp only [FactorSet.Extension.mul_left, T, FactorSet.trivial_apply, mul_one, hm]
      · exact map_mul S.rightHom a b)
    refine ⟨f, ?_, ?_⟩
    · apply MonoidHom.ext
      intro d
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FactorSet.groupExtension_inl]
      apply FactorSet.Extension.ext
      · rw [FactorSet.inl_left]
        exact hd d
      · rw [FactorSet.inl_right]
        exact S.rightHom_inl d
    · apply MonoidHom.ext
      intro a
      simp [f]
  · rintro ⟨f, hin, hout⟩
    have hr (a : E) : (f a).right = S.rightHom a := by
      simpa only [MonoidHom.comp_apply, FactorSet.groupExtension_rightHom,
        FactorSet.rightHom_apply] using DFunLike.congr_fun hout a
    refine exists_line hx (fun a ↦ (f a).left) ?_ ?_
    · intro a b
      rw [map_mul, FactorSet.Extension.mul_left, hr]
      simp only [FactorSet.trivial_apply, mul_one]
    · intro d
      have hd := DFunLike.congr_fun hin d
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FactorSet.groupExtension_inl] at hd
      rw [hd, FactorSet.inl_left]
      -- Restricting the lift uses the monoid homomorphism projection of the character.
      change weightEval x he d = d (.ofAdd x)
      exact weightEval_apply x he d

end GroupExtension.GerbRep
