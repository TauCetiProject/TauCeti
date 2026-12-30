/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import TauCeti.Algebra.Module.GradedModule.Concentrated
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.GroupTheory.GroupExtension.Cohomology.Map
public import TauCeti.LinearAlgebra.Dimension.FinrankOne
public import TauCeti.RepresentationTheory.GaloisGerb.Category
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Rank-one representations of a Galois gerb

At a fixed weight, the obstruction to a line is the extension class pushed forward
by evaluation at that weight. A nonzero vector on the line gives a homomorphism
into the split extension of the Galois group by the units. Conversely the two
components of such a homomorphism act on the coefficient field by Galois conjugation
followed by scaling. This criterion concerns one extension, before passage to a tower.

Over a finite extension, `nonempty_iso_of_finrank_eq_one` identifies any two lines
with a common weight. Their scalar ratio descends to the automorphism group,
where Hilbert 90 makes it a coboundary.
-/

public section

open TauCeti

namespace GroupExtension.GerbRep

universe f k w u

attribute [local instance] Units.mulDistribMulActionRight

variable {F : Type f} [Field F]

section

variable {K : Type k} {X : Type w} [Field K] [Algebra F K] [AddCommGroup X]
  {E : Type u} [Group E] {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
  [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} {x : X}

/-- In a basis of a line, each element acts by Galois conjugation followed by scaling. -/
private lemma exists_scalar (V : GerbRep S ρ) (hr : Module.finrank K V.toEquivariant = 1)
    (v : V.toEquivariant) (hmem : v ∈ V.grading.piece x) (hv : v ≠ 0) :
    ∃ c : CrossedCocycle ((MulDistribMulAction.toMulAut _ Kˣ).comp S.rightHom),
      (∀ d, c (S.inl d) = d (.ofAdd x)) ∧ ∀ a : E, (c a : K) • v = a • v := by
  choose r hr' using fun a : E ↦
    TauCeti.exists_units_smul_eq_of_finrank_eq_one hr ((smul_ne_zero_iff_ne a).mpr hv) hv
  have hval (a : E) : (r a : K) • v = a • v := by rw [← Units.smul_def, hr']
  refine ⟨⟨r, ?_⟩, ?_, hval⟩
  · intro a b
    apply Units.ext
    rw [Units.val_mul]
    apply smul_left_injective K hv
    let := MulSemiringAction.compHom K S.rightHom
    -- Coercing the induced action on units to the field gives the Galois action.
    calc
      (r (a * b) : K) • v = (a * b) • v := hval _
      _ = a • ((r b : K) • v) := by rw [hval, mul_smul]
      _ = (S.rightHom a • (r b : K)) • (a • v) := by
        rw [smul_distrib_smul, MulAction.compHom_smul_def S.rightHom]
      _ = ((r a : K) * S.rightHom a • (r b : K)) • v := by rw [← hval a, smul_smul, mul_comm]
  · intro d
    apply Units.ext
    exact smul_left_injective K hv ((hval _).trans (V.inl_smul x d v hmem))

/-- Every vector on a line belongs to each occurring weight space. -/
private lemma mem_piece_of_finrank_eq_one (V : GerbRep S ρ)
    (hr : Module.finrank K V.toEquivariant = 1) (hx : V.grading.piece x ≠ ⊥)
    (v : V.toEquivariant) : v ∈ V.grading.piece x := by
  obtain ⟨w, hw, hne⟩ := (V.grading.piece x).ne_bot_iff.mp hx
  obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one hr hne v
  exact (V.grading.piece x).smul_mem t hw

omit [DecidableEq X] in
/-- Over a finite extension, two scalar cocycles with the same band restriction
differ by rescaling the basis. -/
private lemma exists_scalar_ratio [FiniteDimensional F K]
    (c d : CrossedCocycle ((MulDistribMulAction.toMulAut _ Kˣ).comp S.rightHom))
    (h : ∀ t, c (S.inl t) = d (S.inl t)) :
    ∃ b : Kˣ, ∀ a : E, (b : K) * (c a : K) = (S.rightHom a • (b : K)) * (d a : K) := by
  have hk : ∀ a ∈ S.rightHom.ker, (c / d) a = 1 := by
    rw [← S.range_inl_eq_ker_rightHom]
    rintro _ ⟨t, rfl⟩
    rw [CrossedCocycle.div_apply, h, div_self']
  obtain ⟨r, hr⟩ := (CrossedCocycle.exists_comap_eq_iff S.rightHom_surjective).mpr hk
  have hc : groupCohomology.IsMulCocycle₁ (fun g ↦ r g) := by
    intro g k
    exact (r.apply_mul g k).trans (mul_comm _ _)
  obtain ⟨b, hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hc
  refine ⟨b, fun a ↦ ?_⟩
  have he : S.rightHom a • b / b = r (S.rightHom a) := hb _
  rw [← r.comap_apply S.rightHom, hr, CrossedCocycle.div_apply] at he
  have he' := (div_eq_div_iff_mul_eq_mul.mp he).symm
  rw [mul_comm (c a)] at he'
  exact congrArg Units.val he'

open CategoryTheory in
/-- Two rank-one representations of the same gerb over a finite extension are
isomorphic if a weight occurs in both. -/
theorem nonempty_iso_of_finrank_eq_one [FiniteDimensional F K] (V W : GerbRep S ρ)
    (hV : Module.finrank K V.toEquivariant = 1) (hW : Module.finrank K W.toEquivariant = 1)
    (hx : V.grading.piece x ≠ ⊥) (hy : W.grading.piece x ≠ ⊥) : Nonempty (V ≅ W) := by
  let := MulSemiringAction.compHom K S.rightHom
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (hV.trans hW.symm)
  obtain ⟨v, hv, hn⟩ := (V.grading.piece x).ne_bot_iff.mp hx
  obtain ⟨c, hc, hcv⟩ := exists_scalar V hV v hv hn
  obtain ⟨d, hd, hdv⟩ := exists_scalar W hW (e v) (mem_piece_of_finrank_eq_one W hW hy _)
    (e.map_ne_zero_iff.mpr hn)
  obtain ⟨b, hb⟩ := exists_scalar_ratio c d fun t ↦ (hc t).trans (hd t).symm
  refine ⟨gradedIsoOfSymm (b • e) ?_ ?_⟩
  · intro a w
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one hV hn w
    simp only [smul_distrib_smul, LinearEquiv.map_smul]
    apply congrArg ((a • t) • ·)
    rw [LinearEquiv.smul_apply, LinearEquiv.smul_apply, ← hcv, LinearEquiv.map_smul]
    rw [smul_distrib_smul a (b : K), ← hdv, MulAction.compHom_smul_def S.rightHom]
    rw [smul_smul, smul_smul, hb]
  · apply LinearMap.isHomogeneous_def.2
    intro y w hw
    rw [add_zero]
    by_cases hz : w = 0
    · simp [hz]
    rw [DirectSum.degree_eq_of_mem_mem W.grading.piece hw
      (mem_piece_of_finrank_eq_one W hW hy w) hz]
    exact mem_piece_of_finrank_eq_one V hV hx _

/-- A crossed scalar with the prescribed restriction gives a line of the fixed weight. -/
private lemma exists_line (hx : ∀ g, ρ g x = x)
    (c : CrossedCocycle ((MulDistribMulAction.toMulAut _ Kˣ).comp S.rightHom))
    (hd : ∀ d, c (S.inl d) = d (.ofAdd x)) :
    ∃ V : GerbRep.{f, k, w, u, k} S ρ,
      Module.finrank K V.toEquivariant = 1 ∧ V.grading.piece x ≠ ⊥ := by
  -- The action is being defined, so its laws use the defining function before any rewrite.
  let op (a : E) (t : K) := (c a : K) * S.rightHom a t
  let act : DistribMulAction E K :=
    { smul := op
      one_smul := by
        intro t
        -- The action is under construction, so there is no action formula to rewrite yet.
        change op 1 t = t
        simp [op]
      mul_smul := by
        intro a b t
        -- Unfold the same action before proving its multiplication law.
        change op (a * b) t = op a (op b t)
        simp [op, c.apply_mul, mul_assoc]
      -- Zero and addition also refer to the unbundled operation until the action is built.
      smul_zero := fun a ↦ show op a 0 = 0 by simp [op]
      -- As above, the action is still under construction here.
      smul_add := fun a t s ↦ show op a (t + s) = op a t + op a s by simp [op, mul_add] }
  let := MulSemiringAction.compHom K S.rightHom
  let M : GerbModule S :=
    { carrier := K
      isDistribMulAction := act
      isSMulDistribClass := by
        -- The two actions on K differ, so supply the scalar and vector slots separately.
        refine @SMulDistribClass.mk E K K _ ⟨op⟩ _ ?_
        intro a r t
        -- The new action has no rewrite lemma, so display its formula on the carrier.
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

end

variable {K X : Type} [Field K] [Algebra F K] [AddCommGroup X]
  {E : Type u} [Group E] {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
  [DecidableEq X] {ρ : Representation ℤ (K ≃ₐ[F] K) X} {x : X}
  [MulDistribMulAction (K ≃ₐ[F] K) (Multiplicative X →* Kˣ)]

/-- A fixed weight occurs on a line exactly when evaluation kills the extension class.
The equivariance hypothesis only concerns evaluation at this weight. -/
theorem exists_rankOne_iff (hx : ∀ g, ρ g x = x)
    (he : ∀ (g : K ≃ₐ[F] K) (d : Multiplicative X →* Kˣ),
      (g • d) (.ofAdd x) = g • d (.ofAdd x))
    (σ : S.Section) (hσ : σ 1 = 1) (hS : S.InducesAction) :
    (∃ V : GerbRep.{f, 0, 0, u, 0} S ρ,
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
    obtain ⟨v, hmem, hne⟩ := (V.grading.piece x).ne_bot_iff.mp hv
    obtain ⟨c, hd, -⟩ := exists_scalar V hr v hmem hne
    let f := (FactorSet.trivialMulEquiv (K ≃ₐ[F] K) Kˣ).symm.toMonoidHom.comp c.toSemidirectHom
    refine ⟨f, ?_, ?_⟩
    · apply MonoidHom.ext
      intro d
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FactorSet.groupExtension_inl]
      apply FactorSet.Extension.ext
      · rw [MonoidHom.comp_apply, FactorSet.inl_left]
        simp only [MulEquiv.coe_toMonoidHom,
          FactorSet.trivialMulEquiv_symm_apply, CrossedCocycle.left_toSemidirectHom]
        exact (hd d).trans (weightEval_apply x he d).symm
      · simp
    · apply MonoidHom.ext
      intro a
      simp [f]
  · rintro ⟨f, hin, hout⟩
    let s := (FactorSet.trivialMulEquiv (K ≃ₐ[F] K) Kˣ).toMonoidHom.comp f
    have hs : SemidirectProduct.rightHom.comp s = S.rightHom := by
      apply MonoidHom.ext
      intro a
      simpa [s] using DFunLike.congr_fun hout a
    refine exists_line hx (CrossedCocycle.ofSemidirectHom s hs) ?_
    intro d
    have hleft : (s (S.inl d)).left = (f (S.inl d)).left := by simp [s]
    rw [CrossedCocycle.ofSemidirectHom_apply, hleft]
    have hd := DFunLike.congr_fun hin d
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FactorSet.groupExtension_inl] at hd
    rw [hd, FactorSet.inl_left]
    -- Restricting the lift uses the monoid homomorphism projection of the character.
    change weightEval x he d = d (.ofAdd x)
    exact weightEval_apply x he d

end GroupExtension.GerbRep

