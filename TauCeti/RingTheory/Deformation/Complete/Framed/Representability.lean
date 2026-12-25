/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Shrink
public import TauCeti.RingTheory.Deformation.Complete.Framed.Coordinates
public import TauCeti.RingTheory.Deformation.Complete.Framed.Problem
public import TauCeti.RingTheory.Deformation.RelativePowerSeries

/-!
# The universal ring of a simultaneously framed deformation problem

Let `D` be a deformation problem for a Schur residual representation, for instance
`𝒮.problem` for a global deformation type `𝒮`. Suppose that the unframed functor on
complete coefficient algebras is corepresented by `R`. Choose a representative of
its universal class. For a nonempty finite set `T` of frames, adjoining the variables
indexed by `FrameIndex t₀ i₀` to `R` corepresents the framed functor. We use
`equivShrink` to index the variables in the universe of the residue field. The universal
frames have the form `1 + X` with the `(i₀, i₀)` entry of the frame at `t₀` fixed
to one. Forgetting frames corresponds to inclusion of constants.

This is the framing step of C. Khare and J.-P. Wintenberger, *Serre's modularity
conjecture (II)*, Invent. Math. 178 (2009), Proposition 4.1, and P. Allen et al.,
*Potential automorphy over CM fields*, Ann. of Math. 197 (2023), Lemma 6.2.4.
-/

public section

open CategoryTheory IsLocalRing Matrix

universe u v w x y

namespace TauCeti.Deformation.DeformationProblem

open CompleteLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {T : Type y} {R A : CompleteLocalAlg Λ k}
  (D : DeformationProblem Λ ρbar) (hρbar : ρbar.IsSchur)
  (e : D.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy R)
  (ρ : ContinuousLift ρbar R) (hρ : ContinuousStrictClass.mk ρ = (e.homEquiv (𝟙 R)).val)
  (t₀ : T) (i₀ : n)

include hρ in
private theorem withFrameCoordinates_mem (f : R ⟶ A)
    (x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left) :
    (ρ.map f).withFrameCoordinates t₀ i₀ x ∈
      (D.continuousFramedStrictClassSubfunctor T).obj A := by
  rw [mem_continuousFramedStrictClassSubfunctor_obj_iff,
    ContinuousLift.forgetFraming_withFrameCoordinates, D.mk_map_eq_homEquiv e ρ hρ]
  exact (e.homEquiv f).property

include hρbar hρ in
private theorem bijective_withFrameCoordinates :
    Function.Bijective (fun p : (R ⟶ A) × (FrameIndex t₀ i₀ → maximalIdeal A.obj.left) ↦
      (⟨(ρ.map p.1).withFrameCoordinates t₀ i₀ p.2,
        D.withFrameCoordinates_mem e ρ hρ t₀ i₀ p.1 p.2⟩ :
        (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj A)) := by
  constructor
  · rintro ⟨f, x⟩ ⟨g, y⟩ h
    have he : (ρ.map f).withFrameCoordinates t₀ i₀ x =
        (ρ.map g).withFrameCoordinates t₀ i₀ y := congrArg Subtype.val h
    have hu := congrArg ContinuousFramedStrictClass.forgetFraming he
    rw [ContinuousLift.forgetFraming_withFrameCoordinates,
      ContinuousLift.forgetFraming_withFrameCoordinates, D.mk_map_eq_homEquiv e ρ hρ,
      D.mk_map_eq_homEquiv e ρ hρ] at hu
    obtain rfl := e.homEquiv.injective (Subtype.ext hu)
    exact Prod.ext rfl ((ρ.map f).withFrameCoordinates_injective t₀ i₀ hρbar he)
  · intro c
    obtain ⟨f, hf⟩ := e.homEquiv.surjective ⟨c.val.forgetFraming,
      (D.mem_continuousFramedStrictClassSubfunctor_obj_iff).mp c.property⟩
    have hu : c.val.forgetFraming = ContinuousStrictClass.mk (ρ.map f) := by
      rw [D.mk_map_eq_homEquiv e ρ hρ, hf]
    obtain ⟨x, hx⟩ := ((ρ.map f).mem_range_withFrameCoordinates_iff t₀ i₀ c.val).mpr hu
    exact ⟨(f, x), Subtype.ext hx⟩

variable [Finite T]

/-- Given an unframed universal ring and a representative of the universal class,
the relative power series ring in `n²|T| − 1` variables corepresents the deformation
problem with simultaneous frames at `T`. -/
noncomputable def continuousFramedStrictClassCorepresentableBy :
    (D.continuousFramedStrictClassSubfunctor T).toFunctor.CorepresentableBy
      (relativePowerSeries R (Shrink (FrameIndex t₀ i₀))) where
  homEquiv := relativePowerSeriesHomEquiv.trans <| Equiv.ofBijective
    (fun p ↦ (⟨(ρ.map p.1).withFrameCoordinates t₀ i₀ (p.2 ∘ equivShrink _),
      D.withFrameCoordinates_mem e ρ hρ t₀ i₀ _ _⟩ :
      (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj _)) <| by
      -- Precomposing the coordinates by equivShrink is the domain part of arrowCongr.
      exact (D.bijective_withFrameCoordinates hρbar e ρ hρ t₀ i₀).comp
        (Equiv.prodCongr (Equiv.refl _)
          ((equivShrink.{v} (FrameIndex t₀ i₀)).symm.arrowCongr (Equiv.refl _))).bijective
  homEquiv_comp g f := by
    apply Subtype.ext
    dsimp only [Equiv.trans_apply, Equiv.ofBijective, Equiv.coe_fn_mk]
    rw [relativePowerSeriesHomEquiv_comp, ContinuousLift.map_comp]
    -- Mapping a family in the maximal ideal acts pointwise, so it commutes with reindexing.
    exact (ContinuousLift.map_withFrameCoordinates _ _ _ g
      ((relativePowerSeriesHomEquiv f).2 ∘ equivShrink _)).symm

/-- The class corresponding to a map from the framed ring is obtained by restricting
the map to the unframed ring and using the variable images as frame coordinates. -/
-- For both simp lemmas, rewrite before Subfunctor.toFunctor_obj changes the type of homEquiv.
@[simp↓]
theorem continuousFramedStrictClassCorepresentableBy_homEquiv_val
    (f : relativePowerSeries R (Shrink (FrameIndex t₀ i₀)) ⟶ A) :
    ((continuousFramedStrictClassCorepresentableBy
      D hρbar e ρ hρ t₀ i₀).homEquiv f).val =
      (ρ.map (relativePowerSeriesC R (Shrink (FrameIndex t₀ i₀)) ≫ f)).withFrameCoordinates
        t₀ i₀ ((relativePowerSeriesHomEquiv f).2 ∘ equivShrink _) := by
  dsimp only [continuousFramedStrictClassCorepresentableBy, Equiv.trans_apply,
    Equiv.ofBijective, Equiv.coe_fn_mk]
  exact congrArg (fun g : R ⟶ A ↦ (ρ.map g).withFrameCoordinates t₀ i₀
    ((relativePowerSeriesHomEquiv f).2 ∘ equivShrink _)) (relativePowerSeriesHomEquiv_fst f)

/-- The morphism classifying the underlying unframed class is restriction to constants. -/
theorem continuousFramedStrictClassCorepresentableBy_homEquiv_forgetFraming
    (f : relativePowerSeries R (Shrink (FrameIndex t₀ i₀)) ⟶ A) :
    ((continuousFramedStrictClassCorepresentableBy
      D hρbar e ρ hρ t₀ i₀).homEquiv f).val.forgetFraming =
      (e.homEquiv (relativePowerSeriesC R (Shrink (FrameIndex t₀ i₀)) ≫ f)).val := by
  rw [continuousFramedStrictClassCorepresentableBy_homEquiv_val,
    ContinuousLift.forgetFraming_withFrameCoordinates, D.mk_map_eq_homEquiv e ρ hρ]

/-- The classifying map of a normalized framed class extends the unframed map
and sends the variables to the corresponding frame coordinates. -/
theorem continuousFramedStrictClassCorepresentableBy_homEquiv_symm
    (c : (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj A)
    {g : R ⟶ A} {x : FrameIndex t₀ i₀ → maximalIdeal A.obj.left}
    (hc : c.val = (ρ.map g).withFrameCoordinates t₀ i₀ x) :
    (continuousFramedStrictClassCorepresentableBy D hρbar e ρ hρ t₀ i₀).homEquiv.symm c =
      relativePowerSeriesHomEquiv.symm (g, x ∘ (equivShrink _).symm) := by
  rw [Equiv.symm_apply_eq]
  apply Subtype.ext
  rw [hc, continuousFramedStrictClassCorepresentableBy_homEquiv_val,
    relativePowerSeriesC_comp_relativePowerSeriesHomEquiv_symm, Equiv.apply_symm_apply,
    Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- On classifying maps, forgetting the frames is precomposition by the inclusion of
the unframed ring. In particular this restriction is independent of the chosen
representative of the universal unframed class. -/
@[simp↓]
theorem relativePowerSeriesC_comp_continuousFramedStrictClassCorepresentableBy_homEquiv_symm
    (c : (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) :
    relativePowerSeriesC R (Shrink (FrameIndex t₀ i₀)) ≫
      (continuousFramedStrictClassCorepresentableBy
        D hρbar e ρ hρ t₀ i₀).homEquiv.symm c =
      e.homEquiv.symm ⟨c.val.forgetFraming,
        (D.mem_continuousFramedStrictClassSubfunctor_obj_iff).mp c.property⟩ := by
  apply e.homEquiv.injective
  apply Subtype.ext
  rw [← continuousFramedStrictClassCorepresentableBy_homEquiv_forgetFraming D hρbar e ρ hρ t₀ i₀,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end TauCeti.Deformation.DeformationProblem
