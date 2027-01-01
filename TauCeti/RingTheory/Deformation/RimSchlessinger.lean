/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.PredeformationFunctor
public import TauCeti.RingTheory.Deformation.Stabilizer

/-!
# Schlessinger's conditions for the lifting and deformation functors

Let `ρbar : G →* GL n k` be a residual representation, continuous for the discrete topology on
`k`. Its framed lifting functor `Lift_ρbar` and its deformation functor `Def_ρbar` of strict
classes are predeformation functors on the Artinian coefficient category `C_Λ`. This file
checks Schlessinger's conditions for them, along a fibre product `A₁ ×_A A₂` of `f : A₁ ⟶ A`
and a surjection `g : A₂ ⟶ A`, as in the proof of Mazur's representability theorem (Mazur,
§1.2, Proposition 1).

* `Lift_ρbar` satisfies the Rim–Schlessinger condition (RS): a lift to `A₁ ×_A A₂` is the same
  thing as a pair of lifts to `A₁` and `A₂` with the same pushforward to `A`. Invertible matrices
  over a fibre product are compatible pairs of invertible matrices, and the glued homomorphism is
  locally constant because its two components are.
* `Def_ρbar` satisfies (H1) for every `ρbar`, and even along every surjection `g`: a strict change
  of basis over `A` lifts along `g` to `A₂`, so representatives of two strict classes with the
  same image in `Def_ρbar(A)` can be chosen to agree over `A` and then glued.
* `Def_ρbar` satisfies (H2) for every `ρbar`: over `A = k` the strict kernel is trivial, so there
  is no ambiguity in the gluing.
* If `ρbar` is Schur, `Def_ρbar` satisfies (RS). The stabilizers of lifts are the principal-unit
  scalars, which map onto each other along `g`, so any two glued strict classes with the same
  projections agree (`TauCeti.Deformation.StrictClass.pullback_ext_of_isSchur`).

Without the Schur hypothesis `Def_ρbar` need not satisfy (H4): for the trivial rank-two
representation of `ℤ_p` the gluing of strict classes over `k[t]/(t³) ×_{k[t]/(t²)} k[t]/(t³)` is
not unique. When `Λ` is Noetherian and `Λ → k` is surjective, Schlessinger's theorem turns these
conditions, together with finiteness of the tangent space, into a hull of `Def_ρbar` and, for Schur
`ρbar`, into its prorepresentability; that theorem is not proved here. The finiteness holds when
`G` is compact and satisfies Mazur's condition `Φ_p`
(`TauCeti.RingTheory.Deformation.MazurFiniteness`).

The vector space structure on the tangent space `Lift_ρbar(k[ε])` is the pointwise one on the
`ε`-coefficients of lifts (`TauCeti.Deformation.Lift.epsCoeffMatrix`), so taking coefficients is an
injective `k`-linear map `TauCeti.Deformation.liftTangentEpsCoeff` to the functions `G → Mₙ(k)`.

## Main definitions

* `TauCeti.Deformation.liftPredeformationFunctor`,
  `TauCeti.Deformation.strictClassPredeformationFunctor`: `Lift_ρbar` and `Def_ρbar` as
  predeformation functors, for locally constant `ρbar`.
* `TauCeti.Deformation.liftTangentEpsCoeff`: the `ε`-coefficient, as an injective `k`-linear map
  from the tangent space of `Lift_ρbar` to the functions `G → Mₙ(k)`.

## Main results

* `TauCeti.Deformation.StrictClass.exists_pullback_eq`: strict classes over `A₁` and `A₂` with
  the same image over `A` glue to a strict class over `A₁ ×_A A₂`.
* `TauCeti.Deformation.isPullback_liftFunctor_map`: `Lift_ρbar` takes the fibre product squares
  of `C_Λ` to pullback squares of types.
* `TauCeti.Deformation.isPullback_strictClassFunctor_map_of_map_stabilizer`,
  `TauCeti.Deformation.isPullback_strictClassFunctor_map_of_isSchur`: so does `Def_ρbar`, when
  the surjection `g` maps strict stabilizers onto strict stabilizers, for instance when `ρbar` is
  Schur.
* `TauCeti.Deformation.isPredeformationFunctor_liftFunctor_iff`,
  `TauCeti.Deformation.isPredeformationFunctor_strictClassFunctor_iff`: `Lift_ρbar` and
  `Def_ρbar` are predeformation functors exactly when `ρbar` is locally constant.
* `TauCeti.Deformation.isDeformationFunctor_liftPredeformationFunctor`: `Lift_ρbar` is a
  deformation functor.
* `TauCeti.Deformation.satisfiesH1_strictClassPredeformationFunctor`,
  `TauCeti.Deformation.satisfiesH2_strictClassPredeformationFunctor`: `Def_ρbar` satisfies (H1)
  and (H2); in particular its tangent space is a `k`-vector space.
* `TauCeti.Deformation.isDeformationFunctor_strictClassPredeformationFunctor_of_isSchur`:
  `Def_ρbar` is a deformation functor when `ρbar` is Schur.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois groups over `ℚ`*, MSRI Publ. 16
  (1989), 385–437, §1.2, Proposition 1 and its proof.
* M. Schlessinger, *Functors of Artin rings*, Trans. Amer. Math. Soc. 130 (1968), 208–222.
* [Stacks Project, Section 90.16 (06J1)](https://stacks.math.columbia.edu/tag/06J1)
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1, Lemma 3.5.
-/

public section

open CategoryTheory Limits MulAction

universe u v w x

namespace TauCeti.Deformation

open ArtinLocalAlg PredeformationFunctor

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k}

section Pullback

variable {A A₁ A₂ : ArtinLocalAlg Λ k} (f : A₁ ⟶ A) (g : A₂ ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

/-- **Gluing strict classes.** Strict classes `x₁` over `A₁` and `x₂` over `A₂` with the same
image over `A` are the projections of a strict class over the fibre product `A₁ ×_A A₂`. No
Schur hypothesis is needed: a strict change of basis over `A` relating representatives lifts to
`A₂`, so the representatives can be chosen with equal pushforwards to `A` and glued. -/
theorem StrictClass.exists_pullback_eq {x₁ : StrictClass ρbar A₁} {x₂ : StrictClass ρbar A₂}
    (h : x₁.map f = x₂.map g) :
    ∃ x : StrictClass ρbar (pullback f g hg),
      x.map (pullbackFst f g hg) = x₁ ∧ x.map (pullbackSnd f g hg) = x₂ := by
  obtain ⟨ρ₁, rfl⟩ := StrictClass.mk_surjective x₁
  obtain ⟨ρ₂, rfl⟩ := StrictClass.mk_surjective x₂
  rw [StrictClass.map_mk, StrictClass.map_mk, StrictClass.mk_eq_mk_iff] at h
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := strictKernelMap_surjective g hg a⁻¹
  have h' : ρ₁.map f = (b • ρ₂).map g := by rw [Lift.map_smul, hb, ← ha, inv_smul_smul]
  refine ⟨StrictClass.mk (Lift.glue f g hg ρ₁ (b • ρ₂) h'), ?_, ?_⟩
  · rw [StrictClass.map_mk, Lift.map_pullbackFst_glue]
  · rw [StrictClass.map_mk, Lift.map_pullbackSnd_glue, StrictClass.mk_smul]

variable (Λ ρbar) in
/-- **The framed lifting functor satisfies (RS).** `Lift_ρbar` takes the fibre product square of
`f : A₁ ⟶ A` and a surjection `g : A₂ ⟶ A` to a pullback square of types: lifts to `A₁ ×_A A₂`
are pairs of lifts to `A₁` and `A₂` with the same pushforward to `A`. -/
theorem isPullback_liftFunctor_map :
    IsPullback ((liftFunctor Λ ρbar).map (pullbackFst f g hg))
      ((liftFunctor Λ ρbar).map (pullbackSnd f g hg)) ((liftFunctor Λ ρbar).map f)
      ((liftFunctor Λ ρbar).map g) := by
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, fun ρ ρ' h ↦ ?_, fun ρ₁ ρ₂ h ↦ ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, pullback_condition]
  · exact Lift.pullback_ext f g hg h.1 h.2
  · exact ⟨Lift.glue f g hg ρ₁ ρ₂ h, Lift.map_pullbackFst_glue _ _ h,
      Lift.map_pullbackSnd_glue _ _ h⟩

variable (Λ ρbar) in
/-- The deformation functor `Def_ρbar` takes the fibre product square of `f : A₁ ⟶ A` and a
surjection `g : A₂ ⟶ A` to a pullback square of types, provided `g` maps the strict stabilizer
of every lift to `A₂` onto the strict stabilizer of its pushforward to `A`. -/
theorem isPullback_strictClassFunctor_map_of_map_stabilizer
    (hs : ∀ τ : Lift ρbar A₂, (stabilizer (A₂.strictKernel n) τ).map (strictKernelMap n g) =
      stabilizer (A.strictKernel n) (τ.map g)) :
    IsPullback ((strictClassFunctor Λ ρbar).map (pullbackFst f g hg))
      ((strictClassFunctor Λ ρbar).map (pullbackSnd f g hg)) ((strictClassFunctor Λ ρbar).map f)
      ((strictClassFunctor Λ ρbar).map g) := by
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, fun x y h ↦ ?_, fun x₁ x₂ h ↦ ?_⟩
  · rw [← Functor.map_comp, ← Functor.map_comp, pullback_condition]
  · exact StrictClass.pullback_ext_of_map_stabilizer f g hg hs h.1 h.2
  · exact StrictClass.exists_pullback_eq f g hg h

variable (Λ) in
/-- **The deformation functor of a Schur representation satisfies (RS).** If `ρbar` is Schur,
`Def_ρbar` takes the fibre product square of `f : A₁ ⟶ A` and a surjection `g : A₂ ⟶ A` to a
pullback square of types (Mazur, §1.2, Proposition 1). -/
theorem isPullback_strictClassFunctor_map_of_isSchur (hρ : ρbar.IsSchur) :
    IsPullback ((strictClassFunctor Λ ρbar).map (pullbackFst f g hg))
      ((strictClassFunctor Λ ρbar).map (pullbackSnd f g hg)) ((strictClassFunctor Λ ρbar).map f)
      ((strictClassFunctor Λ ρbar).map g) :=
  isPullback_strictClassFunctor_map_of_map_stabilizer Λ ρbar f g hg
    fun τ ↦ τ.map_stabilizer_of_isSchur hρ g hg

end Pullback

/-! ### Predeformation functors -/

variable (Λ ρbar) in
/-- The framed lifting functor is a predeformation functor exactly when `ρbar` is continuous for
the discrete topology on `k`: it then has the single value `ρbar` on `k`, and otherwise none. -/
theorem isPredeformationFunctor_liftFunctor_iff :
    IsPredeformationFunctor Λ k (liftFunctor Λ ρbar) ↔ IsLocallyConstant ρbar :=
  ⟨fun h ↦ Lift.nonempty_residue_iff.mp h.nonempty,
    fun h ↦ ⟨inferInstanceAs (Subsingleton (Lift ρbar (residue Λ k))),
      Lift.nonempty_residue_iff.mpr h⟩⟩

variable (Λ ρbar) in
/-- The deformation functor is a predeformation functor exactly when `ρbar` is continuous for the
discrete topology on `k`. -/
theorem isPredeformationFunctor_strictClassFunctor_iff :
    IsPredeformationFunctor Λ k (strictClassFunctor Λ ρbar) ↔ IsLocallyConstant ρbar :=
  ⟨fun h ↦ StrictClass.nonempty_residue_iff.mp h.nonempty,
    fun h ↦ ⟨inferInstanceAs (Subsingleton (StrictClass ρbar (residue Λ k))),
      StrictClass.nonempty_residue_iff.mpr h⟩⟩

variable (Λ ρbar) in
/-- The framed lifting functor `Lift_ρbar` of a locally constant residual representation, as a
predeformation functor. -/
-- Exposed so that its values and tangent vectors unfold to lifts of `ρbar` in other modules.
@[expose] def liftPredeformationFunctor (hρ : IsLocallyConstant ρbar) : PredeformationFunctor Λ k :=
  ⟨liftFunctor Λ ρbar, (isPredeformationFunctor_liftFunctor_iff Λ ρbar).mpr hρ⟩

variable (Λ ρbar) in
/-- The underlying functor of `liftPredeformationFunctor` is the framed lifting functor. -/
@[simp]
theorem liftPredeformationFunctor_obj (hρ : IsLocallyConstant ρbar) :
    (liftPredeformationFunctor Λ ρbar hρ).obj = liftFunctor Λ ρbar :=
  (rfl)

variable (Λ ρbar) in
/-- The deformation functor `Def_ρbar` of strict classes of lifts of a locally constant residual
representation, as a predeformation functor. -/
-- Exposed so that its values and tangent vectors unfold to strict classes in other modules.
@[expose] def strictClassPredeformationFunctor (hρ : IsLocallyConstant ρbar) :
    PredeformationFunctor Λ k :=
  ⟨strictClassFunctor Λ ρbar, (isPredeformationFunctor_strictClassFunctor_iff Λ ρbar).mpr hρ⟩

variable (Λ ρbar) in
/-- The underlying functor of `strictClassPredeformationFunctor` is the deformation functor. -/
@[simp]
theorem strictClassPredeformationFunctor_obj (hρ : IsLocallyConstant ρbar) :
    (strictClassPredeformationFunctor Λ ρbar hρ).obj = strictClassFunctor Λ ρbar :=
  (rfl)

/-- **The framed lifting functor is a deformation functor**: it satisfies the Rim–Schlessinger
condition (RS), with no hypothesis on `ρbar` beyond local constancy. -/
instance isDeformationFunctor_liftPredeformationFunctor (hρ : IsLocallyConstant ρbar) :
    (liftPredeformationFunctor Λ ρbar hρ).IsDeformationFunctor :=
  isDeformationFunctor_iff_isPullback.mpr fun _ _ _ f g hg ↦
    isPullback_liftFunctor_map Λ ρbar f g hg

/-! ### The tangent space of the framed lifting functor -/

section Tangent

variable (Λ) in
/-- The `ε`-coefficient on the tangent space `Lift_ρbar(k[ε])` of the framed lifting functor, as a
`k`-linear map to the functions `G → Mₙ(k)`: the vector space structure on the tangent space is
the pointwise one on the coefficients. -/
def liftTangentEpsCoeff (hρ : IsLocallyConstant ρbar) :
    (liftPredeformationFunctor Λ ρbar hρ).TangentSpace →ₗ[k] G → Matrix n n k where
  toFun := Lift.epsCoeffMatrix
  map_add' v w := by
    obtain ⟨hv, hw⟩ := Prod.ext_iff.mp
      (((liftPredeformationFunctor Λ ρbar hρ).prodEquiv _).apply_symm_apply (v, w))
    rw [PredeformationFunctor.prodEquiv_apply] at hv hw
    -- The values and maps of `liftPredeformationFunctor` are lifts and their pushforwards.
    exact (Lift.epsCoeffMatrix_map_dualNumbersAdd
      (((liftPredeformationFunctor Λ ρbar hρ).prodEquiv _).symm (v, w))).trans
        (congrArg₂ (· + ·) (congrArg Lift.epsCoeffMatrix hv) (congrArg Lift.epsCoeffMatrix hw))
  map_smul' c v := by
    rw [smul_def]
    exact Lift.epsCoeffMatrix_map_dualNumbersSMul c v

variable (Λ) in
/-- The `ε`-coefficient map on the tangent space of the framed lifting functor takes a lift to
its coefficient. -/
@[simp]
theorem liftTangentEpsCoeff_apply (hρ : IsLocallyConstant ρbar)
    (v : (liftPredeformationFunctor Λ ρbar hρ).TangentSpace) :
    liftTangentEpsCoeff Λ hρ v = Lift.epsCoeffMatrix (ρbar := ρbar) v :=
  (rfl)

variable (Λ) in
/-- A tangent vector of the framed lifting functor is determined by its `ε`-coefficient. -/
theorem liftTangentEpsCoeff_injective (hρ : IsLocallyConstant ρbar) :
    Function.Injective (liftTangentEpsCoeff Λ hρ) :=
  Lift.epsCoeffMatrix_injective

end Tangent

/-- **The deformation functor satisfies (H1)**, for every residual representation. The
comparison map is even surjective along every surjection, not only along small extensions. -/
instance satisfiesH1_strictClassPredeformationFunctor (hρ : IsLocallyConstant ρbar) :
    (strictClassPredeformationFunctor Λ ρbar hρ).SatisfiesH1 where
  surjective_fiberProductMap _ _ _ f g hg := by
    rintro ⟨⟨x₁, x₂⟩, hx⟩
    obtain ⟨x, h₁, h₂⟩ := StrictClass.exists_pullback_eq f g hg.surjective hx
    exact ⟨x, Subtype.ext (Prod.ext
      ((fiberProductMap_fst (strictClassPredeformationFunctor Λ ρbar hρ) f g hg.surjective x).trans
        h₁)
      ((fiberProductMap_snd (strictClassPredeformationFunctor Λ ρbar hρ) f g hg.surjective x).trans
        h₂))⟩

/-- **The deformation functor satisfies (H2)**, for every residual representation: over the
residue field the strict kernel is trivial, so the gluing of strict classes is unique. -/
instance satisfiesH2_strictClassPredeformationFunctor (hρ : IsLocallyConstant ρbar) :
    (strictClassPredeformationFunctor Λ ρbar hρ).SatisfiesH2 where
  bijective_fiberProductMap _ :=
    (bijective_fiberProductMap_iff _ _ _ _).mpr <|
      isPullback_strictClassFunctor_map_of_map_stabilizer Λ ρbar _ _ _
        fun _ ↦ Subsingleton.elim _ _

/-- **The deformation functor of a Schur representation is a deformation functor**: if `ρbar` is
Schur, `Def_ρbar` satisfies the Rim–Schlessinger condition (RS) (Mazur, §1.2, Proposition 1). -/
theorem isDeformationFunctor_strictClassPredeformationFunctor_of_isSchur
    (hρ : IsLocallyConstant ρbar) (hs : ρbar.IsSchur) :
    (strictClassPredeformationFunctor Λ ρbar hρ).IsDeformationFunctor :=
  isDeformationFunctor_iff_isPullback.mpr fun _ _ _ f g hg ↦
    isPullback_strictClassFunctor_map_of_isSchur Λ f g hg hs

end TauCeti.Deformation
