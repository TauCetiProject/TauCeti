/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Normalized
public import TauCeti.RepresentationTheory.Smooth.Jacquet.OpenCell
public import TauCeti.RepresentationTheory.Smooth.Twist.Res
import TauCeti.RepresentationTheory.Smooth.Abelian
import Mathlib.Tactic.Group
import TauCeti.RepresentationTheory.Smooth.Jacquet.Twist
import TauCeti.RepresentationTheory.Coinvariants.Restriction

/-!
# The map from a representation to the Jacquet module of its induction, for an open cell

Let `P`, `Q` and `N` be subgroups of a topological group `G` such that `N` is normal in `Q` and
`(p, n) ↦ p * n` is an open embedding of `P × N` in `G`. Let `φ : P → M` be a continuous
homomorphism and `ι : M → Q` a continuous homomorphism with values in `P ∩ Q` and with
`φ ∘ ι = id`. In the main example `P` and `Q` are opposite parabolic subgroups of a reductive group
with common Levi subgroup `M`, and `N` is the unipotent radical of `Q`.

Let `W` be a smooth representation of `M` over a commutative ring `A`, and let `δ` be a smooth
character of `P`. The function `f` in `Ind_P^G (δ ⊗ W)` supported in the open cell `P N` whose
restriction to `N` is a given locally constant function `t : N → W` with compact support is
determined by its transformation law and by extension by zero. The class of `f` in the coinvariants
of `N` depends only on `∫ t dμ`, for a Haar measure `μ` on `N`. This gives a natural transformation

`W ⟶ (Ind_P^G (δ ⊗ W))_N ⊗ ψ, ∫ t dμ ↦ [f]`,

where the character `ψ` of `M` cancels the character by which `M` acts on `μ` and the restriction of
`δ` to `M`. It is injective for every `W`, and its image consists of the classes of the functions
supported in `P N`.

## Main definitions

* `TauCeti.SmoothRep.openCellUnit`: the natural transformation.

## Main results

* `TauCeti.SmoothRep.openCellUnit_app_hom_hom_integral`: the formula `∫ t dμ ↦ [f]`, which
  characterises it.
* `TauCeti.SmoothRep.mono_openCellUnit_app`: it is injective.
* `TauCeti.SmoothRep.exists_openCellUnit_app_hom_hom_eq_iff`: its image.
* `TauCeti.SmoothRep.openCellUnit_app_hom_hom_smul_apply_one`,
  `TauCeti.SmoothRep.isIso_openCellUnit_app`: for `P = G` it is inverse to evaluation at `1`, up to
  the volume of `N`, and so it is an isomorphism.
* `TauCeti.SmoothRep.not_epi_openCellUnit_app`: it is not surjective if `W` and `N` are nontrivial
  and some `w ∈ G` conjugates `N` into the kernel of `φ` and `δ`.

## References

* J. Bernstein, *Second adjointness for representations of reductive `p`-adic groups* (1987),
  unpublished notes, §0.1 and §6.
* J. N. Bernstein, *Representations of `p`-adic groups* (lectures at Harvard University, written by
  K. E. Rumelhart, 1992), Chapter III, §3.1.
-/

public section

open CategoryTheory Function LocallyConstant Representation Topology

namespace TauCeti.SmoothRep

universe u v v' w'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N : Subgroup G} [T2Space N]
  (hN : ∀ C : Set N, IsCompact C →
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)
  (μ : HaarMeasureWithValues A N) {U₀ : CompactOpenSubgroup N}
  (hμ : IsUnit (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact)))

section Functor

variable (h : IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * x.2)

include h in
omit [IsTopologicalGroup G] [T2Space N] in
/-- The open cell `P N`, written as `P w N` for `w = 1`. -/
private theorem isOpenEmbedding_mul_one_mul :
    IsOpenEmbedding fun x : P × N ↦ (x.1 : G) * 1 * x.2 := by simpa only [mul_one] using h

variable {Q : Subgroup G} [(N.subgroupOf Q).Normal] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] (φ : P →ₜ* M) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
  (hNQ : N ≤ Q) (hQ : Q ≤ Subgroup.normalizer (N : Set G)) (ι : M →ₜ* Q)
  (ι' : M → P) (hιι' : ∀ m, (ι' m : G) = ι m) (hι' : ∀ m, φ (ι' m) = m)
  {ψ : M →* Aˣ} (hψ : IsSmoothCharacter ψ)
  (hψδ : ∀ m, ψ m * (HaarMeasureWithValues.conjModulus A hQ U₀.isCompact
    (μ.hasUnitProOrder_of_isUnit U₀.toOpenSubgroup U₀.isCompact hμ) (ι m) * δ (ι' m)) = 1)

local notation "mk[" ρ ", " Q ", " N "]" => Coinvariants.mk (MonoidHom.comp
  (MonoidHom.comp ρ (Subgroup.subtype Q)) (Subgroup.subtype (Subgroup.subgroupOf N Q)))

/-- The class attached to the cell `P N`, in the coinvariants of `N` as a subgroup of `Q`. -/
private noncomputable def cellClassIn (X : SmoothRep.{max v w'} A P) :
    X.obj →ₗ[A] Coinvariants ((((indFunctor.{u, v, w'} A P).obj X).obj.ρ.comp Q.subtype).comp
      (N.subgroupOf Q).subtype) :=
  Coinvariants.mk _ ∘ₗ cellExtend.{u, v, w'} (isOpenEmbedding_mul_one_mul h) ∘ₗ μ.integralSection hμ

include hN hNQ in
omit [(N.subgroupOf Q).Normal] in
private theorem mk_cellExtend_eq_cellClassIn (X : SmoothRep.{max v w'} A P)
    (t : compactlySupported A N X.obj) :
    mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, Q, N]
      (cellExtend.{u, v, w'} (isOpenEmbedding_mul_one_mul h) t) =
        cellClassIn.{u, v, w'} μ hμ h X (μ.integral t) :=
  (Coinvariants.mk_comp_subtype_subgroupOf_eq_iff _ hNQ).2 <|
    (coinvariantsMk_cellExtend hN μ hμ _ t).trans (cellClass_apply μ hμ _ _)

include hN hNQ hιι' in
omit [(N.subgroupOf Q).Normal] [SeparatelyContinuousMul M] in
private theorem mk_ρ_cellExtend_eq_cellClassIn (X : SmoothRep.{max v w'} A P) (m : M)
    (t : compactlySupported A N X.obj) :
    mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, Q, N]
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ (ι m)
          (cellExtend.{u, v, w'} (isOpenEmbedding_mul_one_mul h) t)) =
      cellClassIn.{u, v, w'} μ hμ h X ((HaarMeasureWithValues.conjModulus A hQ U₀.isCompact
    (μ.hasUnitProOrder_of_isUnit U₀.toOpenSubgroup U₀.isCompact hμ) (ι m) : A) •
        X.obj.ρ (ι' m) (μ.integral t)) := by
  refine (Coinvariants.mk_comp_subtype_subgroupOf_eq_iff _ hNQ).2 ?_
  rw [coinvariantsMk_ρ_cellExtend hN μ hμ (isOpenEmbedding_mul_one_mul h) hQ (ι m)
    (m' := ι' m) (by rw [one_mul, mul_one, hιι']), Units.smul_def, ← map_smul, cellClass_apply]
  rfl

include hN hNQ hιι' hψδ in
/-- The action of `m` on the class of `x`, after the twist by `ψ`, if `ι' m` acts on `x` through
`δ`. -/
private theorem twist_ρ_cellClassIn {X : SmoothRep.{max v w'} A P} {m : M} {x y : X.obj}
    (hxy : X.obj.ρ (ι' m) x = (δ (ι' m) : A) • y) :
    ((twist ψ hψ).obj ((jacquetFunctor A (N.subgroupOf Q) ι).obj ((resFunctor A
      (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
        ((indFunctor.{u, v, w'} A P).obj X)))).obj.ρ m (cellClassIn.{u, v, w'} μ hμ h X x) =
      cellClassIn.{u, v, w'} μ hμ h X y := by
  have h₁ := mk_ρ_cellExtend_eq_cellClassIn hN μ hμ h hNQ hQ ι ι' hιι' X m
    (μ.integralSection hμ x)
  rw [μ.integral_integralSection, hxy] at h₁
  have h₂ := LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply
    (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G) ((indFunctor.{u, v, w'} A P).obj X) (ι m))
      (cellExtend.{u, v, w'} (isOpenEmbedding_mul_one_mul h) (μ.integralSection hμ x))
  have hc : (ψ m : A) * ((HaarMeasureWithValues.conjModulus A hQ U₀.isCompact
    (μ.hasUnitProOrder_of_isUnit U₀.toOpenSubgroup U₀.isCompact hμ) (ι m) : A) *
      (δ (ι' m) : A)) = 1 := by
    rw [← Units.val_mul, ← Units.val_mul, hψδ, Units.val_one]
  have h₃ : (ψ m : A) • cellClassIn.{u, v, w'} (Q := Q) μ hμ h X
      ((HaarMeasureWithValues.conjModulus A hQ U₀.isCompact
    (μ.hasUnitProOrder_of_isUnit U₀.toOpenSubgroup U₀.isCompact hμ) (ι m) : A) •
        (δ (ι' m) : A) • y) = cellClassIn.{u, v, w'} μ hμ h X y := by
    rw [← map_smul, smul_smul, smul_smul, mul_assoc, hc, one_smul]
  -- The coinvariants of the restriction agree with those in `h₁` only after unfolding
  -- `resFunctor`, so the equations are composed as terms and not by `rw`.
  exact (twist_obj_jacquetFunctor_obj_ρ_apply_mk hψ ι _ m _).trans <| (congrArg _
    ((congrArg mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, Q, N] h₂).trans h₁)).trans <|
      (Units.smul_def _ _).trans h₃

include hN hNQ in
omit [(N.subgroupOf Q).Normal] in
/-- The classes attached to the cell `P N` are natural in the inducing representation. -/
private theorem mk_indFunctor_map_cellExtend {X Y : SmoothRep.{max v w'} A P} (f : X ⟶ Y)
    (x : X.obj) :
    mk[((indFunctor.{u, v, w'} A P).obj Y).obj.ρ, Q, N] (((indFunctor.{u, v, w'} A P).map f).hom.hom
      (cellExtend.{u, v, w'} (isOpenEmbedding_mul_one_mul h) (μ.integralSection hμ x))) =
      cellClassIn.{u, v, w'} μ hμ h Y (f.hom.hom x) := by
  rw [indFunctor_map_cellExtend, mk_cellExtend_eq_cellClassIn hN μ hμ h hNQ,
    CompactOpensAddContent.integral_comp_comm, μ.integral_integralSection]
  rfl

/-- **The natural transformation attached to an open cell** `P N`, from a smooth representation `W`
of `M` to the coinvariants of `N` on `Ind_P^G (δ ⊗ W)`, twisted by `ψ`. It sends `∫ t dμ` to the
class of the function supported in `P N` with restriction `t` to `N`
(`TauCeti.SmoothRep.openCellUnit_app_hom_hom_integral`). The measure `μ` is invertible on some
compact open subgroup, and `ψ` is inverse on `M` to the product of `δ` and of the modulus of
conjugation on `N`. -/
noncomputable def openCellUnit :
    𝟭 (SmoothRep.{max v w'} A M) ⟶ twistedParabolicInd.{u, v, v', w'} A P φ hδ ⋙
      resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G) ⋙
        jacquetFunctor A (N.subgroupOf Q) ι ⋙ twist ψ hψ where
  app W := ObjectProperty.homMk <| Rep.ofHom <|
    { toLinearMap := mk[((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj.ρ, Q, N] ∘ₗ
        cellExtend.{u, v, w'} (X := (twist δ hδ).obj ((resFunctor A φ).obj W))
          (isOpenEmbedding_mul_one_mul h) ∘ₗ μ.integralSection hμ
      isIntertwining' m := LinearMap.ext fun x ↦ by
        have hxy : ((twist δ hδ).obj ((resFunctor A φ).obj W)).obj.ρ (ι' m) x =
            (δ (ι' m) : A) • W.obj.ρ m x :=
          (twist_obj_resFunctor_obj_ρ_apply hδ φ W (ι' m) x).trans <| by
            rw [hι', Units.smul_def]
        exact (twist_ρ_cellClassIn hN μ hμ h hNQ hQ ι ι' hιι' hψ hψδ hxy).symm }
  naturality W W' g := hom_ext_apply fun x ↦ by
    let V := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W
    let V' := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W'
    let F := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).map g
    let i : Q →ₜ* G := ⟨Q.subtype, continuous_subtypeVal⟩
    have h₁ := mk_indFunctor_map_cellExtend (Q := Q) hN μ hμ h hNQ
      ((twist δ hδ).map ((resFunctor A φ).map g)) x
    have h₂ : ((twist δ hδ).map ((resFunctor A φ).map g)).hom.hom x = g.hom.hom x :=
      twist_map_resFunctor_map_hom_hom_apply hδ φ g x
    have h₃ (f : V.obj) :
        ((resFunctor A i ⋙ jacquetFunctor A (N.subgroupOf Q) ι ⋙ twist ψ hψ).map F).hom.hom
          (mk[V.obj.ρ, Q, N] f) = mk[V'.obj.ρ, Q, N] (F.hom.hom f) :=
      (twist_map_jacquetFunctor_map_hom_hom_apply_mk hψ ι ((resFunctor A i).map F) f).trans <|
        congrArg mk[V'.obj.ρ, Q, N] <|
          (congrArg (fun k ↦ k.hom f) (resFunctor_map_hom i F)).trans
            (Rep.resMap_hom_apply _ F.hom f)
    exact ((h₃ _).trans (h₁.trans (congrArg (cellClassIn.{u, v, w'} μ hμ h
      ((twist δ hδ).obj ((resFunctor A φ).obj W'))) h₂))).symm

/-- **The characterisation of `openCellUnit`.** Let `f` be a vector of `Ind_P^G (δ ⊗ W)` that
vanishes outside the cell `P N`, and let its restriction `t` to `N` have compact support. Then the
natural transformation sends `∫ t dμ` to the class of `f`. -/
theorem openCellUnit_app_hom_hom_integral (W : SmoothRep.{max v w'} A M)
    {f : ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj}
    (hf : ∀ g, (∀ (p : P) (n : N), (p : G) * n ≠ g) → f.val.val g = 0)
    (t : compactlySupported A N W.obj) (ht : ∀ n : N, f.val.val n = t.val n) :
    ((openCellUnit.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ).app W).hom.hom
        (μ.integral t) =
      Coinvariants.mk (((resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
        ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W)).obj.ρ.comp
          (N.subgroupOf Q).subtype) f := by
  let X := (twist δ hδ).obj ((resFunctor A φ).obj W)
  have hfe : f = cellExtend.{u, v, w'} (X := X) (isOpenEmbedding_mul_one_mul h) t :=
    indFunctor_obj_ext_of_forall_mul_mul_ne (w := 1) (X := X)
      (fun g hg ↦ hf g fun p n ↦ by simpa only [mul_one] using hg p n)
      (fun g hg ↦ cellExtend_apply_eq_zero _ _ hg) fun n ↦
        ((congrArg f.val.val (one_mul (n : G))).trans (ht n)).trans
          (cellExtend_apply_mul (X := X) (isOpenEmbedding_mul_one_mul h) t n).symm
  exact (mk_cellExtend_eq_cellClassIn hN μ hμ h hNQ X t).symm.trans
    (congrArg mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, Q, N] hfe.symm)

include hN hNQ in
omit [(N.subgroupOf Q).Normal] in
private theorem cellClassIn_injective (X : SmoothRep.{max v w'} A P) :
    Injective (cellClassIn.{u, v, w'} (Q := Q) μ hμ h X) :=
  fun x y hxy ↦ cellClass_injective hN μ hμ (isOpenEmbedding_mul_one_mul h) <| by
    rw [cellClass_apply, cellClass_apply]
    exact (Coinvariants.mk_comp_subtype_subgroupOf_eq_iff _ hNQ).1 hxy

include h in
omit [T2Space N] [SeparatelyContinuousMul M] in
/-- Every locally constant function `t : N → W` with compact support is the restriction to `N` of a
vector of `Ind_P^G (δ ⊗ W)` that vanishes outside the cell `P N`. -/
theorem exists_twistedParabolicInd_obj_apply_eq (W : SmoothRep.{max v w'} A M)
    (t : compactlySupported A N W.obj) :
    ∃ f : ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj,
      (∀ g, (∀ (p : P) (n : N), (p : G) * n ≠ g) → f.val.val g = 0) ∧
        IsCompact (coindSupport f.val) ∧ ∀ n : N, f.val.val n = t.val n := by
  have h' := isOpenEmbedding_mul_one_mul h
  let X := (twist δ hδ).obj ((resFunctor A φ).obj W)
  exact ⟨cellExtend.{u, v, w'} (X := X) h' t, fun g hg ↦ cellExtend_apply_eq_zero (X := X) h' t
    fun p n ↦ by simpa only [mul_one] using hg p n,
    isCompact_coindSupport_cellExtend (X := X) h' t,
    fun n ↦ (congrArg _ (one_mul (n : G))).symm.trans
      (cellExtend_apply_mul (X := X) h' t n)⟩

include h in
omit [T2Space N] [SeparatelyContinuousMul M] in
/-- The restriction to `N` of a vector of `Ind_P^G (δ ⊗ W)` with compact support modulo `P` that
vanishes outside the cell `P N` is locally constant with compact support. -/
theorem exists_compactlySupported_forall_apply_eq (W : SmoothRep.{max v w'} A M)
    {f : ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj}
    (hf : ∀ g, (∀ (p : P) (n : N), (p : G) * n ≠ g) → f.val.val g = 0)
    (hfc : IsCompact (coindSupport f.val)) :
    ∃ t : compactlySupported A N W.obj, ∀ n : N, f.val.val n = t.val n := by
  have h' := isOpenEmbedding_mul_one_mul h
  let X := (twist δ hδ).obj ((resFunctor A φ).obj W)
  obtain ⟨t, rfl⟩ := exists_cellExtend_eq (X := X) h' (f := f)
    (fun g hg ↦ hf g fun p n ↦ by simpa only [mul_one] using hg p n) hfc
  exact ⟨t, fun n ↦ (congrArg _ (one_mul (n : G))).symm.trans
    (cellExtend_apply_mul (X := X) h' t n)⟩

/-- **The natural transformation attached to an open cell is injective**, for every smooth
representation `W` of `M`. -/
theorem mono_openCellUnit_app (W : SmoothRep.{max v w'} A M) :
    Mono ((openCellUnit.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ).app W) :=
  (mono_iff_injective _).2
    (cellClassIn_injective.{u, v, w'} hN μ hμ h hNQ
      ((twist δ hδ).obj ((resFunctor A φ).obj W)))

/-- **The image of `openCellUnit`** consists of the classes of the vectors of `Ind_P^G (δ ⊗ W)` that
vanish outside the cell `P N` and have compact support modulo `P`. -/
theorem exists_openCellUnit_app_hom_hom_eq_iff (W : SmoothRep.{max v w'} A M)
    {y : Coinvariants (((resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
      ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W)).obj.ρ.comp
        (N.subgroupOf Q).subtype)} :
    (∃ x, ((openCellUnit.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ).app
        W).hom.hom x = y) ↔
      ∃ f : ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj,
        (∀ g, (∀ (p : P) (n : N), (p : G) * n ≠ g) → f.val.val g = 0) ∧
          IsCompact (coindSupport f.val) ∧ Coinvariants.mk _ f = y := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, hf, hfc, hft⟩ :=
      exists_twistedParabolicInd_obj_apply_eq.{u, v, v', w'} h φ hδ W (μ.integralSection hμ x)
    exact ⟨f, hf, hfc, (openCellUnit_app_hom_hom_integral.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι'
      hιι' hι' hψ hψδ W hf _ hft).symm.trans (congrArg _ (μ.integral_integralSection hμ x))⟩
  · rintro ⟨f, hf, hfc, rfl⟩
    obtain ⟨t, ht⟩ := exists_compactlySupported_forall_apply_eq.{u, v, v', w'} h φ hδ W hf hfc
    exact ⟨μ.integral t, openCellUnit_app_hom_hom_integral.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι'
      hιι' hι' hψ hψδ W hf t ht⟩

/-- **The case `P = G`**, where `N` is trivial: the natural transformation is inverse to the
evaluation at `1`, up to the volume of `N`. If this volume is `1`, it sends `f 1` to the class of
`f`. -/
theorem openCellUnit_app_hom_hom_smul_apply_one (hP : P = ⊤)
    (W : SmoothRep.{max v w'} A M) (f : ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj) :
    ((openCellUnit.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ).app W).hom.hom
        (μ (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact) • f.val.val 1) =
      Coinvariants.mk (((resFunctor A (⟨Q.subtype, continuous_subtypeVal⟩ : Q →ₜ* G)).obj
        ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W)).obj.ρ.comp
          (N.subgroupOf Q).subtype) f := by
  subst hP
  have hN₁ (n : N) : n = 1 := congrArg Prod.snd <| h.injective
    (a₁ := (⟨(n : G)⁻¹, Subgroup.mem_top _⟩, n)) (a₂ := 1)
      ((inv_mul_cancel (n : G)).trans (mul_one 1).symm)
  let x : W.obj := f.val.val 1
  let K := U₀.toOpenSubgroup.toCompactOpens U₀.isCompact
  let t : compactlySupported A N W.obj :=
    ⟨compactOpenIndicator K x, compactOpenIndicator_mem_compactlySupported K x⟩
  have ht (n : N) : f.val.val n = t.val n := by
    rw [hN₁ n, Subgroup.coe_one]
    exact (compactOpenIndicator_of_mem (OpenSubgroup.mem_toCompactOpens.2 (one_mem _)) x).symm
  have h₁ := openCellUnit_app_hom_hom_integral.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι'
    hψ hψδ W (fun g hg ↦ (hg ⟨g, Subgroup.mem_top g⟩ 1 (mul_one g)).elim) t ht
  have h₂ : μ.integral t = μ K • x := CompactOpensAddContent.integral_compactOpenIndicator _ _ _
  exact (congrArg _ h₂.symm).trans h₁

/-- For `P = G`, the natural transformation attached to the cell is an isomorphism. -/
theorem isIso_openCellUnit_app (hP : P = ⊤) (W : SmoothRep.{max v w'} A M) :
    IsIso ((openCellUnit.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ).app W) := by
  have := mono_openCellUnit_app.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ W
  have : Epi ((openCellUnit.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ).app W) :=
    (epi_iff_surjective _).2 fun y ↦ by
      obtain ⟨f, rfl⟩ := Coinvariants.mk_surjective _ y
      exact ⟨_, openCellUnit_app_hom_hom_smul_apply_one.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι'
        hιι' hι' hψ hψδ hP W f⟩
  exact isIso_of_mono_of_epi _

/-- **The natural transformation attached to an open cell is not surjective** if `W` and `N` are
nontrivial and some `w ∈ G` conjugates `N` into the kernels of `φ` and `δ`. Such an element lies
outside the cell, and the evaluation at `w` is a nonzero linear map from the coinvariants of `N` to
`W` that vanishes on the image. -/
theorem not_epi_openCellUnit_app [Nontrivial N] {w : G}
    (hwN : ∀ n : N, ∃ p : P, (p : G) = w * n * w⁻¹ ∧ φ p = 1 ∧ δ p = 1)
    (W : SmoothRep.{max v w'} A M) [Nontrivial W.obj] :
    ¬ Epi ((openCellUnit.{u, v, v', w'} hN μ hμ h φ hδ hNQ hQ ι ι' hιι' hι' hψ hψδ).app W) := by
  intro he
  -- If `w = p n₀`, then `n₀ N n₀⁻¹` lies in `P`, so that `N` is trivial.
  have hw (p : P) (n₀ : N) : (p : G) * n₀ ≠ w := fun hpn ↦ by
    obtain ⟨n, hn⟩ := exists_ne (1 : N)
    obtain ⟨p', hp', -⟩ := hwN n
    have e : ((p⁻¹ * p' * p : P), (1 : N)) = ((1 : P), n₀ * n * n₀⁻¹) := h.injective <| by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_one, hp', ← hpn]
      group
    exact hn (conj_eq_one_iff.1 (congrArg Prod.snd e).symm)
  have hs := (epi_iff_surjective _).1 he
  let V := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W
  -- Evaluation at `w` is invariant under `N`.
  let ev : V.obj →ₗ[A] W.obj :=
    { toFun f := f.val.val w
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hev (n : N) (f : V.obj) : ev (V.obj.ρ n f) = ev f := by
    obtain ⟨p, hp, hφp, hδp⟩ := hwN n
    have h₁ : w * n = p * w := by rw [hp, inv_mul_cancel_right]
    refine (twistedParabolicInd_obj_ρ_apply_val_val φ hδ W n f w).trans ?_
    rw [h₁, twistedParabolicInd_obj_apply_mul, hφp, hδp, map_one, one_smul]
    rfl
  let L : Coinvariants (V.obj.ρ.comp N.subtype) →ₗ[A] W.obj :=
    Coinvariants.lift _ ev fun n ↦ LinearMap.ext fun f ↦ hev n f
  -- A vector of the induced representation that does not vanish at `w`.
  obtain ⟨x, hx⟩ := exists_ne (0 : W.obj)
  obtain ⟨t, ht⟩ : ∃ t : compactlySupported A N W.obj, t.val 1 = x := by
    refine ⟨⟨compactOpenIndicator (U₀.toOpenSubgroup.toCompactOpens U₀.isCompact) x,
      compactOpenIndicator_mem_compactlySupported _ _⟩, ?_⟩
    exact compactOpenIndicator_of_mem (OpenSubgroup.mem_toCompactOpens.2 (one_mem _)) x
  obtain ⟨f, -, -, hft⟩ := exists_twistedParabolicInd_obj_apply_eq.{u, v, v', w'} h φ hδ W t
  have hfw : ev (V.obj.ρ w⁻¹ f) = x :=
    (twistedParabolicInd_obj_ρ_apply_val_val φ hδ W w⁻¹ f w).trans <| by
      rw [mul_inv_cancel, ← ht, ← hft 1, Subgroup.coe_one]
  obtain ⟨y, hy⟩ := hs (Coinvariants.mk _ (V.obj.ρ w⁻¹ f))
  obtain ⟨f', hf', -, hf'y⟩ := (exists_openCellUnit_app_hom_hom_eq_iff.{u, v, v', w'} hN μ hμ h φ
    hδ hNQ hQ ι ι' hιι' hι' hψ hψδ W).1 ⟨y, rfl⟩
  have h₂ := (Coinvariants.mk_comp_subtype_subgroupOf_eq_iff V.obj.ρ hNQ).1 (hf'y.trans hy)
  have h₃ : ev f' = ev (V.obj.ρ w⁻¹ f) := congrArg L h₂
  exact hx (hfw.symm.trans (h₃.symm.trans (hf' w hw)))

end Functor

end TauCeti.SmoothRep
