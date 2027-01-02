/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.BigCell
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized
public import TauCeti.RepresentationTheory.Smooth.Twist.Res
import TauCeti.Algebra.Homology.Ext.Realization
import TauCeti.LinearAlgebra.Dimension.Prod
import TauCeti.RepresentationTheory.Smooth.Center.Ext
import TauCeti.RepresentationTheory.Smooth.Jacquet.Twist

/-!
# The Jacquet module of a parabolically induced representation: one open big cell

Let `P = M ⋉ N` be a subgroup of a topological group `G`, such that `G ⧸ P` is compact and the
complement of `P` is an open big cell `P w N` (`Subgroup.HasOpenBigCell`). Suppose that `w`
normalizes `M`, and let `α m = w m w⁻¹`. This is the situation of a Borel subgroup in a `p`-adic
group of semisimple rank one, such as `GL₂`. Suppose that `N` is a directed union of compact open
subgroups whose pro-orders are invertible in the coefficient ring `A`.

Suppose also that `N` is nonarchimedean, that conjugation by the elements of `P` has modulus in the
powers of a natural number `q > 1` on `N`, and that `α` inverts the modulus. For a unit `r` of `A`
with `r² = q`, there is an exact sequence of smooth representations of `M`, natural in `W`,

`0 → W^α → r_P(i_P^G W) → W → 0`,

for the functors `i_P^G` and `r_P` normalized with `r`. Here `W^α` is the restriction of `W` along
`α`, the second map is the counit `[f] ↦ f 1` of normalized Frobenius reciprocity, and the first one
sends `x` to the class of a function supported on the big cell. This is the geometric lemma for the
two double cosets `P` and `P w N` of `P` in `G`.

The computation is done for parabolic induction twisted by any smooth character `δ` of `P` that is
trivial on `N`, if `q` is a unit in `A`; then the kernel is a twist of `W^α`. For `δ = 1` this is
the sequence for the unnormalized functors, with kernel `δ_P ⊗ W^α`.

For a smooth character `χ` of `M` the normalized sequence is `0 → χ ∘ α → r_P(i_P^G χ) → χ → 0`. If
`χ t - χ (α t)` is a unit for some central element `t` of `M`, then `Ext` between the two characters
vanishes and the sequence splits. If `M` is commutative, this holds over a field if `χ ∘ α ≠ χ`.

## Main definitions

* `TauCeti.SmoothRep.twistedBigCellHom`: the natural transformation from a twist of `W^α` to the
  twist by `(δ|_M)⁻¹` of the Jacquet module of the representation induced from `δ ⊗ W`.
* `TauCeti.SmoothRep.normalizedBigCellHom`: the natural transformation from `W^α` to the normalized
  Jacquet module of the normalized induced representation.

## Main results

* `TauCeti.SmoothRep.shortExact_twistedBigCellHom_counit`,
  `TauCeti.SmoothRep.shortExact_normalizedBigCellHom_counit`: the exact sequences.
* `TauCeti.SmoothRep.finrank_normalizedJacquetFunctor_normalizedParabolicInd_of_hasOpenBigCell`: if
  `W` is free over a nontrivial ring, then the rank of `r_P(i_P^G W)` is twice the rank of `W`.
* `TauCeti.SmoothRep.nonempty_whittakerCoinvariants_normalizedParabolicInd_linearEquiv_of_hasOpenBigCell`:
  for a smooth character `ψ` of `N` such that `ψ n - 1` is a unit for some `n`, the Whittaker
  coinvariants of `i_P^G W` are a copy of the module of `W`.
* `TauCeti.SmoothRep.shortExact_normalizedBigCellHom_counit_smoothRep`: the exact sequence for a
  smooth character of `M`.
* `TauCeti.SmoothRep.nonempty_splitting_normalizedBigCellHom_counit_smoothRep_of_isUnit_sub`,
  `TauCeti.SmoothRep.nonempty_splitting_normalizedBigCellHom_counit_smoothRep_of_ne`: the splitting
  of this sequence for a regular character.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for `GL(2)`*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §9.3 (Restriction-Induction Lemma).
* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §2.12.
-/

public section

open CategoryTheory Representation

namespace TauCeti.SmoothRep

universe u v v' w'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {P N U : Subgroup G} {w : G}

-- The class of a vector of a representation `ρ` of `G` in the coinvariants of `N`, for `N` seen as
-- a subgroup of `P`.
local notation "mk[" ρ ", " P ", " N "]" => Coinvariants.mk (MonoidHom.comp
  (MonoidHom.comp ρ (Subgroup.subtype P)) (Subgroup.subtype (Subgroup.subgroupOf N P)))

variable [(N.subgroupOf P).Normal] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M]

variable [NonarchimedeanGroup N] [WeaklyLocallyCompactSpace N]
  (h : P.HasOpenBigCell N w) (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N))
  (hc : IsCompact (U : Set G))
  (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
  (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (hmod : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
  {a : Aˣ} (ha : (a : A) = q) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
  (α : M →ₜ* M) (hα : ∀ m, w * ι m = ι (α m) * w) {χ : M →* Aˣ} (hχ : IsSmoothCharacter χ)
  (hχδ : ∀ m, χ m * δ (ι m) = N.modulusChar hP hq hmod a (ι m) * δ (ι (α m)))

omit [(N.subgroupOf P).Normal] [SeparatelyContinuousMul M] in
include ha hα in
private theorem coinvariantsMk_subgroupOf_ρ_cellSection {X : SmoothRep.{max v w'} A P}
    (m : M) (x : X.obj) :
    mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, P, N]
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ (ι m) (cellSection h hUN ho hc x)) =
      mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, P, N] (cellSection h hUN ho hc
        ((N.modulusChar hP hq hmod a (ι m) : A) • X.obj.ρ (ι (α m)) x)) := by
  obtain ⟨k, hk⟩ := hmod (ι m)
  have key := coinvariantsMk_ρ_cellSection h hUN ho hc (hP (ι m).property) (hα m) ha hk x
  rw [Units.smul_def, ← map_smul, ← map_smul] at key
  rw [Subgroup.modulusChar_apply_of_conjModulus_eq hP hq hmod a hk]
  exact (Coinvariants.mk_comp_subtype_subgroupOf_eq_iff _ h.le).2 key

include hι ha hα hχδ in
private theorem twist_ρ_coinvariantsMk_cellSection (W : SmoothRep.{max v w'} A M)
    {X : SmoothRep.{max v w'} A P} (e : W.obj →ₗ[A] X.obj)
    (he : ∀ p x, X.obj.ρ p (e x) = e ((δ p : A) • W.obj.ρ (φ p) x)) (m : M) (x : W.obj) :
    ((twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).obj
      ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resFunctor A
        (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
          ((indFunctor.{u, v, w'} A P).obj X)))).obj.ρ m
            (mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, P, N] (cellSection h hUN ho hc (e x))) =
      mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, P, N]
        (cellSection h hUN ho hc (e ((χ m : A) • W.obj.ρ (α m) x))) := by
  have hχ' : (((δ.comp (ι : M →* P))⁻¹ m * (N.modulusChar hP hq hmod a (ι m) * δ (ι (α m))) :
      Aˣ) : A) = χ m :=
    congrArg Units.val <| inv_mul_eq_iff_eq_mul.2 <| by
      rw [← hχδ, mul_comm, MonoidHom.comp_apply, MonoidHom.coe_ofClass]
  -- Both sides are multiples of the class of the cell section of `e (W.ρ (α m) x)`.
  have key : (((δ.comp (ι : M →* P))⁻¹ m : Aˣ) : A) •
      mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, P, N] (cellSection h hUN ho hc
        ((N.modulusChar hP hq hmod a (ι m) : A) • X.obj.ρ (ι (α m)) (e x))) =
      mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, P, N]
        (cellSection h hUN ho hc (e ((χ m : A) • W.obj.ρ (α m) x))) := by
    rw [he, hι, ← hχ']
    simp only [Units.val_mul, map_smul, smul_smul]
  -- In the restriction to `P`, the element `ι m` acts as in the representation of `G`.
  have hres := LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply
    (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ((indFunctor.{u, v, w'} A P).obj X) (ι m))
      (cellSection h hUN ho hc (e x))
  -- The coinvariants of the restriction agree with those in `key` only after unfolding
  -- `resFunctor`, so the equations are composed as terms and not by `rw`.
  exact (twist_obj_jacquetFunctor_obj_ρ_apply_mk _ ι _ m _).trans <| (congrArg _
    ((congrArg mk[((indFunctor.{u, v, w'} A P).obj X).obj.ρ, P, N] hres).trans
      (coinvariantsMk_subgroupOf_ρ_cellSection h hUN ho hc ι hP hq hmod ha α hα m (e x)))).trans <|
        (Units.smul_def _ _).trans key

/-- **The big cell in the Jacquet module of a twisted induced representation.** The natural
transformation sends a vector `x` of `W` to the class of the cell section `f_{U,x}`. Its source is
the twist of `W^α` by the character `χ = δ_P · (δ ∘ α) / δ` of `M`, where `δ_P` takes values in the
powers of the unit `a = q`, and `U` is a fixed compact open subgroup of `N`. Its target is the twist
by `(δ|_M)⁻¹` of the `N`-coinvariants of the representation induced from `δ ⊗ W`. If `N` is the
kernel of `φ` and `δ` is trivial on `N`, this is the left adjoint of induction twisted by `δ`
(`twistedJacquetAdjunction`), applied to that representation. -/
noncomputable def twistedBigCellHom :
    resFunctor.{max v w'} A α ⋙ twist χ hχ ⟶ twistedParabolicInd.{u, v, v', w'} A P φ hδ ⋙
      resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
        jacquetFunctor A (N.subgroupOf P) ι ⋙
          twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv where
  app W := ObjectProperty.homMk <| Rep.ofHom <|
    { toLinearMap := mk[((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj.ρ, P, N] ∘ₗ
        cellSection (X := (twist δ hδ).obj ((resFunctor A φ).obj W)) h hUN ho hc
      isIntertwining' m := LinearMap.ext fun x ↦ by
        -- `h₁` and `h₂` are the actions on `x` and on its class. The equations are composed as
        -- terms, since the coinvariants agree only after unfolding `resFunctor`. Restriction and
        -- twist keep the module, so the identity of `W` is a map to the inducing representation.
        have h₁ : ((resFunctor A α ⋙ twist χ hχ).obj W).obj.ρ m x =
            (χ m : A) • W.obj.ρ (α m) x :=
          (twist_obj_resFunctor_obj_ρ_apply hχ α W m x).trans (Units.smul_def _ _)
        have h₂ := twist_ρ_coinvariantsMk_cellSection h hUN ho hc φ ι hι hP hq hmod ha hδ α hα hχδ W
          (X := (twist δ hδ).obj ((resFunctor A φ).obj W)) LinearMap.id
            (fun p y ↦ (twist_obj_resFunctor_obj_ρ_apply hδ φ W p y).trans (Units.smul_def _ _)) m x
        refine Eq.trans ?_ h₂.symm
        exact congrArg (mk[((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj.ρ, P, N] ∘ₗ
          cellSection (X := (twist δ hδ).obj ((resFunctor A φ).obj W)) h hUN ho hc) h₁ }
  naturality W W' g := hom_ext_apply fun x ↦ by
    -- Cell sections are natural (`h₁`), twists and restrictions keep the linear map of `g` (`h₂`
    -- and `h₃`), and the Jacquet functor acts on representatives (`h₄`). The types in these
    -- equations agree only after unfolding the functors, so they are composed as terms and not by
    -- `rw`.
    let V := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W
    let V' := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W'
    have h₁ := indFunctor_map_cellSection h hUN ho hc ((twist δ hδ).map ((resFunctor A φ).map g)) x
    have h₂ : ((twist δ hδ).map ((resFunctor A φ).map g)).hom.hom x = g.hom.hom x :=
      twist_map_resFunctor_map_hom_hom_apply hδ φ g x
    let F := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).map g
    let i : P →ₜ* G := ⟨P.subtype, continuous_subtypeVal⟩
    have h₃ : ((resFunctor A α ⋙ twist χ hχ).map g).hom.hom x = g.hom.hom x :=
      twist_map_resFunctor_map_hom_hom_apply hχ α g x
    have h₄ (f : V.obj) :
        ((resFunctor A i ⋙ jacquetFunctor A (N.subgroupOf P) ι ⋙
          twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).map F).hom.hom
            (mk[V.obj.ρ, P, N] f) = mk[V'.obj.ρ, P, N] (F.hom.hom f) :=
      (twist_map_jacquetFunctor_map_hom_hom_apply_mk (hδ.comp ι.continuous).inv ι
        ((resFunctor A i).map F) f).trans <|
          congrArg mk[V'.obj.ρ, P, N] <|
            (congrArg (fun k ↦ k.hom f) (resFunctor_map_hom i F)).trans
              (Rep.resMap_hom_apply _ F.hom f)
    exact (congrArg (fun y ↦ mk[V'.obj.ρ, P, N] (cellSection
      (X := (twist δ hδ).obj ((resFunctor A φ).obj W')) h hUN ho hc y)) h₃).trans <|
        (congrArg mk[V'.obj.ρ, P, N]
          (h₁.trans (congrArg (cellSection h hUN ho hc) h₂))).symm.trans (h₄ _).symm

/-- The morphism `twistedBigCellHom` sends `x` to the class of the cell section `f_{U,x}`. -/
theorem twistedBigCellHom_app_hom_hom_apply (W : SmoothRep.{max v w'} A M) (x : W.obj) :
    ((twistedBigCellHom h hUN ho hc φ ι hι hP hq hmod ha hδ α hα hχ hχδ).app W).hom.hom x =
      Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W)).obj.ρ.comp
          (N.subgroupOf P).subtype)
        (cellSection (X := (twist δ hδ).obj ((resFunctor A φ).obj W)) h hUN ho hc x) :=
  (rfl)

variable (hN : N.subgroupOf P = (φ : P →* M).ker) (hδN : ∀ n ∈ N.subgroupOf P, δ n = 1)

/-- The counit vanishes on the classes from the big cell, since cell sections vanish at `1`. -/
private theorem twistedJacquetAdjunction_counit_app_twistedBigCellHom_app_apply
    (W : SmoothRep.{max v w'} A M) (x : W.obj) :
    ((twistedJacquetAdjunction.{u, v, v', w'} A φ ι hι hN hδ hδN).counit.app W).hom.hom
      (((twistedBigCellHom.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod ha hδ α hα hχ hχδ).app
        W).hom.hom x) = 0 := by
  rw [twistedBigCellHom_app_hom_hom_apply]
  -- The value at `1` is a vector of the twisted restriction of `W`, whose module is that of `W` by
  -- unfolding `twist` and `resFunctor`.
  exact (twistedJacquetAdjunction_counit_app_hom_hom_apply_mk φ ι hι hN hδ hδN W _).trans
    (cellSection_apply_one h hUN ho hc _)

/-- The classes from the big cell are in the kernel of the counit, since cell sections vanish at
`1`. -/
@[reassoc (attr := simp)]
theorem twistedBigCellHom_app_comp_counit_app (W : SmoothRep.{max v w'} A M) :
    (twistedBigCellHom.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod ha hδ α hα hχ hχδ).app W ≫
      (twistedJacquetAdjunction.{u, v, v', w'} A φ ι hι hN hδ hδN).counit.app W = 0 :=
  hom_ext_apply fun x ↦ by
    rw [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
      ObjectProperty.zero_hom, Rep.zero_hom, IntertwiningMap.coe_zero, Pi.zero_apply]
    exact twistedJacquetAdjunction_counit_app_twistedBigCellHom_app_apply h hUN ho hc φ ι hι hP hq
      hmod ha hδ α hα hχ hχδ hN hδN W x

variable {κ : Type*} {K : κ → Subgroup G} (hK : Directed (· ≤ ·) K) (hNK : N = ⨆ i, K i)
  (hKo : ∀ i, IsOpen ((K i).subgroupOf N : Set N)) (hKc : ∀ i, IsCompact (K i : Set G))
  (hKA : ∀ i, HasUnitProOrder A (K i)) [Nonempty κ]

include hK hNK hKo hKc hKA in
/-- **The Jacquet module of a twisted induced representation**, for one open big cell: if `G ⧸ P` is
compact and `N` is a directed union of compact open subgroups of invertible pro-order, then the
classes from the big cell and the counit of twisted Frobenius reciprocity form a short exact
sequence. -/
theorem shortExact_twistedBigCellHom_counit [CompactSpace (G ⧸ P)] (W : SmoothRep.{max v w'} A M) :
    (ShortComplex.mk _ _ (twistedBigCellHom_app_comp_counit_app.{u, v, v', w'} h hUN ho hc φ ι hι
      hP hq hmod ha hδ α hα hχ hχδ hN hδN W)).ShortExact := by
  set V := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W
  -- The coinvariants in `hcounit` and `hcell` are those of the restriction of `V` to `P`. They
  -- agree with those of `V.obj.ρ.comp P.subtype` after unfolding `resFunctor`, so the equations
  -- are composed as terms and not by `rw`.
  have hcounit := twistedJacquetAdjunction_counit_app_hom_hom_apply_mk φ ι hι hN hδ hδN W
  have hcell := twistedBigCellHom_app_hom_hom_apply h hUN ho hc φ ι hι hP hq hmod ha hδ α hα hχ
    hχδ W
  refine .mk' ((exact_iff_function_exact _).2 fun y ↦ ⟨fun hy ↦ ?_, ?_⟩)
    ((mono_iff_injective _).2 ?_) ((epi_iff_surjective _).2 fun x ↦ ?_)
  · obtain ⟨f, rfl⟩ := Coinvariants.mk_surjective _ y
    obtain ⟨x, hx⟩ := exists_coinvariantsMk_cellSection_eq h hK hNK hKo hKc hKA hUN ho hc
      (isClosed_coindSupport_of_mem_smoothVectors f.property).isCompact
        ((hcounit f).symm.trans hy)
    exact ⟨x, (hcell x).trans
      ((Coinvariants.mk_comp_subtype_subgroupOf_eq_iff V.obj.ρ h.le).2 hx)⟩
  · rintro ⟨x, rfl⟩
    exact twistedJacquetAdjunction_counit_app_twistedBigCellHom_app_apply h hUN ho hc φ ι hι hP hq
      hmod ha hδ α hα hχ hχδ hN hδN W x
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    have hx' := (hcell x).symm.trans (hx.trans (map_zero mk[V.obj.ρ, P, N]).symm)
    exact (coinvariantsMk_cellSection_eq_zero_iff h hK hNK hKc hKA hUN ho hc).1 <|
      ((Coinvariants.mk_comp_subtype_subgroupOf_eq_iff V.obj.ρ h.le).1 hx').trans (map_zero _)
  · exact ⟨_, (hcounit (V.obj.ρ w _)).trans (ρ_weyl_cellSection_apply_one
      (X := (twist δ hδ).obj ((resFunctor A φ).obj W)) h hUN ho hc x)⟩

/-! ### The normalized sequence -/

variable {r : Aˣ} (hr : (r : A) ^ 2 = q)
  (hinv : ∀ m, N.conjModulus (Subgroup.inclusion hP (ι (α m))) =
    (N.conjModulus (Subgroup.inclusion hP (ι m)))⁻¹)

omit [SeparatelyContinuousMul M] [(N.subgroupOf P).Normal] in
include hinv in
/-- If `α` inverts the modulus of conjugation on `N`, then the trivial character of `M` satisfies
the condition on `χ` in `twistedBigCellHom` for `δ = N.modulusChar hP hq hmod r` and `a = r ^ 2`. -/
theorem one_apply_mul_modulusChar_eq (m : M) :
    (1 : M →* Aˣ) m * N.modulusChar hP hq hmod r (ι m) =
      N.modulusChar hP hq hmod (r ^ 2) (ι m) * N.modulusChar hP hq hmod r (ι (α m)) := by
  obtain ⟨k, hk⟩ := hmod (ι m)
  have hk' : N.conjModulus (Subgroup.inclusion hP (ι (α m))) = (q : ℚ≥0) ^ (-k) := by
    rw [hinv, hk, zpow_neg]
  rw [Subgroup.modulusChar_apply_of_conjModulus_eq hP hq hmod _ hk,
    Subgroup.modulusChar_apply_of_conjModulus_eq hP hq hmod _ hk,
    Subgroup.modulusChar_apply_of_conjModulus_eq hP hq hmod _ hk', one_apply]
  group

/-- **The big cell in the Jacquet module of a normalized induced representation**: the natural
transformation `W^α → r_P(i_P^G W)` that sends `x` to the class of the cell section `f_{U,x}`, for a
fixed compact open subgroup `U` of `N`. Here `r² = q`, and `α` inverts the modulus of conjugation on
`N`. -/
noncomputable def normalizedBigCellHom :
    resFunctor.{max v w'} A α ⟶ normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r ⋙
      resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
        normalizedJacquetFunctor A ι hP hq hmod r :=
  (resFunctor A α).rightUnitor.inv ≫ Functor.whiskerLeft (resFunctor A α) twistOneIso.inv ≫
    twistedBigCellHom.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod (a := r ^ 2)
      ((Units.val_pow_eq_pow_val r 2).trans hr)
        (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) α hα isSmoothCharacter_one
          (one_apply_mul_modulusChar_eq ι hP hq hmod α hinv)

/-- The morphism `normalizedBigCellHom` is `twistedBigCellHom` for the character
`δ = N.modulusChar hP hq hmod r`, with the trivial twist removed from its source. -/
theorem normalizedBigCellHom_def :
    normalizedBigCellHom.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod α hα hr hinv =
      (resFunctor A α).rightUnitor.inv ≫ Functor.whiskerLeft (resFunctor A α) twistOneIso.inv ≫
        twistedBigCellHom.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod (a := r ^ 2)
          ((Units.val_pow_eq_pow_val r 2).trans hr)
            (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) α hα isSmoothCharacter_one
              (one_apply_mul_modulusChar_eq ι hP hq hmod α hinv) :=
  (rfl)

/-- The morphism `normalizedBigCellHom` sends `x` to the class of the cell section `f_{U,x}`. -/
theorem normalizedBigCellHom_app_hom_hom_apply (W : SmoothRep.{max v w'} A M) (x : W.obj) :
    ((normalizedBigCellHom.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod α hα hr hinv).app
        W).hom.hom x =
      Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W)).obj.ρ.comp
          (N.subgroupOf P).subtype)
        (cellSection (X := (twist _ (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r)).obj
          ((resFunctor A φ).obj W)) h hUN ho hc x) := by
  rw [normalizedBigCellHom_def]
  -- The components of the inverses of `rightUnitor` and `twistOneIso` are the identity of the
  -- module of `W`. The modules of the functors in between agree with it only after unfolding
  -- `resFunctor` and `twist`, so this reduction is left to unfolding and not done by `rw`.
  exact twistedBigCellHom_app_hom_hom_apply h hUN ho hc φ ι hι hP hq hmod
    ((Units.val_pow_eq_pow_val r 2).trans hr) (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r)
      α hα isSmoothCharacter_one (one_apply_mul_modulusChar_eq ι hP hq hmod α hinv) W x

variable (hmodN : ∀ p : P, (p : G) ∈ N → N.conjModulus (Subgroup.inclusion hP p) = 1)

/-- The classes from the big cell are in the kernel of the counit of normalized Frobenius
reciprocity. -/
@[reassoc (attr := simp)]
theorem normalizedBigCellHom_app_comp_counit_app (W : SmoothRep.{max v w'} A M) :
    (normalizedBigCellHom.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod α hα hr hinv).app W ≫
      (normalizedJacquetAdjunction.{u, v, v', w'} A φ ι hι hN hP hmodN hq hmod r).counit.app W =
        0 :=
  hom_ext_apply fun x ↦ by
    rw [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply,
      ObjectProperty.zero_hom, Rep.zero_hom, IntertwiningMap.coe_zero, Pi.zero_apply]
    -- The source of the counit is the module of a composite of functors. It agrees with the
    -- coinvariants in the formula for `normalizedBigCellHom` only after unfolding the composite, so
    -- the equations are composed as terms and not by `rw`. The value at `1` is a vector of the
    -- twisted restriction of `W`, whose module is that of `W` by unfolding `twist` and
    -- `resFunctor`.
    exact (congrArg _ (normalizedBigCellHom_app_hom_hom_apply h hUN ho hc φ ι hι hP hq hmod α hα hr
      hinv W x)).trans <| (normalizedJacquetAdjunction_counit_app_hom_hom_apply_mk φ ι hι hN hP
        hmodN hq hmod r W _).trans (cellSection_apply_one h hUN ho hc _)

include hK hNK hKo hKc hKA in
/-- **The geometric lemma for one open big cell**: if `G ⧸ P` is compact, `r² = q`, `α` inverts the
modulus, and `N` is a directed union of compact open subgroups of invertible pro-order, then
`0 → W^α → r_P(i_P^G W) → W → 0` is exact. The second map is the counit `[f] ↦ f 1` of normalized
Frobenius reciprocity. -/
theorem shortExact_normalizedBigCellHom_counit [CompactSpace (G ⧸ P)]
    (W : SmoothRep.{max v w'} A M) :
    (ShortComplex.mk _ _ (normalizedBigCellHom_app_comp_counit_app.{u, v, v', w'} h hUN ho hc φ ι
      hι hP hq hmod α hα hN hr hinv hmodN W)).ShortExact := by
  -- The twisted sequence for `δ = δ_P^{1/2}` and `χ = 1` has the same maps.
  have hδN : ∀ n ∈ N.subgroupOf P, N.modulusChar hP hq hmod r n = 1 := fun n hn ↦
    Subgroup.modulusChar_apply_eq_one hP hq hmod r (hmodN n hn)
  refine ShortComplex.shortExact_of_iso ?_
    (shortExact_twistedBigCellHom_counit.{u, v, v', w'} h hUN ho hc φ ι hι hP hq hmod
      (a := r ^ 2) ((Units.val_pow_eq_pow_val r 2).trans hr)
      (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) α hα isSmoothCharacter_one
      (one_apply_mul_modulusChar_eq ι hP hq hmod α hinv) hN hδN hK hNK hKo hKc hKA W)
  refine ShortComplex.isoMk (twistOneIso.app ((resFunctor A α).obj W)) (Iso.refl _) (Iso.refl _)
    ?_ ?_
  -- `simp` unfolds the twisted objects before it can cancel `twistOneIso`, so the two squares are
  -- proved by the category laws: `normalizedBigCellHom` is `twistedBigCellHom` after `𝟙` and
  -- `twistOneIso.inv` by `normalizedBigCellHom_def`, and the two counits agree by
  -- `normalizedJacquetAdjunction_def`.
  · have hdef := NatTrans.congr_app (normalizedBigCellHom_def.{u, v, v', w'} h hUN ho hc φ ι hι hP
      hq hmod α hα hr hinv) W
    refine (congrArg (twistOneIso.hom.app ((resFunctor A α).obj W) ≫ ·) hdef).trans ?_
    exact ((Iso.hom_inv_id_app_assoc twistOneIso _ _).symm.trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)).symm.trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans ((congrArg (·.counit.app W)
      (normalizedJacquetAdjunction_def A φ ι hι hN hP hmodN hq hmod r)).trans
        (Category.comp_id _).symm)

omit [(N.subgroupOf P).Normal] [SeparatelyContinuousMul M] in
include hK hNK hKo hKc in
/-- If `φ` is trivial on `N`, then so is the twist by the square root of the modulus character of
the representation `W ∘ φ` of `P`. -/
private theorem twist_modulusChar_obj_resFunctor_obj_ρ_eq_one
    (hφ : N.subgroupOf P ≤ (φ : P →* M).ker) (W : SmoothRep.{max v w'} A M) (p : P)
    (hp : (p : G) ∈ N) :
    ((twist _ (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r)).obj
      ((resFunctor A φ).obj W)).obj.ρ p = 1 := LinearMap.ext fun x ↦ by
  obtain ⟨i, hi⟩ := (Subgroup.mem_iSup_of_directed hK).1 (hNK ▸ hp)
  have hφp : φ p = 1 := MonoidHom.mem_ker.1 (hφ (Subgroup.mem_subgroupOf.2 hp))
  have h₁ (y : W.obj) : N.modulusChar hP hq hmod r p • W.obj.ρ (φ p) y = y := by
    rw [Subgroup.modulusChar_apply_eq_one_of_mem hP hq hmod r (hNK ▸ le_iSup K i) (hKo i) (hKc i)
      hi, one_smul, hφp, map_one, one_apply_eq_self]
  -- The module of the twist is that of `W` by unfolding `twist` and `resFunctor`, so the equations
  -- are composed as terms and not by `rw`.
  exact ((twist_obj_resFunctor_obj_ρ_apply _ φ W p x).trans (h₁ x)).trans
    (one_apply_eq_self x).symm

omit [(N.subgroupOf P).Normal] [SeparatelyContinuousMul M] in
include h hK hNK hKo hKc hKA in
/-- **The Whittaker coinvariants of a normalized induced representation.** Let `ψ` be a smooth
character of `N` such that `ψ n - 1` is a unit for some `n`. Then the Whittaker coinvariants of
`i_P^G W` for `ψ` are, as a module, a copy of the module of `W`, if `P` has the open big cell
`P w N`, `G ⧸ P` is compact, `φ` is trivial on `N`, and `N` is a directed union of compact open
subgroups of invertible pro-order. This holds for every unit `r`, for instance for unnormalized
induction with `r = 1`. -/
theorem nonempty_whittakerCoinvariants_normalizedParabolicInd_linearEquiv_of_hasOpenBigCell
    [CompactSpace (G ⧸ P)] (hφ : N.subgroupOf P ≤ (φ : P →* M).ker) {ψ : N →* Aˣ}
    (hψ : IsSmoothCharacter ψ) {n : N} (hn : IsUnit ((ψ n : A) - 1))
    (W : SmoothRep.{max v w'} A M) :
    Nonempty (WhittakerCoinvariants
      (((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W).obj.ρ.comp N.subtype) ψ
        ≃ₗ[A] W.obj) :=
  -- `normalizedParabolicInd` is an abbreviation for the composition of `resFunctor`, `twist` and
  -- `indFunctor`, and by unfolding the first two functors the module of the twist is that of `W`.
  nonempty_whittakerCoinvariants_indFunctor_linearEquiv_of_hasOpenBigCell.{u, v, w'} h hK hNK hKo
    hKc hKA hψ (twist_modulusChar_obj_resFunctor_obj_ρ_eq_one φ hP hq hmod hK hNK hKo hKc hφ W) hn

include h hK hNK hKo hKc hKA in
/-- The normalized Jacquet module of `i_P^G W` is, as a module, the sum of two copies of the module
of `W`, if `P` has the open big cell `P w N`, `G ⧸ P` is compact, `φ` is trivial on `N`, and `N` is
a directed union of compact open subgroups of invertible pro-order. This holds for every unit `r`,
for instance for the unnormalized functors with `r = 1`. -/
theorem nonempty_normalizedJacquetFunctor_normalizedParabolicInd_linearEquiv_prod_of_hasOpenBigCell
    [CompactSpace (G ⧸ P)] (hφ : N.subgroupOf P ≤ (φ : P →* M).ker)
    (W : SmoothRep.{max v w'} A M) :
    Nonempty (((normalizedJacquetFunctor A ι hP hq hmod r).obj
      ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W))).obj ≃ₗ[A]
          W.obj × W.obj) := by
  let X := (twist _ (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r)).obj
    ((resFunctor A φ).obj W)
  obtain ⟨e⟩ := nonempty_coinvariants_indFunctor_linearEquiv_prod_of_hasOpenBigCell.{u, v, w'} h hK
    hNK hKo hKc hKA (X := X)
      (twist_modulusChar_obj_resFunctor_obj_ρ_eq_one φ hP hq hmod hK hNK hKo hKc hφ W)
  -- By unfolding the functors, the module of the Jacquet module is that of the coinvariants of
  -- `N.subgroupOf P`, and the module of `X` is that of `W`.
  exact ⟨(Submodule.quotEquivOfEq _ _ (coinvariantsKer_comp_subtype_subgroupOf
    ((indFunctor.{u, v, w'} A P).obj X).obj.ρ h.le)).trans e⟩

include h hK hNK hKo hKc hKA in
/-- If `W` is free over a nontrivial ring, then the rank of the normalized Jacquet module of
`i_P^G W` is twice the rank of `W`, under the hypotheses of
`nonempty_normalizedJacquetFunctor_normalizedParabolicInd_linearEquiv_prod_of_hasOpenBigCell`. -/
theorem finrank_normalizedJacquetFunctor_normalizedParabolicInd_of_hasOpenBigCell [Nontrivial A]
    [CompactSpace (G ⧸ P)] (hφ : N.subgroupOf P ≤ (φ : P →* M).ker)
    (W : SmoothRep.{max v w'} A M) [Module.Free A W.obj] :
    Module.finrank A ((normalizedJacquetFunctor A ι hP hq hmod r).obj
      ((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W))).obj =
          2 * Module.finrank A W.obj := by
  obtain ⟨e⟩ :=
    nonempty_normalizedJacquetFunctor_normalizedParabolicInd_linearEquiv_prod_of_hasOpenBigCell
      h φ ι hP hq hmod hK hNK hKo hKc hKA hφ W (r := r)
  rw [e.finrank_eq, Module.finrank_prod_self]

/-! ### The sequence for a character -/

section Characters

variable {A : Type max v w'} [CommRing A] {r : Aˣ} (hr : (r : A) ^ 2 = q)
  {χ : M →* Aˣ} (hχ : IsSmoothCharacter χ)

/-- For a smooth character `χ`, the map `χ ∘ α → r_P(i_P^G χ)` from the big cell is in the kernel of
the counit of normalized Frobenius reciprocity. -/
theorem resSmoothRepIso_inv_normalizedBigCellHom_app_comp_counit_app :
    ((hχ.resSmoothRepIso α).inv ≫ (normalizedBigCellHom.{max v w', v, v', w'} h hUN ho hc φ ι hι hP
        hq hmod α hα hr hinv).app hχ.smoothRep) ≫
      (normalizedJacquetAdjunction.{max v w', v, v', w'} A φ ι hι hN hP hmodN hq hmod r).counit.app
        hχ.smoothRep = 0 := by
  rw [Category.assoc, normalizedBigCellHom_app_comp_counit_app, Limits.comp_zero]

include hK hNK hKo hKc in
/-- **The Jacquet module of the induction of a character**: the sequence
`0 → χ ∘ α → r_P(i_P^G χ) → χ → 0` is exact for a smooth character `χ`, under the hypotheses of
`shortExact_normalizedBigCellHom_counit`. Its second map is the counit of normalized Frobenius
reciprocity. -/
theorem shortExact_normalizedBigCellHom_counit_smoothRep [CompactSpace (G ⧸ P)]
    (hKA : ∀ i, HasUnitProOrder A (K i)) :
    (ShortComplex.mk _ _ (resSmoothRepIso_inv_normalizedBigCellHom_app_comp_counit_app.{v, v', w'} h
      hUN ho hc φ ι hι hP hq hmod α hα hN hinv hmodN hr hχ)).ShortExact := by
  refine ShortComplex.shortExact_of_iso ?_
    (shortExact_normalizedBigCellHom_counit.{max v w', v, v', w'} h hUN ho hc φ ι hι hP hq hmod α hα
      hN hK hNK hKo hKc hKA hr hinv hmodN hχ.smoothRep)
  exact ShortComplex.isoMk (hχ.resSmoothRepIso α) (Iso.refl _) (Iso.refl _)
    ((Iso.hom_inv_id_assoc _ _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)

include hK hNK hKo hKc in
/-- **The sequence of a regular character splits**: if `χ t - χ (α t)` is a unit of the coefficient
ring for some central element `t` of `M`, then the exact sequence
`0 → χ ∘ α → r_P(i_P^G χ) → χ → 0` splits. -/
theorem nonempty_splitting_normalizedBigCellHom_counit_smoothRep_of_isUnit_sub
    [CompactSpace (G ⧸ P)] (hKA : ∀ i, HasUnitProOrder A (K i)) {t : M}
    (htc : t ∈ Subgroup.center M) (ht : IsUnit ((χ t : A) - χ (α t))) :
    Nonempty (ShortComplex.mk _ _
      (resSmoothRepIso_inv_normalizedBigCellHom_app_comp_counit_app.{v, v', w'} h hUN ho hc φ ι hι
        hP hq hmod α hα hN hinv hmodN hr hχ)).Splitting :=
  let _ := HasExt.standard (SmoothRep.{max v w'} A M)
  (shortExact_normalizedBigCellHom_counit_smoothRep h hUN ho hc φ ι hι hP hq hmod α hα hN hK hNK hKo
    hKc hinv hmodN hr hχ hKA).extClass_eq_zero_iff_nonempty_splitting.1
      ((hχ.subsingleton_ext_of_isUnit_sub (hχ.comp α.continuous) htc ht 1).elim _ _)

open scoped IsMulCommutative in
include hK hNK hKo hKc in
/-- **Regular characters over a field.** If `M` is commutative and the coefficient ring is a field,
then the exact sequence `0 → χ ∘ α → r_P(i_P^G χ) → χ → 0` splits if `χ ∘ α ≠ χ`. -/
theorem nonempty_splitting_normalizedBigCellHom_counit_smoothRep_of_ne [IsMulCommutative M]
    [CompactSpace (G ⧸ P)] {k : Type max v w'} [Field k] {r : kˣ} (hr : (r : k) ^ 2 = q)
    (hKA : ∀ i, HasUnitProOrder k (K i)) {χ : M →* kˣ} (hχ : IsSmoothCharacter χ)
    (hne : χ.comp (α : M →* M) ≠ χ) :
    Nonempty (ShortComplex.mk _ _
      (resSmoothRepIso_inv_normalizedBigCellHom_app_comp_counit_app.{v, v', w'} h hUN ho hc φ ι hι
        hP hq hmod α hα hN hinv hmodN hr hχ)).Splitting :=
  let _ := HasExt.standard (SmoothRep.{max v w'} k M)
  (shortExact_normalizedBigCellHom_counit_smoothRep h hUN ho hc φ ι hι hP hq hmod α hα hN hK hNK hKo
    hKc hinv hmodN hr hχ hKA).extClass_eq_zero_iff_nonempty_splitting.1
      ((hχ.subsingleton_ext_of_ne (hχ.comp α.continuous) hne.symm 1).elim _ _)

end Characters

end TauCeti.SmoothRep
