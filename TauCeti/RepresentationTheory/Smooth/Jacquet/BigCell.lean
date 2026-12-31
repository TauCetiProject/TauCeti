/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.BigCell
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Normalized
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import TauCeti.RepresentationTheory.Coinvariants.Restriction
import TauCeti.RepresentationTheory.Smooth.Exact

/-!
# The Jacquet module of a parabolically induced representation: one open big cell

Let `P = M ⋉ N` be a subgroup of a nonarchimedean group `G`, such that `G ⧸ P` is compact and the
complement of `P` is an open big cell `P w N` (`Subgroup.IsBigCell`). Suppose that `w` normalizes
`M`, and let `α m = w m w⁻¹`. This is the situation of a Borel subgroup in a `p`-adic group of
semisimple rank one, such as `GL₂`. If `N` is a directed union of compact open subgroups whose
pro-orders are invertible in the coefficient ring `A`, there is an exact sequence of smooth
representations of `M`, natural in `W`,

`0 → W^α → r_P(i_P^G W) → W → 0`,

for the normalized functors. Here `W^α` is the restriction of `W` along `α`, the second map is
the counit `[f] ↦ f 1` of normalized Frobenius reciprocity, and the first one sends `x` to the class
of a function supported on the big cell. It is assumed that `α` inverts the modulus of `P`. This is
the geometric lemma for the two double cosets `P` and `P w N` of `P` in `G`.

The computation is done for parabolic induction twisted by any smooth character `δ` of `P` that is
trivial on `N`, for which the kernel is a twist of `W^α`. For `δ = 1` this is the sequence for the
unnormalised functors, with kernel `δ_P ⊗ W^α`.

## Main definitions

* `TauCeti.SmoothRep.twistedBigCellHom`: the natural transformation from the twist of `W^α` to the
  Jacquet module of the representation induced from `δ ⊗ W`.
* `TauCeti.SmoothRep.normalizedBigCellHom`: the natural transformation `W^α → r_P(i_P^G W)`.

## Main results

* `TauCeti.SmoothRep.shortExact_twistedBigCellHom_counit`,
  `TauCeti.SmoothRep.shortExact_normalizedBigCellHom_counit`: the exact sequences.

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
  [NonarchimedeanGroup G] {P N U : Subgroup G} {w : G}

omit [NonarchimedeanGroup G] in
/-- Two vectors have the same class in the coinvariants of `N`, seen as a subgroup of `P`, exactly
if they have the same class in the coinvariants of the subgroup `N` of `G`. -/
private theorem mk_subgroupOf_eq_iff (V : SmoothRep.{max v w'} A G) (hNP : N ≤ P) {f f' : V.obj} :
    Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        V).obj.ρ.comp (N.subgroupOf P).subtype) f =
      Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        V).obj.ρ.comp (N.subgroupOf P).subtype) f' ↔
      Coinvariants.mk (V.obj.ρ.comp N.subtype) f = Coinvariants.mk (V.obj.ρ.comp N.subtype) f' := by
  refine (Coinvariants.mk_eq_iff _).trans (Iff.trans ?_ (Coinvariants.mk_eq_iff _).symm)
  exact iff_of_eq (congrArg (f - f' ∈ ·) (coinvariantsKer_comp_subtype_subgroupOf V.obj.ρ hNP))

/-- The class of a vector of a representation `V` of `G` in the coinvariants of `N`, for `N` seen as
a subgroup of `P`. -/
private noncomputable def mkP (V : SmoothRep.{max v w'} A G) (P N : Subgroup G) :
    V.obj →ₗ[A] Coinvariants (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
      V).obj.ρ.comp (N.subgroupOf P).subtype) where
  toFun v := Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
      V).obj.ρ.comp (N.subgroupOf P).subtype) v
  map_add' := map_add (Coinvariants.mk (((resFunctor A
    (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp (N.subgroupOf P).subtype))
  map_smul' := map_smul (Coinvariants.mk (((resFunctor A
    (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V).obj.ρ.comp (N.subgroupOf P).subtype))

variable [(N.subgroupOf P).Normal] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M]

/-- An element `m` acts on a twisted Jacquet module by the character and through representatives. -/
private theorem twist_jacquetFunctor_ρ_apply_mk (ι : M →ₜ* P) (V : SmoothRep.{max v w'} A G)
    {ε : M →* Aˣ} (hε : IsSmoothCharacter ε) (m : M) (v : V.obj) :
    ((twist ε hε).obj ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resFunctor A
      (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V))).obj.ρ m (mkP V P N v) =
      mkP V P N ((ε m : A) • V.obj.ρ (ι m) v) :=
  have h₁ := twist_obj_obj_ρ_apply ε hε ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resFunctor A
    (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V)) m (mkP V P N v)
  have h₂ := jacquetFunctor_obj_obj_ρ_apply_mk (N.subgroupOf P) ι ((resFunctor A
    (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj V) m v
  (h₁.trans (congrArg (ε m • ·) h₂)).trans (map_smul (mkP V P N) (ε m : A) _).symm

variable [WeaklyLocallyCompactSpace N]
  [CompactSpace (G ⧸ P)]
  (h : P.IsBigCell N w) (hUN : U ≤ N) (ho : IsOpen (U.subgroupOf N : Set N))
  (hc : IsCompact (U : Set G)) (hU : HasUnitProOrder A U)
  (φ : P →ₜ* M) (ι : M →ₜ* P) (hι : ∀ m, φ (ι m) = m)
  (hP : P ≤ Subgroup.normalizer (N : Set G)) {q : ℕ} (hq : 1 < q)
  (hmod : ∀ p : P, ∃ k : ℤ, N.conjModulus (Subgroup.inclusion hP p) = (q : ℚ≥0) ^ k)
  {a : Aˣ} (ha : (a : A) = q) {δ : P →* Aˣ} (hδ : IsSmoothCharacter δ)
  (α : M →ₜ* M) (hα : ∀ m, w * ι m = ι (α m) * w) {χ : M →* Aˣ} (hχ : IsSmoothCharacter χ)
  (hχδ : ∀ m, χ m * δ (ι m) = N.modulusChar hP hq hmod a (ι m) * δ (ι (α m)))

omit [(N.subgroupOf P).Normal] [SeparatelyContinuousMul M] in
include hU ha hα in
private theorem mkP_ρ_cellSection {X : SmoothRep.{max v w'} A P} (m : M) (x : X.obj) :
    mkP ((indFunctor.{u, v, w'} A P).obj X) P N
        (((indFunctor.{u, v, w'} A P).obj X).obj.ρ (ι m) (cellSection h hUN ho hc x)) =
      mkP ((indFunctor.{u, v, w'} A P).obj X) P N (cellSection h hUN ho hc
        ((N.modulusChar hP hq hmod a (ι m) : A) • X.obj.ρ (ι (α m)) x)) := by
  obtain ⟨k, hk⟩ := hmod (ι m)
  have key := mk_ρ_cellSection h hUN ho hc hU (ι m).property (hP (ι m).property) (hα m)
    (Nat.ne_zero_of_lt hq) ha hk x
  rw [Units.smul_def, ← map_smul, ← map_smul] at key
  rw [Subgroup.modulusChar_apply_of_conjModulus_eq hP hq hmod a hk]
  exact (mk_subgroupOf_eq_iff _ h.le).2 key

include hU hι ha hα hχδ in
private theorem twist_ρ_mkP_cellSection (W : SmoothRep.{max v w'} A M)
    {X : SmoothRep.{max v w'} A P} (e : W.obj →ₗ[A] X.obj)
    (he : ∀ p x, X.obj.ρ p (e x) = e ((δ p : A) • W.obj.ρ (φ p) x)) (m : M) (x : W.obj) :
    ((twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).obj
      ((jacquetFunctor A (N.subgroupOf P) ι).obj ((resFunctor A
        (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
          ((indFunctor.{u, v, w'} A P).obj X)))).obj.ρ m
            (mkP ((indFunctor.{u, v, w'} A P).obj X) P N (cellSection h hUN ho hc (e x))) =
      mkP ((indFunctor.{u, v, w'} A P).obj X) P N
        (cellSection h hUN ho hc (e ((χ m : A) • W.obj.ρ (α m) x))) := by
  refine (twist_jacquetFunctor_ρ_apply_mk ι _ _ m _).trans ?_
  rw [map_smul, mkP_ρ_cellSection h hUN ho hc hU ι hP hq hmod ha α hα, ← map_smul, ← map_smul, he,
    hι, ← map_smul, ← map_smul, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
  have hχ' : (δ.comp (ι : M →* P))⁻¹ m * (N.modulusChar hP hq hmod a (ι m) * δ (ι (α m))) = χ m :=
    inv_mul_eq_iff_eq_mul.2 (by rw [← hχδ, mul_comm]; rfl)
  rw [mul_assoc, hχ']

/-- The identity map from `W` to the twist by `δ` of its inflation. -/
private def inflateTwist (W : SmoothRep.{max v w'} A M) :
    W.obj →ₗ[A] ((twist δ hδ).obj ((resFunctor A φ).obj W)).obj where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [SeparatelyContinuousMul M] [CompactSpace (G ⧸ P)] in
private theorem ρ_inflateTwist (W : SmoothRep.{max v w'} A M) (p : P) (x : W.obj) :
    ((twist δ hδ).obj ((resFunctor A φ).obj W)).obj.ρ p (inflateTwist φ hδ W x) =
      inflateTwist φ hδ W ((δ p : A) • W.obj.ρ (φ p) x) :=
  twist_obj_obj_ρ_apply δ hδ ((resFunctor A φ).obj W) p x

/-- **The big cell in the Jacquet module of a twisted induced representation.** The natural
transformation sends a vector `x` of `W` to the class of the cell section `f_{U,x}`. Its source is
the twist of `W^α` by the character `χ = δ_P · (δ ∘ α) / δ` of `M`, where `δ_P` takes values in the
powers of the unit `a = q`, and its target is the left adjoint of induction twisted by `δ`, applied
to the representation induced from `δ ⊗ W`. -/
noncomputable def twistedBigCellHom :
    resFunctor.{max v w'} A α ⋙ twist χ hχ ⟶ twistedParabolicInd.{u, v, v', w'} A P φ hδ ⋙
      resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
        jacquetFunctor A (N.subgroupOf P) ι ⋙
          twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv where
  app W := ObjectProperty.homMk <| Rep.ofHom <|
    { toLinearMap := mkP ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W) P N ∘ₗ
        cellSection h hUN ho hc ∘ₗ inflateTwist φ hδ W
      isIntertwining' m := LinearMap.ext fun x ↦ by
        have h₁ : ((resFunctor A α ⋙ twist χ hχ).obj W).obj.ρ m x =
          (χ m : A) • W.obj.ρ (α m) x := twist_obj_obj_ρ_apply χ hχ ((resFunctor A α).obj W) m x
        have h₂ := twist_ρ_mkP_cellSection h hUN ho hc hU φ ι hι hP hq hmod ha hδ α hα hχδ W
          (inflateTwist φ hδ W) (ρ_inflateTwist φ hδ W) m x
        refine Eq.trans ?_ h₂.symm
        exact congrArg (mkP ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W) P N ∘ₗ
          cellSection h hUN ho hc ∘ₗ inflateTwist φ hδ W) h₁ }
  naturality W W' g := hom_ext_apply fun x ↦ by
    have h₁ := indFunctor_map_cellSection h hUN ho hc ((twist δ hδ).map ((resFunctor A φ).map g))
      (inflateTwist φ hδ W x)
    have h₂ : ((twist δ hδ).map ((resFunctor A φ).map g)).hom.hom (inflateTwist φ hδ W x) =
      inflateTwist φ hδ W' (g.hom.hom x) := twist_map_hom_hom_apply δ hδ _ _
    let F := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).map g
    let i : P →ₜ* G := ⟨P.subtype, continuous_subtypeVal⟩
    have h₃ : ((resFunctor A α ⋙ twist χ hχ).map g).hom.hom x = g.hom.hom x :=
      twist_map_hom_hom_apply χ hχ ((resFunctor A α).map g) x
    have h₄ (f : ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W).obj) :
        ((resFunctor A i ⋙ jacquetFunctor A (N.subgroupOf P) ι ⋙
          twist (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv).map F).hom.hom (mkP _ P N f) =
            mkP _ P N (F.hom.hom f) :=
      (twist_map_hom_hom_apply (δ.comp (ι : M →* P))⁻¹ (hδ.comp ι.continuous).inv
        ((jacquetFunctor A (N.subgroupOf P) ι).map ((resFunctor A i).map F)) (mkP _ P N f)).trans
        (jacquetFunctor_map_hom_hom_apply_mk (N.subgroupOf P) ι ((resFunctor A i).map F) f)
    exact (congrArg (fun y ↦ mkP ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W') P N
      (cellSection h hUN ho hc (inflateTwist φ hδ W' y))) h₃).trans <|
        (congrArg (mkP ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W') P N)
          (h₁.trans (congrArg (cellSection h hUN ho hc) h₂))).symm.trans (h₄ _).symm

/-- The morphism `twistedBigCellHom` sends `x` to the class of the cell section `f_{U,x}`. -/
theorem twistedBigCellHom_app_hom_hom_apply (W : SmoothRep.{max v w'} A M) (x : W.obj) :
    ((twistedBigCellHom h hUN ho hc hU φ ι hι hP hq hmod ha hδ α hα hχ hχδ).app W).hom.hom x =
      Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W)).obj.ρ.comp
          (N.subgroupOf P).subtype)
        (cellSection (X := (twist δ hδ).obj ((resFunctor A φ).obj W)) h hUN ho hc x) :=
  (rfl)

variable (hN : N.subgroupOf P = (φ : P →* M).ker) (hδN : ∀ n ∈ N.subgroupOf P, δ n = 1)

/-- The classes from the big cell are in the kernel of the counit, since cell sections vanish at
`1`. -/
theorem twistedBigCellHom_app_comp_counit_app (W : SmoothRep.{max v w'} A M) :
    (twistedBigCellHom.{u, v, v', w'} h hUN ho hc hU φ ι hι hP hq hmod ha hδ α hα hχ hχδ).app W ≫
      (twistedJacquetAdjunction.{u, v, v', w'} A φ ι hι hN hδ hδN).counit.app W = 0 :=
  hom_ext_apply fun _ ↦
    (twistedJacquetAdjunction_counit_app_hom_hom_apply_mk φ ι hι hN hδ hδN W _).trans
      (cellSection_apply_one h hUN ho hc _)

variable {κ : Type*} {K : κ → Subgroup G} (hK : Directed (· ≤ ·) K) (hNK : N = ⨆ i, K i)
  (hKo : ∀ i, IsOpen ((K i).subgroupOf N : Set N)) (hKc : ∀ i, IsCompact (K i : Set G))
  (hKA : ∀ i, HasUnitProOrder A (K i)) [Nonempty κ]

include hK hNK hKo hKc hKA in
/-- **The Jacquet module of a twisted induced representation**, for one open big cell: if `N` is a
directed union of compact open subgroups of invertible pro-order, then the classes from the big cell
and the counit of twisted Frobenius reciprocity form a short exact sequence. -/
theorem shortExact_twistedBigCellHom_counit
    (W : SmoothRep.{max v w'} A M) :
    (ShortComplex.mk _ _ (twistedBigCellHom_app_comp_counit_app.{u, v, v', w'} h hUN ho hc hU φ ι hι
      hP hq hmod ha hδ α hα hχ hχδ hN hδN W)).ShortExact := by
  set V := (twistedParabolicInd.{u, v, v', w'} A P φ hδ).obj W
  have hcounit := twistedJacquetAdjunction_counit_app_hom_hom_apply_mk φ ι hι hN hδ hδN W
  refine .mk' ((exact_iff_function_exact _).2 fun y ↦ ⟨fun hy ↦ ?_, ?_⟩)
    ((mono_iff_injective _).2 ?_) ((epi_iff_surjective _).2 fun x ↦ ?_)
  · obtain ⟨f, rfl⟩ := Coinvariants.mk_surjective _ y
    obtain ⟨x, hx⟩ := exists_mk_cellSection_eq h hK hNK hKo hKc hKA hUN ho hc
      ((hcounit f).symm.trans hy)
    exact ⟨x, (mk_subgroupOf_eq_iff V h.le).2 hx⟩
  · rintro ⟨x, rfl⟩
    exact (hcounit _).trans (cellSection_apply_one h hUN ho hc _)
  · refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    refine (mk_cellSection_eq_zero_iff h hK hNK hKo hKc hKA hUN ho hc).1
      (((mk_subgroupOf_eq_iff V h.le).1 (hx.trans (map_zero _).symm)).trans (map_zero _))
  · obtain ⟨f, hf⟩ := indEvalOne_surjective ((twist δ hδ).obj ((resFunctor A φ).obj W)) x
    exact ⟨_, (hcounit f).trans ((indEvalOne_hom_apply _ f).symm.trans hf)⟩

/-! ### The normalized sequence -/

variable {r : Aˣ} (hr : (r : A) ^ 2 = q)
  (hinv : ∀ m, N.conjModulus (Subgroup.inclusion hP (ι (α m))) =
    (N.conjModulus (Subgroup.inclusion hP (ι m)))⁻¹)

omit [CompactSpace (G ⧸ P)] [SeparatelyContinuousMul M] [(N.subgroupOf P).Normal] in
include hinv in
private theorem one_mul_modulusChar_eq (m : M) :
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
transformation `W^α → r_P(i_P^G W)` that sends `x` to the class of the cell section `f_{U,x}`. Here
`r² = q`, and `α` inverts the modulus of conjugation on `N`. -/
noncomputable def normalizedBigCellHom :
    resFunctor.{max v w'} A α ⟶ normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r ⋙
      resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G) ⋙
        normalizedJacquetFunctor A ι hP hq hmod r :=
  (resFunctor A α).rightUnitor.inv ≫ Functor.whiskerLeft (resFunctor A α) twistOneIso.inv ≫
    twistedBigCellHom.{u, v, v', w'} h hUN ho hc hU φ ι hι hP hq hmod (a := r ^ 2)
      ((Units.val_pow_eq_pow_val r 2).trans hr)
        (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) α hα isSmoothCharacter_one
          (one_mul_modulusChar_eq ι hP hq hmod α hinv)

/-- The morphism `normalizedBigCellHom` sends `x` to the class of the cell section `f_{U,x}`. -/
theorem normalizedBigCellHom_app_hom_hom_apply (W : SmoothRep.{max v w'} A M) (x : W.obj) :
    ((normalizedBigCellHom.{u, v, v', w'} h hUN ho hc hU φ ι hι hP hq hmod α hα hr hinv).app
        W).hom.hom x =
      Coinvariants.mk (((resFunctor A (⟨P.subtype, continuous_subtypeVal⟩ : P →ₜ* G)).obj
        ((normalizedParabolicInd.{u, v, v', w'} A φ hP hq hmod r).obj W)).obj.ρ.comp
          (N.subgroupOf P).subtype)
        (cellSection (X := (twist _ (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r)).obj
          ((resFunctor A φ).obj W)) h hUN ho hc x) :=
  (rfl)

variable (hmodN : ∀ p : P, (p : G) ∈ N → N.conjModulus (Subgroup.inclusion hP p) = 1)

/-- The classes from the big cell are in the kernel of the counit of normalized Frobenius
reciprocity. -/
theorem normalizedBigCellHom_app_comp_counit_app (W : SmoothRep.{max v w'} A M) :
    (normalizedBigCellHom.{u, v, v', w'} h hUN ho hc hU φ ι hι hP hq hmod α hα hr hinv).app W ≫
      (normalizedJacquetAdjunction.{u, v, v', w'} A φ ι hι hN hP hmodN hq hmod r).counit.app W =
        0 :=
  hom_ext_apply fun _ ↦
    (normalizedJacquetAdjunction_counit_app_hom_hom_apply_mk φ ι hι hN hP hmodN hq hmod r W _).trans
      (cellSection_apply_one h hUN ho hc _)

include hK hNK hKo hKc hKA in
/-- **The geometric lemma for one open big cell**: if `N` is a directed union of compact open
subgroups of invertible pro-order, then `0 → W^α → r_P(i_P^G W) → W → 0` is exact. The second map is
the counit `[f] ↦ f 1` of normalized Frobenius reciprocity. -/
theorem shortExact_normalizedBigCellHom_counit (W : SmoothRep.{max v w'} A M) :
    (ShortComplex.mk _ _ (normalizedBigCellHom_app_comp_counit_app.{u, v, v', w'} h hUN ho hc hU φ ι
      hι hP hq hmod α hα hN hr hinv hmodN W)).ShortExact := by
  -- The twisted sequence for `δ = δ_P^{1/2}` and `χ = 1` has the same maps.
  have hδN : ∀ n ∈ N.subgroupOf P, N.modulusChar hP hq hmod r n = 1 := fun n hn ↦
    Subgroup.modulusChar_apply_eq_one hP hq hmod r (hmodN n hn)
  refine ShortComplex.shortExact_of_iso ?_
    (shortExact_twistedBigCellHom_counit.{u, v, v', w'} h hUN ho hc hU φ ι hι hP hq hmod
      (a := r ^ 2) ((Units.val_pow_eq_pow_val r 2).trans hr)
      (Subgroup.isSmoothCharacter_modulusChar hP hq hmod r) α hα isSmoothCharacter_one
      (one_mul_modulusChar_eq ι hP hq hmod α hinv) hN hδN hK hNK hKo hKc hKA W)
  refine ShortComplex.isoMk (twistOneIso.app ((resFunctor A α).obj W)) (Iso.refl _) (Iso.refl _)
    ?_ ?_
  · exact ((Iso.hom_inv_id_app_assoc twistOneIso _ _).symm.trans
      (congrArg (_ ≫ ·) (Category.id_comp _).symm)).symm.trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans ((congrArg (·.counit.app W)
      (normalizedJacquetAdjunction_def A φ ι hι hN hP hmodN hq hmod r)).trans
        (Category.comp_id _).symm)

end TauCeti.SmoothRep
