/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging.QuotientIntegral
public import TauCeti.RepresentationTheory.Smooth.CompactInduction
public import TauCeti.RepresentationTheory.Smooth.Jacquet.Basic
public import TauCeti.RepresentationTheory.Smooth.Twist
public import TauCeti.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.GroupTheory.GroupAction.Pointwise
import TauCeti.RepresentationTheory.Coinduced.Reciprocity
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius
import TauCeti.Topology.Algebra.Group.Quotient.EquivariantMap

/-!
# The Jacquet module of a compactly induced representation

Let `G` be a locally profinite group and `φ : G → L` a continuous homomorphism with a section
`ι : L → G` that is a continuous homomorphism, so that `G` is the semidirect product of `L` and of
the kernel `N` of `φ`. Suppose that `N` is exhausted by compact open subgroups whose pro-orders are
invertible in the coefficient ring `A`. Let `H` be a subgroup of `G` which is stable under `ι ∘ φ`,
so that `H` is the semidirect product of `ι⁻¹(H)` and `H ∩ N`. Suppose that `H ∩ N` is closed in
`N`, for instance that `H` is closed in `G`. Then for every smooth representation `σ` of `H`

`(c-Ind_H^G σ)_N ≅ c-Ind_{ι⁻¹(H)}^L ((δ ⊗ σ)_{H ∩ N})`,

naturally in `σ`, where `δ` is the character of `H` by which conjugation scales the volumes of
`(H ∩ N) \ N`. The isomorphism is the integral `f ↦ (l ↦ ∫_{(H ∩ N) \ N} [f (n ι(l))] dn)`, where
`[v]` is the class of `v` in the coinvariants of `H ∩ N`.

The case to keep in mind is a parabolic subgroup `G = P = M N` of a reductive group with
`H = P ∩ w Q w⁻¹` for a parabolic subgroup `Q`. The representations induced from these subgroups are
the graded pieces of the restriction to `P` of a representation induced from `Q`. If `H` is stable
under the projection `P → M` and `N` satisfies the hypothesis above, the theorem computes their
Jacquet modules. It is the computation for one orbit in the geometric lemma of Bernstein and
Zelevinsky, for the trivial character of `N`. The hypotheses are not verified for parabolic
subgroups here.

The integral is `Representation.quotientIntegral`. It commutes with cutting functions off along
clopen subsets of `L ⧸ ι⁻¹(H)`, so that its kernel and its image can be computed near each point of
that space. All inductions are unnormalised.

## Main definitions

* `TauCeti.SmoothRep.cIndFunctorJacquetIso`: the natural isomorphism above.

## Main results

* `TauCeti.SmoothRep.cIndFunctorJacquetIso_hom_app_hom_hom_apply_mk`: the value of the isomorphism
  at `l`, in terms of the average of `f` over a compact open subgroup of `N` which is large enough.
* `TauCeti.SmoothRep.exists_compactOpenSubgroup_forall_mul_inv_mem_of_cIndFunctor_obj`: there is
  such a subgroup.
* `TauCeti.SmoothRep.nonempty_jacquetFunctor_cIndFunctor_obj_iso_of_forall_mem`: if `H` contains
  `ι(L)` and `H ∩ N` acts trivially on `σ`, then the Jacquet module of `c-Ind_H^G σ` is the
  restriction of `δ ⊗ σ` to `L`.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), §5.
* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §6.3.
-/

public section

open Set Function Topology CategoryTheory Representation TauCeti.HaarMeasureWithValues
open scoped Pointwise
open Subgroup (le_normalizer_of_normal)

noncomputable section

universe u v v' w

namespace TauCeti.SmoothRep

variable {G : Type v} [Group G] [TopologicalSpace G]
  {L : Type v'} [Group L] [TopologicalSpace L] {N H : Subgroup G}

/-! ### Preliminaries on compact induction and on cosets

The functors `cIndFunctor`, `resFunctor`, `twist` and `jacquetFunctor` give bundled representations
whose underlying modules are by definition those of the unbundled constructions, for instance the
module of `X.obj.ρ.compactInduction`. The two forms of a module are equal only after unfolding the
functor, and `rw` and `simp` do not unfold it. Therefore the lemmas on the unbundled constructions
are applied below by composing equalities with `Eq.trans` and `congrArg`, whose types are compared
up to this unfolding. -/

section Prelim

variable {A : Type u} [Ring A] [IsTopologicalGroup G]

/-- The representation of `G` compactly induced from `X`. -/
private abbrev cInd (X : SmoothRep.{max v w} A H) : Rep.{max v w} A G :=
  ((cIndFunctor.{u, v, w} A H).obj X).obj

/-- Evaluation at `1`, as a linear map on the module underlying `cInd X`. -/
private abbrev evalOne (X : SmoothRep.{max v w} A H) : cInd.{u, v, w} X →ₗ[A] X.obj :=
  (cIndEvalOne X).hom.hom.toLinearMap

/-- By definition of `cIndFunctor`, the module underlying `cInd X` is that of the compact induction
of `X.obj.ρ`, with the same action of `G`. -/
private theorem cInd_ρ_apply (X : SmoothRep.{max v w} A H) (g : G) (f : cInd.{u, v, w} X) :
    (cInd.{u, v, w} X).ρ g f = X.obj.ρ.compactInduction.toRepresentation g f :=
  rfl

variable {φ : G →ₜ* L} {ι : L →ₜ* G} (hι : ∀ l, φ (ι l) = l) (hN : N = (φ : G →* L).ker)
  (hHι : ∀ h ∈ H, ι (φ h) ∈ H)

omit [IsTopologicalGroup G] in
/-- The element `ι(φ g) g⁻¹` of `N`. -/
private def kerPart (g : G) : N :=
  ⟨ι (φ g) * g⁻¹, by rw [hN, MonoidHom.mem_ker]; simp [hι]⟩

omit [IsTopologicalGroup G] in
private theorem coe_kerPart (g : G) : (kerPart hι hN g : G) = ι (φ g) * g⁻¹ :=
  rfl

omit [IsTopologicalGroup G] in
include hHι in
/-- If `n g ∈ H` with `n ∈ N`, then `n` and `ι(φ g) g⁻¹` have the same class in `(H ∩ N) \ N`. -/
private theorem mul_inv_kerPart_mem (n : N) {g : G} (h : (n : G) * g ∈ H) :
    (n * (kerPart hι hN g : N)⁻¹ : G) ∈ H := by
  have hn : φ (n : G) = 1 := by simpa [hN] using n.property
  have hφ : ι (φ g) ∈ H := by simpa [hn] using hHι _ h
  simpa [coe_kerPart, mul_assoc] using H.mul_mem h (H.inv_mem hφ)

/-- The map `G ⧸ H → L ⧸ ι⁻¹(H)` induced by `φ`. -/
private abbrev cosetMap : G ⧸ H →ₑ[(φ : G →* L)] L ⧸ H.comap (ι : L →* G) :=
  Subgroup.quotientMapₑ (φ : G →* L) fun _ hh ↦
    Subgroup.mem_comap.2 (Subgroup.mem_comap.2 (hHι _ hh))

omit [IsTopologicalGroup G] in
private theorem continuous_cosetMap : Continuous (cosetMap hHι) :=
  Subgroup.continuous_quotientMapₑ (f := (φ : G →* L)) φ.continuous _

omit [IsTopologicalGroup G] in
include hN in
/-- `N` acts trivially on `L ⧸ ι⁻¹(H)`. -/
private theorem cosetMap_mk_mul_inv {n : G} (hn : n ∈ N) (g : G) :
    cosetMap hHι (((n * g)⁻¹ : G) : G ⧸ H) = (((φ g)⁻¹ : L) : L ⧸ H.comap (ι : L →* G)) := by
  have hn' : φ n = 1 := by simpa [hN] using hn
  rw [Subgroup.quotientMapₑ_mk, MonoidHom.coe_ofClass, map_inv, map_mul, hn', one_mul]

/-! ### Supports on the cosets of `N` -/

section Support

variable (hex : ∀ C : Set N, IsCompact C →
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)

include hι hN hHι hex in
private theorem exists_isSupportedOver_evalOne (X : SmoothRep.{max v w} A H)
    (f : cInd.{u, v, w} X) : ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧
      IsSupportedOver (cInd.{u, v, w} X).ρ H (evalOne X) U f := by
  have hc : Continuous (kerPart hι hN) := by
    refine continuous_induced_rng.2 ?_
    simp only [Function.comp_def, coe_kerPart]
    fun_prop
  -- the compact support of `f` is covered by the open sets `O U`, a directed family
  let J := {U : CompactOpenSubgroup N // HasUnitProOrder A U.toSubgroup}
  let O (U : J) : Set (G ⧸ H) := QuotientGroup.mk '' (kerPart hι hN ⁻¹' U.val)
  have : Nonempty J := let ⟨U, hU, _⟩ := hex ∅ isCompact_empty; ⟨⟨U, hU⟩⟩
  have hO : Directed (· ⊆ ·) O := fun U₁ U₂ ↦
    let ⟨U, hU, h⟩ := hex (U₁.val ∪ U₂.val) (U₁.val.isCompact.union U₂.val.isCompact)
    ⟨⟨U, hU⟩, image_mono fun _ hx ↦ h (.inl hx), image_mono fun _ hx ↦ h (.inr hx)⟩
  have hcover (y : G ⧸ H) : y ∈ ⋃ U, O U := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨U, hU, hgU⟩ := hex {kerPart hι hN g} isCompact_singleton
    exact mem_iUnion.2 ⟨⟨U, hU⟩, g, hgU rfl, rfl⟩
  obtain ⟨⟨U, hUA⟩, hU⟩ := (mem_compactInduction_iff.1 f.property).2.elim_directed_cover O
    (fun U ↦ QuotientGroup.isOpenMap_coe _ (U.val.isOpen.preimage hc)) (fun y _ ↦ hcover y) hO
  refine ⟨U, hUA, isSupportedOver_iff.2 fun n hn ↦ ?_⟩
  replace hn := mt (cIndEvalOne_hom_hom_apply_apply X n _).trans hn
  obtain ⟨g, hg, hgn⟩ := hU (coindSupport_mk_inv_mem_iff.2 hn)
  have hng : (n : G) * g ∈ H := by simpa using H.inv_mem (QuotientGroup.eq.1 hgn)
  exact ⟨_, hg, mul_inv_kerPart_mem hι hN hHι n hng⟩

include hι hN hHι hex in
/-- **Supports of compactly induced vectors on the cosets of `N`.** Let `φ : G → L` be a continuous
homomorphism with kernel `N`, and let `ι : L → G` be a continuous homomorphism that is a section of
`φ`. Let `H` be a subgroup of `G` with `ι (φ h) ∈ H` for `h ∈ H`, and suppose that `N` is exhausted
by compact open subgroups of invertible pro-order. Then for `f` in `c-Ind_H^G σ` and `l ∈ L`, the
function `n ↦ f (n ι(l))` on `N` is supported on `(H ∩ N) U` for some compact open subgroup `U` of
`N` of invertible pro-order. In particular `U` satisfies the hypothesis of
`TauCeti.SmoothRep.cIndFunctorJacquetIso_hom_app_hom_hom_apply_mk`, where only the classes of the
values in the coinvariants of `H ∩ N` matter. -/
theorem exists_compactOpenSubgroup_forall_mul_inv_mem_of_cIndFunctor_obj
    (X : SmoothRep.{max v w} A H)
    (f : ((cIndFunctor.{u, v, w} A H).obj X).obj) (l : L) :
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧
      ∀ n : N, f.val.val (n * ι l) ≠ 0 → ∃ u ∈ U, (n * (u : N)⁻¹ : G) ∈ H := by
  obtain ⟨U, hU, hf⟩ :=
    exists_isSupportedOver_evalOne hι hN hHι hex X ((cInd.{u, v, w} X).ρ (ι l) f)
  refine ⟨U, hU, fun n hn ↦ isSupportedOver_iff.1 hf n fun h ↦ hn ?_⟩
  exact (cIndFunctor_obj_ρ_apply_val_val X (ι l) f n).symm.trans
    ((cIndEvalOne_hom_hom_apply_apply X n _).symm.trans h)

include hι hN hHι hex in
private theorem forall_exists_isSupportedOver_evalOne (X : SmoothRep.{max v w} A H)
    (f : cInd.{u, v, w} X) : ∃ U : CompactOpenSubgroup N,
      IsSupportedOver (cInd.{u, v, w} X).ρ H (evalOne X) U f :=
  (exists_isSupportedOver_evalOne hι hN hHι hex X f).imp fun _ ↦ And.right

end Support

end Prelim

/-! ### Cutting off and the coinvariants of `N` -/

section Coinvariants

variable {A : Type u} [CommRing A] [IsTopologicalGroup G] {φ : G →ₜ* L} {ι : L →ₜ* G}
  (hN : N = (φ : G →* L).ker) (hHι : ∀ h ∈ H, ι (φ h) ∈ H) (X : SmoothRep.{max v w} A H)

include hN in
/-- Cutting off along subsets of `L ⧸ ι⁻¹(H)` preserves the kernel of the coinvariants of `N`. -/
private theorem indicator_mem_ker {O : Set (L ⧸ H.comap (ι : L →* G))} (hO : IsClopen O)
    {f : cInd.{u, v, w} X} (hf : f ∈ Coinvariants.ker ((cInd.{u, v, w} X).ρ.comp N.subtype)) :
    X.obj.ρ.compactInductionIndicator (hO.preimage (continuous_cosetMap hHι)) f ∈
      Coinvariants.ker ((cInd.{u, v, w} X).ρ.comp N.subtype) := by
  refine coinvariantsKer_map_le ((cInd.{u, v, w} X).ρ.comp N.subtype)
    (ρ' := (cInd.{u, v, w} X).ρ.comp N.subtype) id
    (X.obj.ρ.compactInductionIndicator (hO.preimage (continuous_cosetMap hHι)))
    (fun n f ↦ ?_) ⟨f, hf, rfl⟩
  -- `N` acts trivially on `L ⧸ ι⁻¹(H)`, so the set is stable under `n`
  have h1 : (φ : G →* L) n = 1 := by simpa [hN] using n.property
  have e : (n : G) • (cosetMap hHι ⁻¹' O) = cosetMap hHι ⁻¹' O := by
    rw [← Group.preimage_smul_setₛₗ (φ : G →* L) (cosetMap hHι), h1, one_smul]
  have key := compactInductionIndicator_smul_apply (σ := X.obj.ρ)
    (hO.preimage (continuous_cosetMap hHι)) n f
  simp only [e] at key
  exact (congrArg _ (cInd_ρ_apply X n f)).trans (key.trans (cInd_ρ_apply X n _).symm)

/-! ### The fibres of the Jacquet module -/

variable [N.Normal]

section Fiber

-- The module underlying `(twist χ hχ).obj X` is by definition that of `X`, and the action on the
-- Jacquet module is stated for `jacquetFunctor`, not for `fiberFunctor`. So the equalities are
-- composed with `Eq.trans` instead of rewritten.

variable (χ : H →* Aˣ) (hχ : IsSmoothCharacter χ)

variable (N ι) in
/-- The Jacquet functor of `N ∩ H`, after a twist by `χ`, as a functor to smooth representations of
`ι⁻¹(H)`. -/
private abbrev fiberFunctor : SmoothRep.{w} A H ⥤ SmoothRep.{w} A (H.comap (ι : L →* G)) :=
  twist χ hχ ⋙ jacquetFunctor A (N.subgroupOf H) (ι.subgroupComap H)

variable (N ι) in
/-- The projection `TauCeti.SmoothRep.jacquetMk` of the twist of a representation onto its Jacquet
module, as a linear map on the original module. This is a definition and not an abbreviation,
because comparing unfolded terms below is slow. -/
private def fiberMk (X : SmoothRep.{w} A H) : X.obj →ₗ[A] ((fiberFunctor N ι χ hχ).obj X).obj :=
  (jacquetMk A (N.subgroupOf H) (ι.subgroupComap H) ((twist χ hχ).obj X)).hom.hom.toLinearMap

private theorem fiberMk_apply (X : SmoothRep.{w} A H) (v : X.obj) : fiberMk N ι χ hχ X v =
    Coinvariants.mk (((twist χ hχ).obj X).obj.ρ.comp (N.subgroupOf H).subtype) v :=
  jacquetMk_hom_hom_apply (N.subgroupOf H) (ι.subgroupComap H) ((twist χ hχ).obj X) v

private theorem fiberMk_surjective (X : SmoothRep.{w} A H) : Surjective (fiberMk N ι χ hχ X) :=
  jacquetMk_surjective _ _ _

private theorem fiberMk_apply_of_mem (X : SmoothRep.{w} A H) (m : H) (hm : (m : G) ∈ N)
    (h1 : χ m = 1) (v : X.obj) : fiberMk N ι χ hχ X (X.obj.ρ m v) = fiberMk N ι χ hχ X v := by
  refine (fiberMk_apply χ hχ X _).trans <| .trans (congrArg _ ?_) <| (Coinvariants.mk_self_apply
    (((twist χ hχ).obj X).obj.ρ.comp (N.subgroupOf H).subtype) ⟨m, hm⟩ v).trans
      (fiberMk_apply χ hχ X v).symm
  exact .trans (by rw [h1, one_smul]) (twist_obj_obj_ρ_apply χ hχ X m v).symm

private theorem fiberMk_apply_section (X : SmoothRep.{w} A H) (s : H.comap (ι : L →* G))
    (v : X.obj) : ((fiberFunctor N ι χ hχ).obj X).obj.ρ s (fiberMk N ι χ hχ X v) =
      χ (ι.subgroupComap H s) • fiberMk N ι χ hχ X (X.obj.ρ (ι.subgroupComap H s) v) := by
  refine (congrArg (((fiberFunctor N ι χ hχ).obj X).obj.ρ s) (fiberMk_apply χ hχ X v)).trans <|
    (jacquetFunctor_obj_obj_ρ_apply_mk (N.subgroupOf H) (ι.subgroupComap H)
      ((twist χ hχ).obj X) s v).trans <| (fiberMk_apply χ hχ X _).symm.trans ?_
  exact (congrArg (fiberMk N ι χ hχ X) (twist_obj_obj_ρ_apply χ hχ X _ v)).trans
    ((fiberMk N ι χ hχ X).map_smul_of_tower _ _)

private theorem fiberMk_eq_zero_iff (h1 : N.subgroupOf H ≤ χ.ker) (X : SmoothRep.{w} A H)
    (v : X.obj) : fiberMk N ι χ hχ X v = 0 ↔
      v ∈ Coinvariants.ker (X.obj.ρ.comp (N.subgroupOf H).subtype) := by
  rw [← charTwist_comp_subtype_of_le_ker χ X.obj.ρ h1]
  exact jacquetMk_eq_zero_iff (N.subgroupOf H) (ι.subgroupComap H) ((twist χ hχ).obj X) v

private theorem mem_ker_of_fiberMk_eq_zero (h1 : N.subgroupOf H ≤ χ.ker) (X : SmoothRep.{w} A H)
    (v : X.obj) (hv : fiberMk N ι χ hχ X v = 0) :
    v ∈ Coinvariants.ker (X.obj.ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))) :=
  coinvariantsKer_map_le (X.obj.ρ.comp (N.subgroupOf H).subtype)
    (ρ' := X.obj.ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H)))
    (fun m ↦ ⟨m, m.val.property, m.property⟩) LinearMap.id (fun _ _ ↦ rfl)
    ⟨v, (fiberMk_eq_zero_iff χ hχ h1 X v).1 hv, rfl⟩

private theorem fiberMk_map {X X' : SmoothRep.{w} A H} (a : X ⟶ X') (v : X.obj) :
    fiberMk N ι χ hχ X' (a.hom.hom v) =
      ((fiberFunctor N ι χ hχ).map a).hom.hom (fiberMk N ι χ hχ X v) :=
  (congrArg (fiberMk N ι χ hχ X') (twist_map_hom_hom_apply χ hχ a v).symm).trans <|
    congrArg (fun k ↦ k.hom.hom v)
      (jacquetMk_naturality (N.subgroupOf H) (ι.subgroupComap H) ((twist χ hχ).map a))

end Fiber

end Coinvariants

variable {A : Type u} [CommRing A] [NonarchimedeanGroup G] [IsTopologicalGroup L] [N.Normal]

variable {φ : G →ₜ* L} {ι : L →ₜ* G} (hι : ∀ l, φ (ι l) = l) (hN : N = (φ : G →* L).ker)
  (hHι : ∀ h ∈ H, ι (φ h) ∈ H)
  (hex : ∀ C : Set N, IsCompact C →
    ∃ U : CompactOpenSubgroup N, HasUnitProOrder A U.toSubgroup ∧ C ⊆ U)

variable (hH : IsClosed (H.subgroupOf N : Set N)) {U₀ : CompactOpenSubgroup N}
  (h₀ : HasUnitProOrder A U₀.toSubgroup)

-- `H` normalizes `H ∩ N`, because `N` is normal. The private lemmas take this as an argument, so
-- that the statements with the quotient conjugation modulus are shorter.
variable {hHM : H ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G)}

/-! ### The integral of a compactly induced vector -/

section Integral

variable (X : SmoothRep.{max v v' w} A H) (Y : SmoothRep.{max v v' w} A (H.comap (ι : L →* G)))
  (p : X.obj →ₗ[A] Y.obj) (hp : ∀ m : H, (m : G) ∈ N → ∀ v, p (X.obj.ρ m v) = p v)
  (hpY : ∀ s v, Y.obj.ρ s (p v) =
    quotientConjModulus le_normalizer_of_normal hHM hH h₀ (ι.subgroupComap H s) •
      p (X.obj.ρ (ι.subgroupComap H s) v))

include hι hN hHι hex in
omit [IsTopologicalGroup L] [N.Normal] in
private theorem forall_exists_isSupportedOver_comp_evalOne (f : cInd.{u, v, max v' w} X) :
    ∃ U : CompactOpenSubgroup N,
      IsSupportedOver (cInd.{u, v, max v' w} X).ρ H (p ∘ₗ evalOne.{u, v, max v' w} X) U f :=
  (forall_exists_isSupportedOver_evalOne.{u, v, v', max v' w} hι hN hHι hex X f).imp fun _ h ↦
    h.of_forall_eq_zero fun _ h0 ↦ (congrArg p h0).trans (map_zero p)

include hp in
omit [IsTopologicalGroup L] [N.Normal] in
private theorem comp_evalOne_apply_of_mem (m : N) (hm : (m : G) ∈ H)
    (f : cInd.{u, v, max v' w} X) :
    (p ∘ₗ evalOne.{u, v, max v' w} X) ((cInd.{u, v, max v' w} X).ρ m f) =
      (p ∘ₗ evalOne.{u, v, max v' w} X) f :=
  (congrArg p (cIndEvalOne_hom_hom_apply_coe_apply.{u, v, max v' w} X ⟨m, hm⟩ f)).trans
    (hp ⟨m, hm⟩ m.property _)

/-- The integral over `(H ∩ N) \ N` of the class of a compactly induced vector. -/
private def integral : cInd.{u, v, max v' w} X →ₗ[A] Y.obj :=
  quotientIntegral (cInd.{u, v, max v' w} X).ρ (p ∘ₗ evalOne.{u, v, max v' w} X) hex
    (forall_exists_isSupportedOver_comp_evalOne hι hN hHι hex X Y p)
    (comp_evalOne_apply_of_mem X Y p hp) hH h₀

omit [IsTopologicalGroup L] in
include hpY in
private theorem integral_apply_section (f : cInd.{u, v, max v' w} X) (s : H.comap (ι : L →* G)) :
    integral hι hN hHι hex hH h₀ X Y p hp ((cInd.{u, v, max v' w} X).ρ (ι s) f) =
      Y.obj.ρ s (integral hι hN hHι hex hH h₀ X Y p hp f) := by
  let u : Aˣ := quotientConjModulus le_normalizer_of_normal hHM hH h₀ (ι.subgroupComap H s)
  let T : Y.obj →ₗ[A] Y.obj := ((u⁻¹ : Aˣ) : A) • Y.obj.ρ s
  have hT (w : Y.obj) : T w = u⁻¹ • Y.obj.ρ s w := by
    simp only [T, LinearMap.smul_apply, Units.smul_def]
  rw [← ContinuousMonoidHom.subgroupComap_apply_coe ι H s]
  refine (quotientIntegral_apply_apply_eq_smul _ _ _ _ _ hH h₀ le_normalizer_of_normal hHM
    (ι.subgroupComap H s) T fun n ↦ ?_).trans ?_
  · have h1 : evalOne.{u, v, max v' w} X _ = X.obj.ρ _ (evalOne.{u, v, max v' w} X _) :=
      cIndEvalOne_hom_hom_apply_coe_apply.{u, v, max v' w} X (ι.subgroupComap H s)
        ((cInd.{u, v, max v' w} X).ρ n f)
    refine (congrArg p h1).trans ?_
    rw [LinearMap.comp_apply, hT, hpY s, inv_smul_smul]
  · rw [hT]
    exact smul_inv_smul u _

omit [IsTopologicalGroup L] [N.Normal] in
private theorem integral_apply_unipotent (f : cInd.{u, v, max v' w} X) {n : G} (hn : n ∈ N) :
    integral hι hN hHι hex hH h₀ X Y p hp ((cInd.{u, v, max v' w} X).ρ n f) =
      integral hι hN hHι hex hH h₀ X Y p hp f :=
  quotientIntegral_apply_apply _ _ _ _ _ hH h₀ ⟨n, hn⟩ f

omit [IsTopologicalGroup L] [N.Normal] in
private theorem integral_eq_zero {f : cInd.{u, v, max v' w} X} (hf : ∀ n ∈ N, f.val.val n = 0) :
    integral hι hN hHι hex hH h₀ X Y p hp f = 0 :=
  quotientIntegral_eq_zero _ _ _ _ _ hH h₀ fun n ↦
    (congrArg p ((cIndEvalOne_hom_hom_apply_apply.{u, v, max v' w} X n f).trans
      (hf n n.property))).trans (map_zero p)

/-- The integral as an intertwining map on the restriction of `c-Ind_H^G X` along `ι`. -/
private def integralIntertwining : IntertwiningMap
    (((cInd.{u, v, max v' w} X).ρ.comp (ι : L →* G)).comp (H.comap (ι : L →* G)).subtype)
    Y.obj.ρ where
  toLinearMap := integral hι hN hHι hex hH h₀ X Y p hp
  isIntertwining' s :=
    LinearMap.ext fun f ↦ integral_apply_section hι hN hHι hex hH h₀ X Y p hp hpY f s

include hι hN in
/-- The support of the transform of `f` is contained in the image of the support of `f`. -/
private theorem coindSupport_coindLift_integral_subset (f : cInd.{u, v, max v' w} X) :
    coindSupport ((integralIntertwining hι hN hHι hex hH h₀ X Y p hp hpY).coindLift f) ⊆
      cosetMap hHι '' coindSupport f.val := by
  intro y hy
  obtain ⟨l, rfl⟩ := QuotientGroup.isOpenQuotientMap_mk_inv.surjective y
  rw [coindSupport_mk_inv_mem_iff, IntertwiningMap.coindLift_apply_apply] at hy
  by_contra hc
  refine hy (integral_eq_zero hι hN hHι hex hH h₀ X Y p hp fun n hn ↦ ?_)
  by_contra h0
  refine hc ⟨((n * ι l)⁻¹ : G), coindSupport_mk_inv_mem_iff.2 fun h ↦ h0 ?_, ?_⟩
  · exact (cIndFunctor_obj_ρ_apply_val_val.{u, v, max v' w} X (ι l) f n).trans h
  · rw [cosetMap_mk_mul_inv hN hHι hn, hι]

/-- **The transform of a compactly induced vector**: `l ↦ ∫ p (f (n ι(l))) dn`. -/
private def transform :
    IntertwiningMap ((cInd.{u, v, max v' w} X).ρ.comp (ι : L →* G)) (cInd.{u, v', max v w} Y).ρ :=
  (integralIntertwining hι hN hHι hex hH h₀ X Y p hp hpY).coindLift.codRestrict
    Y.obj.ρ.compactInduction fun f ↦ by
    have : (cInd.{u, v, max v' w} X).ρ.IsSmooth :=
      ((cIndFunctor.{u, v, max v' w} A H).obj X).property
    have : IsSmooth ((cInd.{u, v, max v' w} X).ρ.comp (ι : L →* G)) := IsSmooth.comp ι.continuous
    have hF := IntertwiningMap.apply_mem_smoothVectors
      (integralIntertwining hι hN hHι hex hH h₀ X Y p hp hpY).coindLift
      (IsSmooth.mem_smoothVectors f)
    exact mem_compactInduction_iff.2 ⟨hF, ((mem_compactInduction_iff.1 f.property).2.image
      (continuous_cosetMap hHι)).of_isClosed_subset (isClosed_coindSupport_of_mem_smoothVectors hF)
        (coindSupport_coindLift_integral_subset hι hN hHι hex hH h₀ X Y p hp hpY f)⟩

/-- The value of the transform of `f` at `l` is the integral of `ι(l) f`. -/
private theorem transform_apply (f : cInd.{u, v, max v' w} X) (l : L) :
    (transform hι hN hHι hex hH h₀ X Y p hp hpY f).val.val l =
      integral hι hN hHι hex hH h₀ X Y p hp ((cInd.{u, v, max v' w} X).ρ (ι l) f) :=
  (congrArg (fun F : Y.obj.ρ.coindV (H.comap (ι : L →* G)).subtype ↦ F.val l)
    (IntertwiningMap.codRestrict_apply_coe _ _ _ f)).trans
      (IntertwiningMap.coindLift_apply_apply _ f l)

omit [IsTopologicalGroup L] [N.Normal] in
private theorem integral_congr {f g : cInd.{u, v, max v' w} X}
    (hfg : ∀ n ∈ N, f.val.val n = g.val.val n) :
    integral hι hN hHι hex hH h₀ X Y p hp f = integral hι hN hHι hex hH h₀ X Y p hp g :=
  quotientIntegral_congr _ _ _ _ _ hH h₀ fun n ↦ congrArg p <|
    (cIndEvalOne_hom_hom_apply_apply.{u, v, max v' w} X n f).trans <|
      (hfg n n.property).trans (cIndEvalOne_hom_hom_apply_apply.{u, v, max v' w} X n g).symm

/-- The transform commutes with cutting off along clopen subsets of `L ⧸ ι⁻¹(H)`. -/
private theorem transform_indicator {O : Set (L ⧸ H.comap (ι : L →* G))} (hO : IsClopen O)
    (f : cInd.{u, v, max v' w} X) :
    transform hι hN hHι hex hH h₀ X Y p hp hpY
        (X.obj.ρ.compactInductionIndicator (hO.preimage (continuous_cosetMap hHι)) f) =
      Y.obj.ρ.compactInductionIndicator hO (transform hι hN hHι hex hH h₀ X Y p hp hpY f) := by
  refine cIndFunctor_obj_ext.{u, v', max v w} fun l ↦
    (transform_apply hι hN hHι hex hH h₀ X Y p hp hpY _ l).trans ?_
  have hm {n : G} (hn : n ∈ N) : (((n * ι l)⁻¹ : G) : G ⧸ H) ∈ cosetMap hHι ⁻¹' O ↔
      ((l⁻¹ : L) : L ⧸ H.comap (ι : L →* G)) ∈ O := by
    rw [mem_preimage, cosetMap_mk_mul_inv hN hHι hn, hι]
  by_cases hl : ((l⁻¹ : L) : L ⧸ H.comap (ι : L →* G)) ∈ O
  · refine .trans ?_ ((compactInductionIndicator_apply_of_mem (σ := Y.obj.ρ) hO _ hl).trans
      (transform_apply hι hN hHι hex hH h₀ X Y p hp hpY f l)).symm
    refine integral_congr hι hN hHι hex hH h₀ X Y p hp fun n hn ↦ ?_
    exact (cIndFunctor_obj_ρ_apply_val_val.{u, v, max v' w} X (ι l) _ n).trans <|
      (compactInductionIndicator_apply_of_mem (σ := X.obj.ρ) _ f ((hm hn).2 hl)).trans
        (cIndFunctor_obj_ρ_apply_val_val.{u, v, max v' w} X (ι l) f n).symm
  · refine .trans ?_ (compactInductionIndicator_apply_of_notMem (σ := Y.obj.ρ) hO _ hl).symm
    refine integral_eq_zero hι hN hHι hex hH h₀ X Y p hp fun n hn ↦ ?_
    exact (cIndFunctor_obj_ρ_apply_val_val.{u, v, max v' w} X (ι l) _ n).trans
      (compactInductionIndicator_apply_of_notMem (σ := X.obj.ρ) _ f (mt (hm hn).1 hl))

/-! ### The kernel of the transform -/

omit [NonarchimedeanGroup G] [N.Normal] in
/-- For `l ∈ L` and an open subgroup `K`, the points `[(l k)⁻¹]` with `ι k ∈ K` form a clopen
subset of `L ⧸ ι⁻¹(H)`. -/
private theorem isClopen_image_section (H : Subgroup G) (K : OpenSubgroup G) (l : L) :
    IsClopen ((fun x : L ↦ ((x⁻¹ : L) : L ⧸ H.comap (ι : L →* G))) ''
      ((l * ·) '' {k | ι k ∈ K})) := by
  have e : {k | ι k ∈ K} = (K.comap (ι : L →* G) ι.continuous : Set L) :=
    Set.ext fun _ ↦ OpenSubgroup.mem_comap.symm
  rw [e]
  exact QuotientGroup.isClopen_image_mk_inv_mul_openSubgroup l _

omit [N.Normal] in
include hι hN in
/-- If `f` vanishes on `N ι(l)` and is fixed by `K`, then the cut-off of `f` along the
neighbourhood of `[l⁻¹]` given by `K` is zero. -/
private theorem indicator_eq_zero {f : cInd.{u, v, max v' w} X} {K : OpenSubgroup G}
    (hK : ∀ k ∈ K, (cInd.{u, v, max v' w} X).ρ k f = f) {l : L}
    (hf : ∀ n ∈ N, f.val.val (n * ι l) = 0) :
    X.obj.ρ.compactInductionIndicator
      ((isClopen_image_section H K l).preimage (continuous_cosetMap hHι)) f = 0 := by
  -- a vector of `cInd X` is by definition one of `X.obj.ρ.compactInduction`, where cut-offs live
  refine cIndFunctor_obj_ext.{u, v, max v' w} fun x ↦ ?_
  rw [Submodule.coe_zero, Submodule.coe_zero, Pi.zero_apply]
  by_cases hx : ((x⁻¹ : G) : G ⧸ H) ∈ cosetMap hHι ⁻¹' ((fun x : L ↦
      ((x⁻¹ : L) : L ⧸ H.comap (ι : L →* G))) '' ((l * ·) '' {k | ι k ∈ K}))
  · refine (compactInductionIndicator_apply_of_mem (σ := X.obj.ρ) _ f hx).trans ?_
    obtain ⟨_, ⟨k, hk, rfl⟩, hxk⟩ := hx
    rw [Subgroup.quotientMapₑ_mk, MonoidHom.coe_ofClass, map_inv] at hxk
    have hs : ι (φ x * (l * k)⁻¹) ∈ H := QuotientGroup.mk_inv_eq_mk_inv_iff.1 hxk.symm
    obtain ⟨h, hh, n, hn, rfl⟩ : ∃ h ∈ H, ∃ n ∈ N, x = h * (n * ι l * ι k) := by
      refine ⟨_, hs, (ι (φ x * (l * k)⁻¹))⁻¹ * x * (ι l * ι k)⁻¹, ?_, by group⟩
      rw [hN, MonoidHom.mem_ker]
      simp [hι, mul_assoc]
    refine (f.val.property ⟨h, hh⟩ (n * ι l * ι k)).trans ?_
    have h0 : f.val.val (n * ι l * ι k) = 0 :=
      ((cIndFunctor_obj_ρ_apply_val_val.{u, v, max v' w} X (ι k) f _).symm.trans <|
        congrArg (fun f : cInd.{u, v, max v' w} X ↦ f.val.val _) (hK _ hk)).trans (hf n hn)
    rw [h0, map_zero]
  · exact compactInductionIndicator_apply_of_notMem (σ := X.obj.ρ) _ f hx

variable (hker : ∀ v, p v = 0 →
  v ∈ Coinvariants.ker (X.obj.ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))))

omit [IsTopologicalGroup L] [N.Normal] in
include hker in
/-- If the integral of `f` is zero, some average of `f` vanishes on `N`. -/
private theorem exists_averageOver_eq_zero [IsSmooth (cInd.{u, v, max v' w} X).ρ]
    {f : cInd.{u, v, max v' w} X} (hf : integral hι hN hHι hex hH h₀ X Y p hp f = 0) :
    ∃ (U : CompactOpenSubgroup N) (hU : HasUnitProOrder A U.toSubgroup),
      ∀ n ∈ N, (averageOver (cInd.{u, v, max v' w} X).ρ U hU f).val.val n = 0 := by
  have : X.obj.ρ.IsSmooth := X.property
  have : IsSmooth (X.obj.ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))) :=
    IsSmooth.comp (continuous_inclusion inf_le_left)
  obtain ⟨U, hU, h⟩ := exists_forall_map_apply_averageOver_eq_zero _ _ hex _ _ hH h₀
    (σ := X.obj.ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H)))
    (ev := evalOne.{u, v, max v' w} X)
    (fun m f ↦ cIndEvalOne_hom_hom_apply_coe_apply.{u, v, max v' w} X
      (Subgroup.inclusion inf_le_left m) f)
    (fun g hg ↦ hker _ hg)
    (forall_exists_isSupportedOver_evalOne.{u, v, v', max v' w} hι hN hHι hex X _) hf
  exact ⟨U, hU, fun n hn ↦
    (cIndEvalOne_hom_hom_apply_apply.{u, v, max v' w} X n _).symm.trans (h ⟨n, hn⟩)⟩

include hker in
/-- The kernel of the transform is contained in the kernel of the coinvariants of `N`. The other
inclusion follows from `transform_apply_unipotent`. -/
private theorem mem_ker_of_transform_eq_zero {f : cInd.{u, v, max v' w} X}
    (hf : ∀ l, (transform hι hN hHι hex hH h₀ X Y p hp hpY f).val.val l = 0) :
    f ∈ Coinvariants.ker ((cInd.{u, v, max v' w} X).ρ.comp N.subtype) := by
  set ρ := (cInd.{u, v, max v' w} X).ρ
  have : ρ.IsSmooth := ((cIndFunctor.{u, v, max v' w} A H).obj X).property
  refine mem_of_forall_exists_compactInductionIndicator_mem (σ := X.obj.ρ)
    (S := (Coinvariants.ker (ρ.comp N.subtype)).toAddSubgroup)
    (𝒰 := {U | ∃ O, IsClopen O ∧ cosetMap hHι ⁻¹' O = U})
    (by rintro _ ⟨O, hO, rfl⟩; exact hO.preimage (continuous_cosetMap hHι)) ?_ fun y _ ↦ ?_
  · rintro _ ⟨O, hO, rfl⟩ g hg
    exact indicator_mem_ker.{u, v, v', max v' w} hN hHι X hO hg
  · obtain ⟨g, rfl⟩ := QuotientGroup.isOpenQuotientMap_mk_inv.surjective y
    set l := φ g
    -- an average of `ρ (ι l) f` vanishes on `N`; translate it back
    obtain ⟨U, hU, hUf⟩ := exists_averageOver_eq_zero hι hN hHι hex hH h₀ X Y p hp hker
      ((transform_apply hι hN hHι hex hH h₀ X Y p hp hpY f l).symm.trans (hf l))
    let f' := ρ (ι l)⁻¹ (averageOver ρ U hU (ρ (ι l) f))
    have hff' : f - f' ∈ Coinvariants.ker (ρ.comp N.subtype) := by
      have h := Coinvariants.le_comap_ker ρ N (ι l)⁻¹ (averageOver_sub_mem_ker ρ hU (ρ (ι l) f))
      rw [Submodule.mem_comap, map_sub, inv_self_apply] at h
      exact sub_mem_comm_iff.1 h
    have hf' (n) (hn : n ∈ N) : f'.val.val (n * ι l) = 0 := by
      refine .trans ?_ (hUf n hn)
      exact (cIndFunctor_obj_ρ_apply_val_val.{u, v, max v' w} X (ι l)⁻¹ _ _).trans
        (by rw [mul_inv_cancel_right])
    let K : OpenSubgroup G := ⟨ρ.stabilizer f', IsSmooth.isOpen_stabilizer f'⟩
    refine ⟨_, ⟨_, isClopen_image_section H K l, rfl⟩,
      ⟨l, ⟨1, by simp [K], mul_one l⟩,
        by rw [Subgroup.quotientMapₑ_mk, MonoidHom.coe_ofClass, map_inv]⟩, ?_⟩
    have h0 := indicator_eq_zero hι hN hHι X (K := K) (fun k hk ↦ mem_stabilizer.1 hk) hf'
    have h1 := indicator_mem_ker.{u, v, v', max v' w} hN hHι X (isClopen_image_section H K l) hff'
    -- not rewritten, because `f - f'` is formed in `cInd X` and not in `X.obj.ρ.compactInduction`
    have h2 := (map_sub (X.obj.ρ.compactInductionIndicator _) f f').trans
      ((congrArg (_ - ·) h0).trans (sub_zero (X.obj.ρ.compactInductionIndicator _ f)))
    exact (congrArg (· ∈ Coinvariants.ker (ρ.comp N.subtype)) h2).mp h1

/-! ### Surjectivity of the transform -/

omit [IsTopologicalGroup L] [N.Normal] in
include hι hN hHι h₀ in
/-- Every vector `v` is the value at `1` of a compactly induced vector which is fixed by `U` and
whose restriction to `N` is supported on `(H ∩ N) U`, for some compact open subgroup `U` of `N`. -/
private theorem exists_isSupportedOver_evalOne_eq [WeaklyLocallyCompactSpace G] (v : X.obj) :
    ∃ (U : CompactOpenSubgroup N) (f : cInd.{u, v, max v' w} X), HasUnitProOrder A U.toSubgroup ∧
      IsSupportedOver (cInd.{u, v, max v' w} X).ρ H (evalOne.{u, v, max v' w} X) U f ∧
        (∀ u ∈ U, (cInd.{u, v, max v' w} X).ρ (u : N) f = f) ∧
          evalOne.{u, v, max v' w} X f = v := by
  have : X.obj.ρ.IsSmooth := X.property
  -- a compact open subgroup `K` of `G`, stable under `ι ∘ φ`, whose trace on `H` fixes `v` and
  -- whose trace on `N` lies in `U₀`
  obtain ⟨S, hS, hSv⟩ :=
    exists_mem_nhds_one_forall_apply_eq (IsSmooth.isOpen_stabilizer (ρ := X.obj.ρ) v) 1
  obtain ⟨T, hT, hTU⟩ := (mem_nhds_subtype _ (1 : N) _).1 U₀.mem_nhds_one
  obtain ⟨K₀, -, hK₀⟩ :=
    CompactOpenSubgroup.nhds_one_hasBasis.mem_iff.1 (Filter.inter_mem hS hT)
  let K : OpenSubgroup G := K₀.toOpenSubgroup ⊓
    K₀.toOpenSubgroup.comap ((ι : L →* G).comp (φ : G →* L)) (ι.continuous.comp φ.continuous)
  have hKmem {k : G} : k ∈ K ↔ k ∈ K₀ ∧ ι (φ k) ∈ K₀ := by
    simp only [K, OpenSubgroup.mem_inf, OpenSubgroup.mem_comap, MonoidHom.comp_apply,
      MonoidHom.coe_ofClass, CompactOpenSubgroup.mem_toOpenSubgroup]
  have hKK₀ {k : G} (hk : k ∈ K) : k ∈ K₀ := (hKmem.1 hk).1
  have hKι {k : G} (hk : k ∈ K) : ι (φ k) ∈ K :=
    hKmem.2 ⟨(hKmem.1 hk).2, by rw [hι]; exact (hKmem.1 hk).2⟩
  have hKU {n : N} (hn : (n : G) ∈ K) : n ∈ U₀ := hTU (hK₀ (hKK₀ hn)).2
  have hKc : IsCompact (K : Set G) := K₀.isCompact.of_isClosed_subset K.isClosed fun _ ↦ hKK₀
  -- the function supported on `H K` with the value `v` on `K`
  obtain ⟨f, hf, hfK, hf1, hfs⟩ := exists_mem_compactInduction_le_stabilizer_val_eq
    (σ := X.obj.ρ) hKc 1 fun h hh ↦ hSv h (hK₀ (hKK₀ hh)).1
  let f' : cInd.{u, v, max v' w} X := ⟨f, hf⟩
  -- its restriction to `N` is supported on `(H ∩ N) U` for the trace `U` of `K` on `N`
  let U : CompactOpenSubgroup N := ⟨K.comap N.subtype continuous_subtypeVal,
    U₀.isCompact.of_isClosed_subset (K.isClosed.preimage continuous_subtypeVal)
      fun _ hn ↦ hKU hn⟩
  have hU : HasUnitProOrder A U.toSubgroup :=
    HasUnitProOrder.mono_openSubgroup (H := U.toOpenSubgroup) (K := U₀.toOpenSubgroup) h₀
      U₀.isCompact fun _ hn ↦ hKU hn
  refine ⟨U, f', hU, isSupportedOver_iff.2 fun n hn ↦ ?_,
    fun u hu ↦ Subrepresentation.toRepresentation_apply_coe.2 (mem_stabilizer.1 (hfK hu)),
    (cIndEvalOne_hom_hom_apply.{u, v, max v' w} X f').trans hf1⟩
  replace hn := mt (cIndEvalOne_hom_hom_apply_apply.{u, v, max v' w} X n _).trans hn
  obtain ⟨_, ⟨k, hk, rfl⟩, hkn⟩ := hfs (coindSupport_mk_inv_mem_iff.2 hn)
  have hnk : (n : G) * (1 * k)⁻¹ ∈ H := QuotientGroup.mk_inv_eq_mk_inv_iff.1 hkn.symm
  rw [one_mul] at hnk
  have hkU : (kerPart hι hN k⁻¹ : G) ∈ K := by
    simpa [coe_kerPart] using K.mul_mem (K.inv_mem (hKι hk)) hk
  exact ⟨_, hkU, mul_inv_kerPart_mem hι hN hHι n hnk⟩

omit [IsTopologicalGroup L] [N.Normal] in
/-- Every value of `p` is the integral of a compactly induced vector. -/
private theorem exists_integral_eq [WeaklyLocallyCompactSpace G] (v : X.obj) :
    ∃ f, integral hι hN hHι hex hH h₀ X Y p hp f = p v := by
  obtain ⟨U, f, hU, hfU, hf, rfl⟩ := exists_isSupportedOver_evalOne_eq hι hN hHι h₀ X v
  refine ⟨((isUnit_quotientVolume hH h₀ hU).unit⁻¹ : Aˣ) • f, ?_⟩
  refine (LinearMap.map_smul_of_tower _ _ _).trans (inv_smul_eq_iff.2 ?_)
  refine (quotientIntegral_eq _ _ _ _ _ hH h₀ hU (hfU.of_forall_eq_zero fun _ h0 ↦
    (congrArg p h0).trans (map_zero p))).trans ?_
  rw [averageOver_of_forall_apply_eq _ hU hf, Units.smul_def, IsUnit.unit_spec,
    LinearMap.comp_apply]

/-- The transform is surjective if `p` is. -/
private theorem transform_surjective [WeaklyLocallyCompactSpace G] (hpS : Surjective p) :
    Surjective (transform hι hN hHι hex hH h₀ X Y p hp hpY) := by
  intro F
  let T := (transform hι hN hHι hex hH h₀ X Y p hp hpY).toLinearMap
  refine LinearMap.mem_range.1 <|
    mem_of_forall_exists_compactInductionIndicator_mem (σ := Y.obj.ρ)
      (S := (LinearMap.range T).toAddSubgroup) (𝒰 := {U | IsClopen U}) (fun _ ↦ id) ?_ fun y _ ↦ ?_
  · rintro O hO _ ⟨f, rfl⟩
    exact ⟨_, transform_indicator hι hN hHι hex hH h₀ X Y p hp hpY hO f⟩
  · obtain ⟨l, rfl⟩ := QuotientGroup.isOpenQuotientMap_mk_inv.surjective y
    obtain ⟨v, hv⟩ := hpS (F.val.val l)
    obtain ⟨f₁, hf₁⟩ := exists_integral_eq hι hN hHι hex hH h₀ X Y p hp v
    let g := (cInd.{u, v, max v' w} X).ρ (ι l)⁻¹ f₁
    have hg : (T g).val.val l = F.val.val l := by
      refine (transform_apply hι hN hHι hex hH h₀ X Y p hp hpY g l).trans <|
        (congrArg (integral hι hN hHι hex hH h₀ X Y p hp) ?_).trans (hf₁.trans hv)
      exact self_inv_apply _ _ _
    obtain ⟨O, hO, hl, h0⟩ := exists_compactInductionIndicator_eq_zero (σ := Y.obj.ρ) (f := F - T g)
      (sub_eq_zero.2 hg.symm)
    refine ⟨O, hO, hl, _, (transform_indicator hι hN hHι hex hH h₀ X Y p hp hpY hO g).trans ?_⟩
    exact (sub_eq_zero.1 ((map_sub _ F (T g)).symm.trans h0)).symm

include hι in
/-- The transform is constant on the orbits of `N`. -/
private theorem transform_apply_unipotent (n : N) (f : cInd.{u, v, max v' w} X) :
    transform hι hN hHι hex hH h₀ X Y p hp hpY ((cInd.{u, v, max v' w} X).ρ n f) =
      transform hι hN hHι hex hH h₀ X Y p hp hpY f := by
  refine cIndFunctor_obj_ext.{u, v', max v w} fun l ↦ ?_
  have h := integral_apply_unipotent hι hN hHι hex hH h₀ X Y p hp
    ((cInd.{u, v, max v' w} X).ρ (ι l) f) (‹N.Normal›.conj_mem n n.property (ι l))
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp] at h
  exact (transform_apply hι hN hHι hex hH h₀ X Y p hp hpY _ l).trans
    (h.trans (transform_apply hι hN hHι hex hH h₀ X Y p hp hpY f l).symm)

/-- The transform is natural. -/
private theorem transform_map {X' : SmoothRep.{max v v' w} A H}
    {Y' : SmoothRep.{max v v' w} A (H.comap (ι : L →* G))} {p' : X'.obj →ₗ[A] Y'.obj}
    (hp' : ∀ m : H, (m : G) ∈ N → ∀ v, p' (X'.obj.ρ m v) = p' v)
    (hpY' : ∀ s v, Y'.obj.ρ s (p' v) =
      quotientConjModulus le_normalizer_of_normal hHM hH h₀ (ι.subgroupComap H s) •
        p' (X'.obj.ρ (ι.subgroupComap H s) v))
    (a : X ⟶ X') (b : Y ⟶ Y') (hab : ∀ v, p' (a.hom.hom v) = b.hom.hom (p v))
    (f : cInd.{u, v, max v' w} X) :
    transform hι hN hHι hex hH h₀ X' Y' p' hp' hpY'
        (((cIndFunctor.{u, v, max v' w} A H).map a).hom.hom f) =
      ((cIndFunctor.{u, v', max v w} A (H.comap (ι : L →* G))).map b).hom.hom
        (transform hι hN hHι hex hH h₀ X Y p hp hpY f) := by
  refine cIndFunctor_obj_ext.{u, v', max v w} fun l ↦
    (transform_apply hι hN hHι hex hH h₀ X' Y' p' hp' hpY' _ l).trans ?_
  let a' := ((cIndFunctor.{u, v, max v' w} A H).map a).hom.hom
  refine (congrArg (integral hι hN hHι hex hH h₀ X' Y' p' hp')
    (IntertwiningMap.isIntertwining _ _ a' (ι l) f).symm).trans ?_
  refine .trans ?_ ((cIndFunctor_map_hom_hom_apply_val_val.{u, v', max v w} b _ l).trans <|
    congrArg b.hom.hom (transform_apply hι hN hHι hex hH h₀ X Y p hp hpY f l)).symm
  -- the integral is natural for maps that are equivariant under `N`
  let v := (cInd.{u, v, max v' w} X).ρ (ι l) f
  have hres (x) : a'.res N.subtype x = a' x := congrFun (IntertwiningMap.coe_res a' N.subtype) x
  refine (congrArg (integral hι hN hHι hex hH h₀ X' Y' p' hp') (hres v).symm).trans ?_
  exact quotientIntegral_map _ (p ∘ₗ evalOne.{u, v, max v' w} X) _ _ _ hH h₀
    (p' ∘ₗ evalOne.{u, v, max v' w} X') _ _ (a'.res N.subtype) (b := b.hom.hom.toLinearMap)
    (f := v) fun n ↦ (congrArg (p' ∘ₗ evalOne.{u, v, max v' w} X') (hres _)).trans <|
      (congrArg (fun k ↦ p' (k.hom.hom ((cInd.{u, v, max v' w} X).ρ n v)))
        (cIndEvalOne_naturality.{u, v, max v' w} a)).trans (hab _)

/-- The transform as an isomorphism from the Jacquet module of the compactly induced
representation. -/
private def transformIso [WeaklyLocallyCompactSpace G] (hpS : Surjective p) :
    (jacquetFunctor A N ι).obj ((cIndFunctor.{u, v, max v' w} A H).obj X) ≅
      (cIndFunctor.{u, v', max v w} A (H.comap (ι : L →* G))).obj Y :=
  N.jacquetObjIso ι (transform hι hN hHι hex hH h₀ X Y p hp hpY).toLinearMap
    (transform_apply_unipotent hι hN hHι hex hH h₀ X Y p hp hpY)
    (fun _ hf ↦ mem_ker_of_transform_eq_zero hι hN hHι hex hH h₀ X Y p hp hpY hker fun l ↦
      congrArg (fun F : cInd.{u, v', max v w} Y ↦ F.val.val l) hf)
    (transform_surjective hι hN hHι hex hH h₀ X Y p hp hpY hpS)
    (IntertwiningMap.isIntertwining _ _ (transform hι hN hHι hex hH h₀ X Y p hp hpY))

private theorem transformIso_hom_apply_mk [WeaklyLocallyCompactSpace G] (hpS : Surjective p)
    (f : cInd.{u, v, max v' w} X) :
    (transformIso hι hN hHι hex hH h₀ X Y p hp hpY hker hpS).hom.hom.hom
      (Coinvariants.mk ((cInd.{u, v, max v' w} X).ρ.comp N.subtype) f) =
        transform hι hN hHι hex hH h₀ X Y p hp hpY f :=
  N.jacquetObjIso_hom_hom_hom_apply_mk ι _ _ _ _ _ f

private theorem transformIso_naturality [WeaklyLocallyCompactSpace G] (hpS : Surjective p)
    {X' : SmoothRep.{max v v' w} A H} {Y' : SmoothRep.{max v v' w} A (H.comap (ι : L →* G))}
    {p' : X'.obj →ₗ[A] Y'.obj}
    (hp' : ∀ m : H, (m : G) ∈ N → ∀ v, p' (X'.obj.ρ m v) = p' v)
    (hpY' : ∀ s v, Y'.obj.ρ s (p' v) =
      quotientConjModulus le_normalizer_of_normal hHM hH h₀ (ι.subgroupComap H s) •
        p' (X'.obj.ρ (ι.subgroupComap H s) v))
    (hker' : ∀ v, p' v = 0 →
      v ∈ Coinvariants.ker (X'.obj.ρ.comp (Subgroup.inclusion (inf_le_left : H ⊓ N ≤ H))))
    (hpS' : Surjective p') (a : X ⟶ X') (b : Y ⟶ Y')
    (hab : ∀ v, p' (a.hom.hom v) = b.hom.hom (p v)) :
    (jacquetFunctor A N ι).map ((cIndFunctor.{u, v, max v' w} A H).map a) ≫
        (transformIso hι hN hHι hex hH h₀ X' Y' p' hp' hpY' hker' hpS' :).hom =
      (transformIso hι hN hHι hex hH h₀ X Y p hp hpY hker hpS :).hom ≫
        (cIndFunctor.{u, v', max v w} A (H.comap (ι : L →* G))).map b :=
  -- the composites are unfolded to maps of modules, which `rw` does not see through
  ObjectProperty.hom_ext _ <| Rep.hom_ext <| IntertwiningMap.ext <| LinearMap.ext fun x ↦ by
    obtain ⟨f, rfl⟩ := Coinvariants.mk_surjective _ x
    refine (congrArg (transformIso hι hN hHι hex hH h₀ X' Y' p' hp' hpY' hker' hpS').hom.hom.hom
      (jacquetFunctor_map_hom_hom_apply_mk N ι ((cIndFunctor.{u, v, max v' w} A H).map a)
        f)).trans ?_
    refine (transformIso_hom_apply_mk hι hN hHι hex hH h₀ X' Y' p' hp' hpY' hker' hpS' _).trans ?_
    refine (transform_map hι hN hHι hex hH h₀ X Y p hp hpY hp' hpY' a b hab f).trans ?_
    exact congrArg ((cIndFunctor.{u, v', max v w} A (H.comap (ι : L →* G))).map b).hom.hom
      (transformIso_hom_apply_mk hι hN hHι hex hH h₀ X Y p hp hpY hker hpS f).symm

end Integral

/-! ### The Jacquet module of a compactly induced representation -/

include hex in
/-- The quotient conjugation modulus is trivial on `H ∩ N`, because `N` is exhausted by compact open
subgroups. -/
private theorem subgroupOf_le_ker :
    N.subgroupOf H ≤ (quotientConjModulus le_normalizer_of_normal hHM hH h₀).ker :=
  subgroupOf_le_ker_quotientConjModulus le_normalizer_of_normal hHM hH h₀ fun _ ↦
    (hex _ isCompact_singleton).imp fun _ hU ↦ singleton_subset_iff.1 hU.2

variable (N ι hHM) in
/-- The functor `X ↦ (δ ⊗ X)_{H ∩ N}`, for the quotient conjugation modulus `δ`. -/
private abbrev modulusFiber : SmoothRep.{w} A H ⥤ SmoothRep.{w} A (H.comap (ι : L →* G)) :=
  fiberFunctor N ι (quotientConjModulus le_normalizer_of_normal hHM hH h₀)
    (isSmoothCharacter_quotientConjModulus _ _ hH h₀)

variable (hHM) in
/-- The component at `X` of `TauCeti.SmoothRep.cIndFunctorJacquetIso`. -/
private def cIndJacquetObjIso [WeaklyLocallyCompactSpace G] (X : SmoothRep.{max v v' w} A H) :
    (jacquetFunctor A N ι).obj ((cIndFunctor.{u, v, max v' w} A H).obj X) ≅
      (cIndFunctor.{u, v', max v w} A (H.comap (ι : L →* G))).obj
        ((modulusFiber N ι hH h₀ hHM).obj X) :=
  (transformIso hι hN hHι hex hH h₀ X ((modulusFiber N ι hH h₀ hHM).obj X)
    (fiberMk N ι (quotientConjModulus le_normalizer_of_normal hHM hH h₀)
      (isSmoothCharacter_quotientConjModulus _ _ hH h₀) X)
    (fun m hm ↦ fiberMk_apply_of_mem _ _ X m hm (subgroupOf_le_ker hex hH h₀ hm))
    (fiberMk_apply_section _ _ X)
    (mem_ker_of_fiberMk_eq_zero _ _ (subgroupOf_le_ker hex hH h₀) X)
    (fiberMk_surjective _ _ X) :)

omit [IsTopologicalGroup L] in
/-- **The Jacquet module of a compactly induced representation.** Let `G` be a locally profinite
group, or any weakly locally compact nonarchimedean group. Let `φ : G → L` be a continuous
homomorphism with kernel `N`, and let `ι : L → G` be a continuous homomorphism that is a section of
`φ`. Let `H` be a subgroup of `G` with `ι (φ h) ∈ H` for `h ∈ H`, let `H ∩ N` be closed in `N`, as
it is for closed `H`, and suppose that `N` is exhausted by compact open subgroups of invertible
pro-order. Then

`(c-Ind_H^G σ)_N ≅ c-Ind_{ι⁻¹(H)}^L ((δ ⊗ σ)_{H ∩ N})`,

naturally in the smooth representation `σ` of `H`, where `δ` is
`TauCeti.HaarMeasureWithValues.quotientConjModulus`, which is trivial for `N ≤ H`
(`TauCeti.HaarMeasureWithValues.quotientConjModulus_eq_one`). The isomorphism is computed by
`TauCeti.SmoothRep.cIndFunctorJacquetIso_hom_app_hom_hom_apply_mk`. It depends on the choice of
`U₀` through the normalisation of the measure on `(H ∩ N) \ N`. -/
def cIndFunctorJacquetIso [WeaklyLocallyCompactSpace G] [SeparatelyContinuousMul L] :
    cIndFunctor.{u, v, max v' w} A H ⋙ jacquetFunctor A N ι ≅
      twist (quotientConjModulus le_normalizer_of_normal
          ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
            Subgroup.inf_normalizer_le_normalizer_inf) hH h₀)
          (isSmoothCharacter_quotientConjModulus _ _ hH h₀) ⋙
        jacquetFunctor A (N.subgroupOf H) (ι.subgroupComap H) ⋙
          cIndFunctor.{u, v', max v w} A (H.comap (ι : L →* G)) :=
  -- as a retract of `G`, `L` is a topological group
  have := (IsEmbedding.of_leftInverse hι φ.continuous ι.continuous).isInducing.isTopologicalGroup ι
  have hHM : H ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G) :=
    (le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  NatIso.ofComponents (fun X ↦ (cIndJacquetObjIso hι hN hHι hex hH h₀ hHM X :)) fun {X _} a ↦
    (transformIso_naturality (hHM := hHM) hι hN hHι hex hH h₀ X _ _ _ _ _ _ _ _ _ _ a
      ((modulusFiber N ι hH h₀ hHM).map a) (fiberMk_map _ _ a) :)

private theorem cIndFunctorJacquetIso_hom_app [WeaklyLocallyCompactSpace G]
    (X : SmoothRep.{max v v' w} A H) :
    (cIndFunctorJacquetIso.{u, v, v', w} hι hN hHι hex hH h₀).hom.app X =
      (cIndJacquetObjIso.{u, v, v', w} hι hN hHι hex hH h₀
        ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
          Subgroup.inf_normalizer_le_normalizer_inf) X :).hom := by
  rw [cIndFunctorJacquetIso]
  exact NatIso.ofComponents_hom_app _ _ X

omit [IsTopologicalGroup L] in
/-- The isomorphism sends the class of `f` to the function `l ↦ ∫_{(H ∩ N) \ N} [f (n ι(l))] dn`. If
`n ↦ [f (n ι(l))]` is supported on `(H ∩ N) U`, where `[v]` is the class of `v` in the coinvariants
of `H ∩ N`, its value at `l` is the volume of `(H ∩ N) \ (H ∩ N) U` times the class of the value at
`1` of the average of `ι(l) f` over `U`. There is even a `U` such that `(H ∩ N) U` supports
`n ↦ f (n ι(l))`, by
`TauCeti.SmoothRep.exists_compactOpenSubgroup_forall_mul_inv_mem_of_cIndFunctor_obj`. -/
theorem cIndFunctorJacquetIso_hom_app_hom_hom_apply_mk [WeaklyLocallyCompactSpace G]
    [SeparatelyContinuousMul L] (X : SmoothRep.{max v v' w} A H)
    (f : ((cIndFunctor.{u, v, max v' w} A H).obj X).obj) (l : L)
    {U : CompactOpenSubgroup N}
    (hU : HasUnitProOrder A U.toSubgroup)
    (hf : ∀ n : N, f.val.val (n * ι l) ∉
      Coinvariants.ker (X.obj.ρ.comp (N.subgroupOf H).subtype) → ∃ u ∈ U, (n * (u : N)⁻¹ : G) ∈ H) :
    (((cIndFunctorJacquetIso hι hN hHι hex hH h₀).hom.app X).hom.hom
      (Coinvariants.mk (((cIndFunctor.{u, v, max v' w} A H).obj X).obj.ρ.comp N.subtype)
        f)).val.val l =
      quotientVolume hH h₀ hU • Coinvariants.mk
        (((twist (quotientConjModulus le_normalizer_of_normal
          ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
            Subgroup.inf_normalizer_le_normalizer_inf) hH h₀)
          (isSmoothCharacter_quotientConjModulus _ _ hH h₀)).obj X).obj.ρ.comp
            (N.subgroupOf H).subtype)
          ((averageOver ((cIndFunctor.{u, v, max v' w} A H).obj X).obj.ρ U hU
            (((cIndFunctor.{u, v, max v' w} A H).obj X).obj.ρ (ι l) f)).val.val 1) := by
  -- as a retract of `G`, `L` is a topological group
  have := (IsEmbedding.of_leftInverse hι φ.continuous ι.continuous).isInducing.isTopologicalGroup ι
  have : ((cIndFunctor.{u, v, max v' w} A H).obj X).obj.ρ.IsSmooth :=
    ((cIndFunctor.{u, v, max v' w} A H).obj X).property
  have hHM : H ≤ Subgroup.normalizer ((H ⊓ N : Subgroup G) : Set G) :=
    (le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
      Subgroup.inf_normalizer_le_normalizer_inf
  -- the statement names the functors, and the lemmas `cInd X`, `modulusFiber` and `fiberMk`, which
  -- are the same only after unfolding, so the equalities are composed and not rewritten
  refine (congrArg (fun k ↦ (k.hom.hom (Coinvariants.mk ((cInd.{u, v, max v' w} X).ρ.comp N.subtype)
    f)).val.val l) (cIndFunctorJacquetIso_hom_app.{u, v, v', w} hι hN hHι hex hH h₀ X)).trans ?_
  refine (congrArg
    (fun F : cInd.{u, v', max v w} ((modulusFiber N ι hH h₀ hHM).obj X) ↦ F.val.val l)
    (transformIso_hom_apply_mk hι hN hHι hex hH h₀ X _ _ _ _ _ _ f)).trans ?_
  refine (transform_apply hι hN hHι hex hH h₀ X ((modulusFiber N ι hH h₀ hHM).obj X)
    (fiberMk N ι (quotientConjModulus le_normalizer_of_normal hHM hH h₀)
      (isSmoothCharacter_quotientConjModulus _ _ hH h₀) X)
    _ _ f l).trans ?_
  refine (quotientIntegral_eq _ _ _ _ _ hH h₀ hU (isSupportedOver_iff.2 fun n hn ↦ hf n
    fun h ↦ hn ?_)).trans ?_
  · refine (fiberMk_eq_zero_iff _ _ (subgroupOf_le_ker hex hH h₀) X _).2 ?_
    have e : evalOne.{u, v, max v' w} X ((cInd.{u, v, max v' w} X).ρ n
        ((cInd.{u, v, max v' w} X).ρ (ι l) f)) = f.val.val (n * ι l) :=
      (cIndEvalOne_hom_hom_apply_apply.{u, v, max v' w} X n _).trans
        (cIndFunctor_obj_ρ_apply_val_val.{u, v, max v' w} X (ι l) f n)
    exact (congrArg (· ∈ Coinvariants.ker _) e).mpr h
  · exact congrArg (quotientVolume hH h₀ hU • ·) <|
      (fiberMk_apply _ (isSmoothCharacter_quotientConjModulus _ _ hH h₀) X _).trans <|
        congrArg (Coinvariants.mk _) (cIndEvalOne_hom_hom_apply.{u, v, max v' w} X _)

include hι hN hex in
/-- **The Jacquet module of a representation induced from a subgroup containing `ι(L)`.** Suppose
that `H` contains `ι(L)`, so that `H` is the semidirect product of `L` and of `H ∩ N`, and that
`H ∩ N` acts trivially on `X`. Let `W` be a smooth representation of `L` on the module of `X`, on
which `l` acts by the action of `ι l` on `X` times the factor by which conjugation by `ι l` scales
the volumes of `(H ∩ N) \ N`. Then the Jacquet module of `c-Ind_H^G X` is isomorphic to `W`. -/
theorem nonempty_jacquetFunctor_cIndFunctor_obj_iso_of_forall_mem [WeaklyLocallyCompactSpace G]
    (hιH : ∀ l, ι l ∈ H) (X : SmoothRep.{max v v' w} A H)
    (W : SmoothRep.{max v v' w} A L) (T : X.obj ≃ₗ[A] W.obj)
    (hXN : ∀ n ∈ N.subgroupOf H, X.obj.ρ n = 1)
    (hT : ∀ l v, W.obj.ρ l (T v) =
      quotientConjModulus le_normalizer_of_normal
          ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
            Subgroup.inf_normalizer_le_normalizer_inf) hH h₀ ⟨ι l, hιH l⟩ •
        T (X.obj.ρ ⟨ι l, hιH l⟩ v)) :
    Nonempty ((jacquetFunctor A N ι).obj ((cIndFunctor.{u, v, max v' w} A H).obj X) ≅ W) := by
  have hδ := isSmoothCharacter_quotientConjModulus (A := A) (le_normalizer_of_normal (K := H))
    ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
      Subgroup.inf_normalizer_le_normalizer_inf) hH h₀
  have hδN := subgroupOf_le_ker_quotientConjModulus (A := A) le_normalizer_of_normal
    ((le_inf Subgroup.le_normalizer le_normalizer_of_normal).trans
      Subgroup.inf_normalizer_le_normalizer_inf) hH h₀ fun _ ↦
        (hex _ isCompact_singleton).imp fun _ hU ↦ singleton_subset_iff.1 hU.2
  have htop : H.comap (ι : L →* G) = ⊤ := eq_top_iff.2 fun l _ ↦ hιH l
  let R := (resFunctor A (⟨(H.comap (ι : L →* G)).subtype, continuous_subtypeVal⟩ :
    H.comap (ι : L →* G) →ₜ* L)).obj W
  -- The coinvariants of `H ∩ N` on `δ ⊗ X` are the restriction of `W` to `ι⁻¹(H) = L`.
  let I := (N.subgroupOf H).jacquetObjIso (ι.subgroupComap H) (V := (twist _ hδ).obj X) (W := R)
    T.toLinearMap
    (fun n v ↦ by
      refine congrArg T ((twist_obj_obj_ρ_apply _ hδ X _ v).trans ?_)
      rw [hXN n n.property, MonoidHom.mem_ker.1 (hδN n.property), one_smul]
      rfl)
    (fun v hv ↦ by
      rw [show v = 0 from T.map_eq_zero_iff.1 hv]
      exact zero_mem _)
    T.surjective fun l v ↦ by
      have hl : ι.subgroupComap H l = ⟨ι l, hιH l⟩ :=
        Subtype.ext (ContinuousMonoidHom.subgroupComap_apply_coe _ _ _)
      refine .trans ?_
        ((LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply _ W l) (T v)).trans (hT l v)).symm
      rw [← hl]
      exact (congrArg T (twist_obj_obj_ρ_apply _ hδ X _ v)).trans (T.map_smul_of_tower _ _)
  exact ⟨(cIndFunctorJacquetIso.{u, v, v', w} hι hN (fun _ _ ↦ hιH _) hex hH h₀).app X ≪≫
    (cIndFunctor.{u, v', max v w} A (H.comap (ι : L →* G))).mapIso I ≪≫
      cIndResIsoOfEqTop.{u, v', max v w} htop W⟩

end TauCeti.SmoothRep
