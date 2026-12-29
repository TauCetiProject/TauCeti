/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Bundle
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.LocalRing.Pullback
public import Mathlib.Topology.Category.CompHaus.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.RingTheory.MilnorSquare.PatchedModule
public import TauCeti.RingTheory.Pullback
public import TauCeti.Topology.ContinuousMap.Algebra
public import TauCeti.Topology.ContinuousMap.Compact
public import TauCeti.Topology.Instances.Shrink
public import TauCeti.Topology.TietzeExtension

/-!
# Continuous functions on a pushout of compact Hausdorff spaces

For maps `i : S ⟶ X` and `j : S ⟶ Y` of compact Hausdorff spaces, let `M = pushout i j` be their
pushout in `CompHaus`. Every point of `M` comes from `X` or from `Y`, and continuous maps
`f : X → T` and `g : Y → T` into a Hausdorff space `T` with `f ∘ i = g ∘ j` glue uniquely to a
continuous map on `M`. For a Hausdorff topological algebra `A`, this identifies the algebra
`C(M, A)` with the fibre product of `C(X, A)` and `C(Y, A)` over `C(S, A)`, the pairs of functions
that agree on `S`. For a normed ring `A` the identification preserves the supremum norm, and when
`i` is injective the restriction `C(X, A) → C(S, A)` is surjective for every `A` with the Tietze
extension property, such as `ℝ` and `ℂ`.

This is the function-algebra side of gluing compact spaces: the ring of continuous functions on a
space glued from `X` and `Y` along `S` is a fibre product of rings. When `i` is injective and `A`
has the Tietze extension property, one leg of this fibre product is surjective, so it is a Milnor
square, and by Milnor's patching theorem finitely generated projective modules over `C(M, A)`
correspond to modules over `C(X, A)` and `C(Y, A)` glued along `C(S, A)`.

## Main definitions

* `CompHaus.continuousMapPushoutDesc i j f g h`: the continuous map on `pushout i j` glued from
  `f : C(X, T)` and `g : C(Y, T)` agreeing on `S`, for a Hausdorff space `T`.
* `CompHaus.continuousMapPushoutAlgEquiv i j R A`: the `R`-algebra isomorphism of
  `C(pushout i j, A)` with the fibre product `AlgHom.pullback` of the restrictions
  `C(X, A) → C(S, A)` and `C(Y, A) → C(S, A)`.
* `CompHaus.pushoutHomeomorph`: a Hausdorff space covered by injective images of `X` and `Y` that
  meet exactly along `S` is homeomorphic to `pushout i j`.
* `CompHaus.compRightRingHom A f`: precomposition with `f` as a ring homomorphism, and
  `CompHaus.continuousMapPushoutRingEquiv i j A`: the same identification for the fibre product
  `RingHom.pullback` of rings. For commutative `A`,
  `CompHaus.continuousMapPushoutOpRingEquiv i j A` is the same map onto the opposite of the fibre
  product, whose left modules are the right modules over the fibre product.
* `CompHaus.pullbackRingEquivOfHomeomorph A e`: the fibre product as the ring of functions on a
  space homeomorphic to `pushout i j`.

## Main results

* `CompHaus.pushout_jointly_surjective`: every point of `pushout i j` lies in the image of `X` or of
  `Y`.
* `CompHaus.continuousMap_pushout_ext`: continuous maps on `pushout i j` are determined by their
  restrictions to `X` and `Y`.
* `CompHaus.exists_continuous_section_pushout`: continuous sections along the two legs that agree
  over `S` glue to a continuous section over the pushout, for a family with Hausdorff total space.
* `CompHaus.mem_patchedSubgroup_compRightRingHom_iff`: membership in the patched module
  `RingHom.patchedSubgroup` of rings of functions, read pointwise on `S`.
* `CompHaus.norm_continuousMap_pushout_eq_max`: for a seminormed additive group `E`, the supremum
  norm of `f : C(pushout i j, E)` is the maximum of the norms of its restrictions to `X` and `Y`.
  `CompHaus.norm_coe_continuousMapPushoutAlgEquiv_apply` restates this for the algebra isomorphism.
* `CompHaus.surjective_comp_of_injective`: restriction along an injective map of compact Hausdorff
  spaces is surjective on continuous maps into a Tietze extension space;
  `CompHaus.surjective_compRightAlgHom_of_injective` is its algebra form. Both specialise the
  closed-embedding statements `ContinuousMap.surjective_comp_of_isClosedEmbedding` and
  `ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding`.

## Implementation notes

The pushout in `CompHaus` is the Hausdorff quotient of the topological pushout, so the gluing of
maps is not read off from the topological pushout. It is obtained from the universal property in
`CompHaus`, applied to a copy of the compact image of the two maps in the universe of `X` and `Y`;
the target `T` may live in any universe.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Clutching Construction 4.7
  and Exercise 4.9.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72, Princeton
  University Press (1971), §2.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits

namespace CompHaus

universe u

variable {X Y S : CompHaus.{u}} (i : S ⟶ X) (j : S ⟶ Y)

/-- Every point of a pushout of compact Hausdorff spaces comes from one of the two spaces. -/
theorem pushout_jointly_surjective (m : (pushout i j : CompHaus.{u})) :
    (∃ x, pushout.inl i j x = m) ∨ ∃ y, pushout.inr i j y = m := by
  let K := Set.range (ConcreteCategory.hom (pushout.inl i j)) ∪
    Set.range (ConcreteCategory.hom (pushout.inr i j))
  have : CompactSpace K := ContinuousMap.compactSpace_range_union
    (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inl i j))
    (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inr i j))
  let a : X ⟶ CompHaus.of K :=
    CompHausLike.ofHom _ ⟨fun x ↦ ⟨pushout.inl i j x, .inl ⟨x, rfl⟩⟩, by fun_prop⟩
  let b : Y ⟶ CompHaus.of K :=
    CompHausLike.ofHom _ ⟨fun y ↦ ⟨pushout.inr i j y, .inr ⟨y, rfl⟩⟩, by fun_prop⟩
  have hab : i ≫ a = j ≫ b := by
    ext s
    simp only [a, b, ConcreteCategory.comp_apply, CompHausLike.hom_ofHom, ContinuousMap.coe_mk]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, pushout.condition]
  let incl : CompHaus.of K ⟶ pushout i j :=
    CompHausLike.ofHom _ ⟨Subtype.val, continuous_subtypeVal⟩
  have hid : pushout.desc a b hab ≫ incl = 𝟙 _ := by
    apply pushout.hom_ext <;> ext <;> simp [a, b, incl]
  -- The pushout factors through the union `K` of the two images, so every point lies in `K`.
  have hm : incl (pushout.desc a b hab m) = m := by
    rw [← ConcreteCategory.comp_apply, hid, ConcreteCategory.id_apply]
  simp only [incl, CompHausLike.hom_ofHom, ContinuousMap.coe_mk] at hm
  have hK := (pushout.desc a b hab m).property
  rw [Set.mem_union, Set.mem_range, Set.mem_range] at hK
  rwa [← hm]

variable {i j} in
/-- Two continuous maps on a pushout of compact Hausdorff spaces that agree on both legs are
equal. -/
theorem continuousMap_pushout_ext {T : Type*} [TopologicalSpace T]
    {f g : C((pushout i j : CompHaus.{u}), T)}
    (hl : ∀ x, f (pushout.inl i j x) = g (pushout.inl i j x))
    (hr : ∀ y, f (pushout.inr i j y) = g (pushout.inr i j y)) : f = g := by
  ext m
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m
  exacts [hl x, hr y]

section Desc

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [Small.{u} K]

/-- The two maps into the copy `Shrink K` of `K` in the universe of `X` and `Y` agree on `S`. -/
private theorem shrink_comp_eq (a : C(X, K)) (b : C(Y, K)) (h : ∀ s, a (i s) = b (j s)) :
    i ≫ CompHausLike.ofHom (Y := Shrink.{u} K) _ ((Shrink.homeomorph K).toContinuousMap.comp a) =
      j ≫ CompHausLike.ofHom (Y := Shrink.{u} K) _ ((Shrink.homeomorph K).toContinuousMap.comp b) :=
  ConcreteCategory.hom_ext _ _ fun s ↦ by simp [h s]

/-- Gluing into a compact Hausdorff space `K` of an arbitrary universe: transport to the copy
`Shrink K` of `K` in the universe of `X` and `Y`, where the universal property of the pushout
applies. -/
private def descCompact (a : C(X, K)) (b : C(Y, K)) (h : ∀ s, a (i s) = b (j s)) :
    C((pushout i j : CompHaus.{u}), K) :=
  (Shrink.homeomorph K).symm.toContinuousMap.comp
    (ConcreteCategory.hom (pushout.desc _ _ (shrink_comp_eq i j a b h)))

private theorem descCompact_inl (a : C(X, K)) (b : C(Y, K)) (h : ∀ s, a (i s) = b (j s))
    (x : X) : descCompact i j a b h (pushout.inl i j x) = a x := by
  simp [descCompact]

private theorem descCompact_inr (a : C(X, K)) (b : C(Y, K)) (h : ∀ s, a (i s) = b (j s))
    (y : Y) : descCompact i j a b h (pushout.inr i j y) = b y := by
  simp [descCompact]

end Desc

section Glue

variable {T : Type*} [TopologicalSpace T] [T2Space T]

/-- Continuous maps `f : X → T` and `g : Y → T` into a Hausdorff space that agree on `S` glue to a
continuous map on the pushout `pushout i j`, restricting to `f` on `X` and to `g` on `Y`
(`CompHaus.continuousMapPushoutDesc_inl`, `CompHaus.continuousMapPushoutDesc_inr`). -/
def continuousMapPushoutDesc (f : C(X, T)) (g : C(Y, T)) (h : ∀ s, f (i s) = g (j s)) :
    C((pushout i j : CompHaus.{u}), T) :=
  -- Both maps take values in the compact set `range f ∪ range g`.
  haveI := ContinuousMap.compactSpace_range_union f g
  (ContinuousMap.mk ((↑) : ↥(Set.range f ∪ Set.range g) → T)).comp <|
    descCompact i j ⟨fun x ↦ ⟨f x, .inl ⟨x, rfl⟩⟩, f.continuous.subtype_mk _⟩
      ⟨fun y ↦ ⟨g y, .inr ⟨y, rfl⟩⟩, g.continuous.subtype_mk _⟩ fun s ↦ Subtype.ext (h s)

/-- The glued map restricts to `f` on `X`. -/
@[simp]
theorem continuousMapPushoutDesc_inl (f : C(X, T)) (g : C(Y, T)) (h : ∀ s, f (i s) = g (j s))
    (x : X) : continuousMapPushoutDesc i j f g h (pushout.inl i j x) = f x := by
  simp [continuousMapPushoutDesc, descCompact_inl]

/-- The glued map restricts to `g` on `Y`. -/
@[simp]
theorem continuousMapPushoutDesc_inr (f : C(X, T)) (g : C(Y, T)) (h : ∀ s, f (i s) = g (j s))
    (y : Y) : continuousMapPushoutDesc i j f g h (pushout.inr i j y) = g y := by
  simp [continuousMapPushoutDesc, descCompact_inr]

section Homeomorph

variable (f : C(X, T)) (g : C(Y, T)) (h : ∀ s, f (i s) = g (j s))
  (hf : Function.Injective f) (hg : Function.Injective g)
  (hfg : ∀ x y, f x = g y → ∃ s, i s = x ∧ j s = y)
  (hT : ∀ t, (∃ x, f x = t) ∨ ∃ y, g y = t)

include hf hg hfg hT in
/-- The map glued from two injective maps is bijective if their images cover the target and meet
only in the images of the points of `S`. -/
private theorem continuousMapPushoutDesc_bijective :
    Function.Bijective (continuousMapPushoutDesc i j f g h) := by
  have hc (s : S) : pushout.inl i j (i s) = pushout.inr i j (j s) :=
    congr($(pushout.condition (f := i) (g := j)) s)
  refine ⟨fun m m' hm ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m <;>
      obtain ⟨x', rfl⟩ | ⟨y', rfl⟩ := pushout_jointly_surjective i j m' <;>
      simp only [continuousMapPushoutDesc_inl, continuousMapPushoutDesc_inr] at hm
    · rw [hf hm]
    · obtain ⟨s, rfl, rfl⟩ := hfg _ _ hm
      exact hc s
    · obtain ⟨s, rfl, rfl⟩ := hfg _ _ hm.symm
      exact (hc s).symm
    · rw [hg hm]
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := hT t
    exacts [⟨_, continuousMapPushoutDesc_inl i j f g h x⟩,
      ⟨_, continuousMapPushoutDesc_inr i j f g h y⟩]

/-- **Recognizing a pushout of compact Hausdorff spaces.** Suppose that a Hausdorff space `T` is
covered by the images of two injective maps `f : X → T` and `g : Y → T` that agree on `S`, and that
points of `X` and `Y` have the same image in `T` only if they come from the same point of `S`. Then
gluing `f` and `g` is a homeomorphism of `pushout i j` with `T`. -/
def pushoutHomeomorph : (pushout i j : CompHaus.{u}) ≃ₜ T :=
  (continuousMapPushoutDesc i j f g h).continuous.homeoOfEquivCompactToT2
    (f := .ofBijective _ (continuousMapPushoutDesc_bijective i j f g h hf hg hfg hT))

/-- On `X` the homeomorphism is `f`. -/
@[simp]
theorem pushoutHomeomorph_inl (x : X) :
    pushoutHomeomorph i j f g h hf hg hfg hT (pushout.inl i j x) = f x :=
  by rw [← Homeomorph.coe_toEquiv, pushoutHomeomorph, Continuous.toEquiv_homeoOfEquivCompactToT2,
    Equiv.ofBijective_apply, continuousMapPushoutDesc_inl]

/-- On `Y` the homeomorphism is `g`. -/
@[simp]
theorem pushoutHomeomorph_inr (y : Y) :
    pushoutHomeomorph i j f g h hf hg hfg hT (pushout.inr i j y) = g y :=
  by rw [← Homeomorph.coe_toEquiv, pushoutHomeomorph, Continuous.toEquiv_homeoOfEquivCompactToT2,
    Equiv.ofBijective_apply, continuousMapPushoutDesc_inr]

end Homeomorph

variable {i j} in
/-- **Gluing sections over a pushout.** Let `E` be a family of types over the pushout of two maps of
compact Hausdorff spaces, with a Hausdorff topology on its total space. Continuous families `a x`
and `b y` of points of the fibres over the images of `x ∈ X` and `y ∈ Y` that agree over `S` come
from a continuous section of `E`. For a fibre bundle with Hausdorff model fibre the total space is
Hausdorff by `TauCeti.FiberBundle.t2Space_totalSpace`. -/
theorem exists_continuous_section_pushout {F : Type*} {E : ↥(pushout i j : CompHaus.{u}) → Type*}
    [TopologicalSpace (TotalSpace F E)] [T2Space (TotalSpace F E)]
    {a : ∀ x, E (pushout.inl i j x)} {b : ∀ y, E (pushout.inr i j y)}
    (ha : Continuous fun x ↦ TotalSpace.mk' F (pushout.inl i j x) (a x))
    (hb : Continuous fun y ↦ TotalSpace.mk' F (pushout.inr i j y) (b y))
    (hab : ∀ s, TotalSpace.mk' F (pushout.inl i j (i s)) (a (i s)) =
      TotalSpace.mk' F (pushout.inr i j (j s)) (b (j s))) :
    ∃ σ : ∀ m, E m, Continuous (fun m ↦ TotalSpace.mk' F m (σ m)) ∧
      (∀ x, σ (pushout.inl i j x) = a x) ∧ ∀ y, σ (pushout.inr i j y) = b y := by
  let H : C((pushout i j : CompHaus.{u}), TotalSpace F E) :=
    continuousMapPushoutDesc i j ⟨_, ha⟩ ⟨_, hb⟩ hab
  have hl (x : X) : H (pushout.inl i j x) = TotalSpace.mk' F _ (a x) :=
    continuousMapPushoutDesc_inl i j _ _ hab x
  have hr (y : Y) : H (pushout.inr i j y) = TotalSpace.mk' F _ (b y) :=
    continuousMapPushoutDesc_inr i j _ _ hab y
  have hσ (m : (pushout i j : CompHaus.{u})) : ∃ e : E m, TotalSpace.mk' F m e = H m := by
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m
    exacts [⟨a x, (hl x).symm⟩, ⟨b y, (hr y).symm⟩]
  choose σ hσ using hσ
  exact ⟨σ, H.continuous.congr fun m ↦ (hσ m).symm,
    fun x ↦ TotalSpace.mk_inj.1 ((hσ _).trans (hl x)),
    fun y ↦ TotalSpace.mk_inj.1 ((hσ _).trans (hr y))⟩

end Glue

/-- For a seminormed additive group `E`, the supremum norm of a function on the pushout is the
maximum of the supremum norms of its restrictions to `X` and `Y`. -/
theorem norm_continuousMap_pushout_eq_max {E : Type*} [SeminormedAddCommGroup E]
    (f : C((pushout i j : CompHaus.{u}), E)) :
    ‖f‖ = max ‖f.comp (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inl i j))‖
      ‖f.comp (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inr i j))‖ := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).2 fun m ↦ ?_) (max_le ?_ ?_)
  · obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m
    · exact ((f.comp _).norm_coe_le_norm x).trans (le_max_left _ _)
    · exact ((f.comp _).norm_coe_le_norm y).trans (le_max_right _ _)
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x ↦ f.norm_coe_le_norm _
  · exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun y ↦ f.norm_coe_le_norm _

/-- Restriction along an injective map of compact Hausdorff spaces is surjective on continuous
maps into a space with the Tietze extension property, such as `ℝ` or `ℂ`: such a map is a closed
embedding (`ContinuousMap.surjective_comp_of_isClosedEmbedding`). -/
theorem surjective_comp_of_injective {T : Type*} [TopologicalSpace T] [TietzeExtension.{u} T]
    (hi : Function.Injective i) :
    Function.Surjective fun f : C(X, T) ↦ f.comp (ConcreteCategory.hom (C := CompHaus.{u}) i) :=
  ContinuousMap.surjective_comp_of_isClosedEmbedding
    ((ConcreteCategory.hom i).continuous.isClosedEmbedding hi)

section Algebra

variable (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] [TopologicalSpace A]
  [IsTopologicalSemiring A]

/-- **Functions on a pushout of compact Hausdorff spaces.** For a Hausdorff topological
`R`-algebra `A`, restriction to the two legs identifies `C(pushout i j, A)` with the fibre product
of `C(X, A)` and `C(Y, A)` over `C(S, A)`: the subalgebra of pairs `(f, g)` with `f ∘ i = g ∘ j`
(`ContinuousMap.mem_pullback_compRightAlgHom_iff`). It sends a function to its two restrictions
(`CompHaus.coe_continuousMapPushoutAlgEquiv_apply`), and the inverse glues such a pair
(`CompHaus.continuousMapPushoutAlgEquiv_symm_apply_inl`,
`CompHaus.continuousMapPushoutAlgEquiv_symm_apply_inr`). -/
def continuousMapPushoutAlgEquiv [T2Space A] :
    C((pushout i j : CompHaus.{u}), A) ≃ₐ[R]
      AlgHom.pullback
        (ContinuousMap.compRightAlgHom R A (ConcreteCategory.hom (C := CompHaus.{u}) i))
        (ContinuousMap.compRightAlgHom R A (ConcreteCategory.hom (C := CompHaus.{u}) j)) where
  toFun f := ⟨(f.comp (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inl i j)),
    f.comp (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inr i j))),
    ContinuousMap.mem_pullback_compRightAlgHom_iff.2 fun s ↦ by
      simpa using congrArg f congr($(pushout.condition (f := i) (g := j)) s)⟩
  invFun p := continuousMapPushoutDesc i j p.val.1 p.val.2
    (ContinuousMap.mem_pullback_compRightAlgHom_iff.1 p.property)
  left_inv f := continuousMap_pushout_ext (by simp) (by simp)
  right_inv p := Subtype.ext (Prod.ext (by ext; simp) (by ext; simp))
  map_mul' f g := by ext <;> simp
  map_add' f g := by ext <;> simp
  map_smul' r f := Subtype.ext (Prod.ext (by ext; simp) (by ext; simp))

/-- `CompHaus.continuousMapPushoutAlgEquiv` sends a function to its restrictions to `X` and `Y`. -/
@[simp]
theorem coe_continuousMapPushoutAlgEquiv_apply [T2Space A]
    (f : C((pushout i j : CompHaus.{u}), A)) :
    (continuousMapPushoutAlgEquiv i j R A f : C(X, A) × C(Y, A)) =
      (f.comp (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inl i j)),
        f.comp (ConcreteCategory.hom (C := CompHaus.{u}) (pushout.inr i j))) :=
  (rfl)

/-- The function glued from a pair in the fibre product restricts to its first member on `X`. -/
@[simp]
theorem continuousMapPushoutAlgEquiv_symm_apply_inl [T2Space A]
    (p : AlgHom.pullback
      (ContinuousMap.compRightAlgHom R A (ConcreteCategory.hom (C := CompHaus.{u}) i))
      (ContinuousMap.compRightAlgHom R A (ConcreteCategory.hom (C := CompHaus.{u}) j))) (x : X) :
    (continuousMapPushoutAlgEquiv i j R A).symm p (pushout.inl i j x) =
      (p : C(X, A) × C(Y, A)).1 x :=
  continuousMapPushoutDesc_inl i j _ _
    (ContinuousMap.mem_pullback_compRightAlgHom_iff.1 p.property) x

/-- The function glued from a pair in the fibre product restricts to its second member on `Y`. -/
@[simp]
theorem continuousMapPushoutAlgEquiv_symm_apply_inr [T2Space A]
    (p : AlgHom.pullback
      (ContinuousMap.compRightAlgHom R A (ConcreteCategory.hom (C := CompHaus.{u}) i))
      (ContinuousMap.compRightAlgHom R A (ConcreteCategory.hom (C := CompHaus.{u}) j))) (y : Y) :
    (continuousMapPushoutAlgEquiv i j R A).symm p (pushout.inr i j y) =
      (p : C(X, A) × C(Y, A)).2 y :=
  continuousMapPushoutDesc_inr i j _ _
    (ContinuousMap.mem_pullback_compRightAlgHom_iff.1 p.property) y

/-- Restriction along an injective map of compact Hausdorff spaces is a surjective algebra map on
functions with values in a space with the Tietze extension property, such as `ℝ` or `ℂ`
(`ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding`). -/
theorem surjective_compRightAlgHom_of_injective [TietzeExtension.{u} A]
    (hi : Function.Injective i) :
    Function.Surjective
      (ContinuousMap.compRightAlgHom R A (ConcreteCategory.hom (C := CompHaus.{u}) i)) :=
  ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding R
    ((ConcreteCategory.hom i).continuous.isClosedEmbedding hi)

end Algebra

section Ring

variable (A : Type*) [Ring A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Precomposition of `A`-valued continuous functions with a map `f : S ⟶ X` of compact Hausdorff
spaces, as a ring homomorphism `C(X, A) → C(S, A)`. This is `ContinuousMap.compRightAlgHom` as a
homomorphism of rings; for `f` injective it is restriction to `S`. -/
def compRightRingHom (f : S ⟶ X) : C(X, A) →+* C(S, A) :=
  (ContinuousMap.compRightAlgHom ℤ A (ConcreteCategory.hom (C := CompHaus.{u}) f)).toRingHom

@[simp]
theorem compRightRingHom_apply_apply (f : S ⟶ X) (g : C(X, A)) (s : S) :
    compRightRingHom A f g s = g (f s) :=
  (rfl)

/-- `CompHaus.compRightRingHom A f` is precomposition with `f`. Rewriting with this lemma turns
surjectivity of the restriction into the statement of `CompHaus.surjective_comp_of_injective`. -/
theorem coe_compRightRingHom (f : S ⟶ X) :
    ⇑(compRightRingHom A f) = fun g : C(X, A) ↦
      g.comp (ConcreteCategory.hom (C := CompHaus.{u}) f) :=
  (rfl)

variable {i j A} in
/-- A pair of functions lies in the fibre product of the restrictions along `i` and `j` exactly when
the two functions agree on `S`. -/
theorem mem_pullback_compRightRingHom_iff {p : C(X, A) × C(Y, A)} :
    p ∈ (compRightRingHom A i).pullback (compRightRingHom A j) ↔ ∀ s, p.1 (i s) = p.2 (j s) := by
  simp [ContinuousMap.ext_iff]

open Matrix in
variable {i j A} in
/-- A pair of vectors of functions on `X` and `Y` lies in the patched module of `u` exactly when
`u(s)` carries the first vector at `i s` to the second at `j s`, for every `s ∈ S`. -/
theorem mem_patchedSubgroup_compRightRingHom_iff {n : Type*} [Fintype n] [DecidableEq n]
    {u : GL n C(S, A)} {p : (n → C(X, A)) × (n → C(Y, A))} :
    p ∈ (compRightRingHom A i).patchedSubgroup (compRightRingHom A j) u ↔
      ∀ s, (u : Matrix n n C(S, A)).map (FunLike.evalRingHom C(S, A) s) *ᵥ (fun k ↦ p.1 k (i s)) =
        fun k ↦ p.2 k (j s) := by
  simp only [RingHom.mem_patchedSubgroup, funext_iff, ContinuousMap.ext_iff, mulVec, dotProduct,
    FunLike.coe_sum, Finset.sum_apply, mul_apply, Function.comp_apply,
    compRightRingHom_apply_apply, map_apply, FunLike.evalRingHom_apply]
  exact forall_comm

/-- **The ring of functions on a pushout of compact Hausdorff spaces** is the fibre product
`RingHom.pullback` of the restrictions `C(X, A) → C(S, A)` and `C(Y, A) → C(S, A)`. This is
`CompHaus.continuousMapPushoutAlgEquiv` as an isomorphism of rings, in the form used for Milnor
squares. -/
def continuousMapPushoutRingEquiv [T2Space A] :
    C((pushout i j : CompHaus.{u}), A) ≃+*
      (compRightRingHom A i).pullback (compRightRingHom A j) :=
  -- By definition, `compRightRingHom A f` is the ring homomorphism underlying the algebra map
  -- `ContinuousMap.compRightAlgHom ℤ A f`.
  (continuousMapPushoutAlgEquiv i j ℤ A).toRingEquiv.trans (AlgHom.pullbackRingEquiv
    (ContinuousMap.compRightAlgHom ℤ A (ConcreteCategory.hom (C := CompHaus.{u}) i))
    (ContinuousMap.compRightAlgHom ℤ A (ConcreteCategory.hom (C := CompHaus.{u}) j))).symm

/-- `CompHaus.continuousMapPushoutRingEquiv` sends a function to its restrictions to `X` and
`Y`. -/
@[simp]
theorem coe_continuousMapPushoutRingEquiv_apply [T2Space A]
    (f : C((pushout i j : CompHaus.{u}), A)) :
    (continuousMapPushoutRingEquiv i j A f : C(X, A) × C(Y, A)) =
      (compRightRingHom A (pushout.inl i j) f, compRightRingHom A (pushout.inr i j) f) :=
  (AlgHom.coe_pullbackRingEquiv_symm_apply _ _ _).trans <|
    (coe_continuousMapPushoutAlgEquiv_apply i j ℤ A f).trans (by ext <;> simp)

/-- The function glued from a pair in the fibre product restricts to its first member on `X`. -/
@[simp]
theorem continuousMapPushoutRingEquiv_symm_apply_inl [T2Space A]
    (p : (compRightRingHom A i).pullback (compRightRingHom A j)) (x : X) :
    (continuousMapPushoutRingEquiv i j A).symm p (pushout.inl i j x) =
      (p : C(X, A) × C(Y, A)).1 x := by
  obtain ⟨f, rfl⟩ := (continuousMapPushoutRingEquiv i j A).surjective p
  simp

/-- The function glued from a pair in the fibre product restricts to its second member on `Y`. -/
@[simp]
theorem continuousMapPushoutRingEquiv_symm_apply_inr [T2Space A]
    (p : (compRightRingHom A i).pullback (compRightRingHom A j)) (y : Y) :
    (continuousMapPushoutRingEquiv i j A).symm p (pushout.inr i j y) =
      (p : C(X, A) × C(Y, A)).2 y := by
  obtain ⟨f, rfl⟩ := (continuousMapPushoutRingEquiv i j A).surjective p
  simp

section Homeomorph

variable {M : Type*} [TopologicalSpace M] [T2Space A]

variable {i j} in
/-- The ring of functions on a space `M` homeomorphic to `pushout i j`, as the fibre product of the
restrictions `C(X, A) → C(S, A)` and `C(Y, A) → C(S, A)`: a pair of functions that agree on `S`
glues to a function on `M`. -/
def pullbackRingEquivOfHomeomorph (e : (pushout i j : CompHaus.{u}) ≃ₜ M) :
    (compRightRingHom A i).pullback (compRightRingHom A j) ≃+* C(M, A) :=
  (continuousMapPushoutRingEquiv i j A).symm.trans (e.symm.compRightAlgEquiv ℤ A).toRingEquiv

/-- Read on `pushout i j`, the function on `M` glued from a pair is the function on `pushout i j`
glued from the pair. -/
@[simp]
theorem pullbackRingEquivOfHomeomorph_apply_apply (e : (pushout i j : CompHaus.{u}) ≃ₜ M)
    (p : (compRightRingHom A i).pullback (compRightRingHom A j)) (m : ↥(pushout i j)) :
    pullbackRingEquivOfHomeomorph A e p (e m) = (continuousMapPushoutRingEquiv i j A).symm p m := by
  simp [pullbackRingEquivOfHomeomorph]

/-- The pair attached to a function on `M` consists of its restrictions to `X` and to `Y`. -/
@[simp]
theorem coe_pullbackRingEquivOfHomeomorph_symm_apply (e : (pushout i j : CompHaus.{u}) ≃ₜ M)
    (f : C(M, A)) :
    ((pullbackRingEquivOfHomeomorph A e).symm f : C(X, A) × C(Y, A)) =
      (compRightRingHom A (pushout.inl i j) (f.comp e.toContinuousMap),
        compRightRingHom A (pushout.inr i j) (f.comp e.toContinuousMap)) := by
  obtain ⟨p, rfl⟩ := (pullbackRingEquivOfHomeomorph A e).surjective f
  refine Prod.ext ?_ ?_ <;> ext <;> simp

end Homeomorph

/-- A matrix over the fibre product, read as a matrix of functions on the pushout and evaluated at
the image of `x ∈ X`, is its first component evaluated at `x`. -/
theorem map_continuousMapPushoutRingEquiv_symm_map_eval_inl [T2Space A] {k l : Type*}
    (M : Matrix k l ((compRightRingHom A i).pullback (compRightRingHom A j))) (x : X) :
    (M.map (continuousMapPushoutRingEquiv i j A).symm).map
        (FunLike.evalRingHom C((pushout i j : CompHaus.{u}), A) (pushout.inl i j x)) =
      (M.map ((compRightRingHom A i).pullbackFst (compRightRingHom A j))).map
        (FunLike.evalRingHom C(X, A) x) := by
  ext
  simp [RingHom.pullbackFst]

/-- A matrix over the fibre product, read as a matrix of functions on the pushout and evaluated at
the image of `y ∈ Y`, is its second component evaluated at `y`. -/
theorem map_continuousMapPushoutRingEquiv_symm_map_eval_inr [T2Space A] {k l : Type*}
    (M : Matrix k l ((compRightRingHom A i).pullback (compRightRingHom A j))) (y : Y) :
    (M.map (continuousMapPushoutRingEquiv i j A).symm).map
        (FunLike.evalRingHom C((pushout i j : CompHaus.{u}), A) (pushout.inr i j y)) =
      (M.map ((compRightRingHom A i).pullbackSnd (compRightRingHom A j))).map
        (FunLike.evalRingHom C(Y, A) y) := by
  ext
  simp [RingHom.pullbackSnd]

end Ring

section CommRing

variable (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]

/-- The ring of functions on a pushout is commutative, so it is also the opposite of the fibre
product of the rings of functions on the two legs. This is
`CompHaus.continuousMapPushoutRingEquiv` as an identification of the scalars of left modules over
`C(pushout i j, A)` with those of right modules over the fibre product. -/
def continuousMapPushoutOpRingEquiv : C((pushout i j : CompHaus.{u}), A) ≃+*
    ((compRightRingHom A i).pullback (compRightRingHom A j))ᵐᵒᵖ :=
  (continuousMapPushoutRingEquiv i j A).trans (RingEquiv.toOpposite _)

@[simp]
theorem continuousMapPushoutOpRingEquiv_apply (f : C((pushout i j : CompHaus.{u}), A)) :
    continuousMapPushoutOpRingEquiv i j A f = .op (continuousMapPushoutRingEquiv i j A f) :=
  (rfl)

@[simp]
theorem continuousMapPushoutOpRingEquiv_symm_apply
    (d : ((compRightRingHom A i).pullback (compRightRingHom A j))ᵐᵒᵖ) :
    (continuousMapPushoutOpRingEquiv i j A).symm d =
      (continuousMapPushoutRingEquiv i j A).symm d.unop :=
  (rfl)

/-- `CompHaus.continuousMapPushoutOpRingEquiv` and its inverse form an inverse pair of ring
homomorphisms, so that one can speak of semilinear equivalences along it. -/
instance continuousMapPushoutOpRingEquivInvPair :
    RingHomInvPair (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j A))
      (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j A).symm) :=
  RingHomInvPair.of_ringEquiv _

/-- The inverse of `CompHaus.continuousMapPushoutOpRingEquiv` and the equivalence itself form an
inverse pair of ring homomorphisms. -/
instance continuousMapPushoutOpRingEquivInvPairSymm :
    RingHomInvPair (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j A).symm)
      (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j A)) :=
  RingHomInvPair.of_ringEquiv_symm _

end CommRing

/-- For a normed ring `A`, the identification of `C(pushout i j, A)` with the fibre product is
isometric for the supremum norm of the product `C(X, A) × C(Y, A)`
(`CompHaus.norm_continuousMap_pushout_eq_max`). -/
theorem norm_coe_continuousMapPushoutAlgEquiv_apply (R : Type*) {A : Type*} [CommSemiring R]
    [NormedRing A] [Algebra R A] (f : C((pushout i j : CompHaus.{u}), A)) :
    ‖(continuousMapPushoutAlgEquiv i j R A f : C(X, A) × C(Y, A))‖ = ‖f‖ := by
  rw [coe_continuousMapPushoutAlgEquiv_apply, Prod.norm_mk, norm_continuousMap_pushout_eq_max]

end CompHaus
