/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Topology.Homotopy.Path

/-!
# Homotopies between homotopies

Two homotopies `F G : ContinuousMap.Homotopy f₀ f₁` are *homotopic*
(`ContinuousMap.Homotopy.Homotopic`) when they are homotopic relative to their ends
`{0, 1} × X`. At each point `x` this is a homotopy of the paths `F.evalAt x` and `G.evalAt x`
traced by `x`, depending continuously on `x`. Up to this relation the homotopies between maps
`X → Y` behave like the paths of a groupoid, with a parameter in `X`: concatenation and reversal
respect the relation (`Homotopic.hcomp`, `Homotopic.symm₂`), concatenation is associative and
unital, and reversal is inverse to concatenation. The proofs follow the reparametrization
arguments for paths in `Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic`, carried out
uniformly in the parameter.

Consequently, for a fixed homotopy `F₀` from `f₀` to `f₁`, appending self-homotopies of `f₁`
to `F₀` and taking differences `F₀.symm.trans F` are mutually inverse up to homotopy relative to
the ends (`Homotopic.trans_symm_trans`, `Homotopic.symm_trans_trans`), and differences satisfy
the cocycle law (`Homotopic.symm_trans_trans_symm_trans`). For a constant map `f₁ = const X y`,
the self-homotopies of `f₁` are the continuous families of loops at `y`
(`ContinuousMap.Homotopy.evalAtEquiv`, in `TauCeti.Topology.Homotopy.Path`), and the relation
above becomes ordinary homotopy of maps into the loop space
(`ContinuousMap.Homotopy.homotopic_iff_evalAtEquiv`). Together these identify the classes of
nullhomotopies of a map, once one of them is chosen, with the homotopy classes of maps
`X → Ω Y y`.

## Main declarations

* `ContinuousMap.Homotopy.Homotopic`: homotopy of homotopies relative to their ends.
* `ContinuousMap.Homotopy.homotopic_iff_exists`: the same relation as a homotopy on `I × X`.
* `ContinuousMap.HomotopyRel.homotopyAt`: a homotopy relative to the ends between two homotopies,
  at a fixed time.
* `ContinuousMap.Homotopy.Homotopic.of_reparam`: a homotopy is homotopic to its
  reparametrizations.
* `ContinuousMap.Homotopy.Homotopic.trans_assoc`, `trans_refl`, `refl_trans`, `trans_symm`,
  `symm_trans`: the groupoid laws.
* `ContinuousMap.Homotopy.Homotopic.trans_symm_trans`, `symm_trans_trans`: appending and taking
  differences are inverse up to homotopy.
* `ContinuousMap.Homotopy.Homotopic.comp_trans_compContinuousMap`: the interchange law for the
  horizontal composition of two homotopies.
* `ContinuousMap.Homotopy.homotopic_of_contractibleSpace`: homotopies between maps into a
  contractible space are unique up to homotopy.
* `ContinuousMap.Homotopy.homotopic_iff_evalAtEquiv`: for homotopies between constant maps, the
  relation is homotopy of the corresponding families of paths.

## References

* G. W. Whitehead, *Elements of Homotopy Theory*, GTM 61, Springer, 1978, Chapter III.
-/

public section

open unitInterval Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### Reversal of path families and postcomposition of homotopies -/

/-- Reversing a continuous family of paths twice gives the original family. -/
@[simp]
theorem ContinuousMap.pathSymm_pathSymm {x₀ x₁ : X}
    (α : C(Y, Path x₀ x₁)) : α.pathSymm.pathSymm = α := by
  ext y
  simp

/-- Pointwise reversal preserves homotopy of continuous families of paths. -/
theorem ContinuousMap.Homotopic.pathSymm {x₀ x₁ : X}
    {α β : C(Y, Path x₀ x₁)} (h : α.Homotopic β) : α.pathSymm.Homotopic β.pathSymm := by
  let r : C(Path x₀ x₁, Path x₁ x₀) := ⟨Path.symm, Path.continuous_symm⟩
  convert (ContinuousMap.Homotopic.refl r).comp h using 1 <;> ext y <;> simp [r]

namespace ContinuousMap.Homotopy

variable {f₀ f₁ f₂ f₃ : C(X, Y)}

/-- The paths traced by a homotopy vary continuously in the point and the time. -/
theorem continuous_uncurry_evalAt (F : Homotopy f₀ f₁) : Continuous ↿F.evalAt :=
  F.continuous.comp continuous_swap

/-- Postcomposition maps each path traced by a homotopy. -/
@[simp]
theorem evalAt_refl_comp {Z : Type*} [TopologicalSpace Z] (F : Homotopy f₀ f₁)
    (g : C(Y, Z)) (x : X) :
    ((Homotopy.refl g).comp F).evalAt x = (F.evalAt x).map g.continuous := by
  ext t
  simp

/-- Composing stationary homotopies gives the stationary homotopy of the composite. -/
@[simp]
theorem refl_comp_refl {Z : Type*} [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    (Homotopy.refl g).comp (.refl f) = .refl (g.comp f) := by
  ext
  simp

/-- Postcomposition preserves concatenation of homotopies. -/
theorem refl_comp_trans {Z : Type*} [TopologicalSpace Z] (F : Homotopy f₀ f₁)
    (G : Homotopy f₁ f₂) (g : C(Y, Z)) :
    (Homotopy.refl g).comp (F.trans G) =
      ((Homotopy.refl g).comp F).trans ((Homotopy.refl g).comp G) := by
  ext ⟨t, x⟩
  rw [← evalAt_apply, ← evalAt_apply, evalAt_refl_comp, evalAt_trans, Path.map_trans,
    evalAt_trans, evalAt_refl_comp, evalAt_refl_comp]

/-! ### Homotopy relative to the ends -/

/-- Two homotopies from `f₀` to `f₁` are homotopic when they are homotopic relative to their ends
`{0, 1} × X`: at every point `x`, the paths traced by `x` are homotopic as paths, continuously
in `x`. -/
def Homotopic (F G : Homotopy f₀ f₁) : Prop :=
  F.toContinuousMap.HomotopicRel G.toContinuousMap ({0, 1} ×ˢ univ)

theorem homotopic_def {F G : Homotopy f₀ f₁} :
    F.Homotopic G ↔ F.toContinuousMap.HomotopicRel G.toContinuousMap ({0, 1} ×ˢ univ) :=
  Iff.rfl

/-- A continuous map `H : I × I × X → Y` with `H (0, s, x) = f₀ x` and `H (1, s, x) = f₁ x` is a
homotopy, relative to the ends, from the homotopy `H (·, 0, ·)` to the homotopy `H (·, 1, ·)`. -/
theorem Homotopic.of_continuous {F G : Homotopy f₀ f₁} (H : I × I × X → Y) (hH : Continuous H)
    (hH₀ : ∀ s x, H (0, s, x) = f₀ x) (hH₁ : ∀ s x, H (1, s, x) = f₁ x)
    (hF : ∀ t x, H (t, 0, x) = F (t, x)) (hG : ∀ t x, H (t, 1, x) = G (t, x)) :
    F.Homotopic G := by
  refine ⟨{ toFun p := H (p.2.1, p.1, p.2.2)
            map_zero_left p := hF p.1 p.2
            map_one_left p := hG p.1 p.2
            prop' s := ?_ }⟩
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rcases ht with rfl | rfl <;> simp [hH₀, hH₁]

/-- Homotopies `F G` from `f₀` to `f₁` are homotopic exactly when some homotopy from `f₀ ∘ snd`
to `f₁ ∘ snd` on `I × X` restricts to `F` on `{0} × X` and to `G` on `{1} × X`. -/
theorem homotopic_iff_exists {F G : Homotopy f₀ f₁} :
    F.Homotopic G ↔ ∃ H : Homotopy (f₀.comp .snd) (f₁.comp (.snd : C(I × X, X))),
      (∀ t x, H (t, 0, x) = F (t, x)) ∧ ∀ t x, H (t, 1, x) = G (t, x) := by
  constructor
  · rintro ⟨A⟩
    refine ⟨{ toFun p := A (p.2.1, p.1, p.2.2)
              map_zero_left p := ?_
              map_one_left p := ?_ }, fun t x ↦ A.apply_zero (t, x), fun t x ↦ A.apply_one (t, x)⟩
    · simpa using A.eq_fst p.1 (x := (0, p.2)) (by simp)
    · simpa using A.eq_fst p.1 (x := (1, p.2)) (by simp)
  · rintro ⟨H, h₀, h₁⟩
    exact Homotopic.of_continuous (fun p ↦ H p) H.continuous (fun s x ↦ H.apply_zero (s, x))
      (fun s x ↦ H.apply_one (s, x)) h₀ h₁

namespace Homotopic

/-- Homotopic homotopies trace homotopic paths through every point. -/
theorem evalAt {F G : Homotopy f₀ f₁} (h : F.Homotopic G) (x : X) :
    (F.evalAt x).Homotopic (G.evalAt x) := by
  obtain ⟨H, h₀, h₁⟩ := homotopic_iff_exists.1 h
  refine ⟨{ toFun p := H (p.2, p.1, x)
            map_zero_left t := h₀ t x
            map_one_left t := h₁ t x
            prop' s := ?_ }⟩
  rintro t (rfl | rfl) <;> simp

@[refl]
theorem refl (F : Homotopy f₀ f₁) : F.Homotopic F :=
  HomotopicRel.refl _

@[symm]
theorem symm ⦃F G : Homotopy f₀ f₁⦄ (h : F.Homotopic G) : G.Homotopic F :=
  HomotopicRel.symm h

@[trans]
theorem trans ⦃F G H : Homotopy f₀ f₁⦄ (h₀ : F.Homotopic G) (h₁ : G.Homotopic H) :
    F.Homotopic H :=
  HomotopicRel.trans h₀ h₁

theorem equivalence : Equivalence (Homotopic : Homotopy f₀ f₁ → Homotopy f₀ f₁ → Prop) :=
  ⟨refl, (symm ·), (trans · ·)⟩

/-- Concatenation of homotopies respects homotopy relative to the ends. -/
theorem hcomp {F F' : Homotopy f₀ f₁} {G G' : Homotopy f₁ f₂} (hF : F.Homotopic F')
    (hG : G.Homotopic G') : (F.trans G).Homotopic (F'.trans G') := by
  obtain ⟨A, hA₀, hA₁⟩ := homotopic_iff_exists.1 hF
  obtain ⟨B, hB₀, hB₁⟩ := homotopic_iff_exists.1 hG
  refine homotopic_iff_exists.2 ⟨A.trans B, fun t x ↦ ?_, fun t x ↦ ?_⟩ <;>
    simp only [trans_apply] <;> split_ifs <;> simp [hA₀, hA₁, hB₀, hB₁]

/-- Reversal of homotopies respects homotopy relative to the ends. -/
theorem symm₂ {F F' : Homotopy f₀ f₁} (h : F.Homotopic F') : F.symm.Homotopic F'.symm := by
  obtain ⟨A, hA₀, hA₁⟩ := homotopic_iff_exists.1 h
  exact homotopic_iff_exists.2 ⟨A.symm, fun t x ↦ by simp [hA₀], fun t x ↦ by simp [hA₁]⟩

/-- Composing homotopies with a map on the target respects homotopy relative to the ends. -/
theorem refl_comp {Z : Type*} [TopologicalSpace Z] {F G : Homotopy f₀ f₁} (h : F.Homotopic G)
    (g : C(Y, Z)) : ((Homotopy.refl g).comp F).Homotopic ((Homotopy.refl g).comp G) :=
  -- By the definitions of `Homotopy.comp` and `Homotopy.refl`, the underlying map of
  -- `(Homotopy.refl g).comp F` is `g.comp F.toContinuousMap`.
  HomotopicRel.comp_continuousMap h g

/-- A homotopy is homotopic to its reparametrization by an endpoint-preserving map `φ : I → I`. -/
theorem of_reparam {F G : Homotopy f₀ f₁} (φ : I → I) (hφ : Continuous φ) (h₀ : φ 0 = 0)
    (h₁ : φ 1 = 1) (h : ∀ t x, G (t, x) = F (φ t, x)) : F.Homotopic G := by
  refine of_continuous (fun p ↦ F (Icc.convexComb p.1 (φ p.1) p.2.1, p.2.2)) (by fun_prop)
    (fun s x ↦ ?_) (fun s x ↦ ?_) (fun t x ↦ ?_) (fun t x ↦ ?_)
  · simp [h₀]
  · simp [h₁]
  · simp
  · simp [h]

/-- Concatenation of homotopies is associative up to homotopy relative to the ends. -/
theorem trans_assoc (F : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) (H : Homotopy f₂ f₃) :
    ((F.trans G).trans H).Homotopic (F.trans (G.trans H)) := by
  refine (of_reparam
    (fun t ↦ ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
    (Subtype.ext Path.Homotopy.transAssocReparamAux_one) fun t x ↦ ?_).symm
  simpa only [← evalAt_trans, Path.coe_reparam, Function.comp_apply, evalAt_apply] using
    DFunLike.congr_fun
      (Path.Homotopy.trans_assoc_reparam (F.evalAt x) (G.evalAt x) (H.evalAt x)) t

/-- The constant homotopy is a right unit for concatenation up to homotopy relative to the ends. -/
theorem trans_refl (F : Homotopy f₀ f₁) : (F.trans (Homotopy.refl f₁)).Homotopic F := by
  refine (of_reparam
    (fun t ↦ ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩)
    (by fun_prop) (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
    (Subtype.ext Path.Homotopy.transReflReparamAux_one) fun t x ↦ ?_).symm
  simpa only [← evalAt_refl, ← evalAt_trans, Path.coe_reparam, Function.comp_apply,
    evalAt_apply] using DFunLike.congr_fun (Path.Homotopy.trans_refl_reparam (F.evalAt x)) t

/-- The constant homotopy is a left unit for concatenation up to homotopy relative to the ends. -/
theorem refl_trans (F : Homotopy f₀ f₁) : ((Homotopy.refl f₀).trans F).Homotopic F := by
  simpa [Homotopy.symm_trans] using (trans_refl F.symm).symm₂

/-- A homotopy followed by its reversal is homotopic, relative to the ends, to the constant
homotopy. -/
theorem trans_symm (F : Homotopy f₀ f₁) : (F.trans F.symm).Homotopic (Homotopy.refl f₀) := by
  refine (of_continuous (F := Homotopy.refl f₀)
    (fun p ↦ Path.Homotopy.reflTransSymm (F.evalAt p.2.2) (p.2.1, p.1)) ?_
    (fun s x ↦ (Path.Homotopy.reflTransSymm (F.evalAt x)).source s)
    (fun s x ↦ (Path.Homotopy.reflTransSymm (F.evalAt x)).target s)
    (fun t x ↦ by simp) (fun t x ↦ by simp [← evalAt_symm, ← evalAt_trans])).symm
  simp only [Path.Homotopy.reflTransSymm_apply, evalAt_apply]
  fun_prop

/-- The reversal of a homotopy followed by the homotopy is homotopic, relative to the ends, to the
constant homotopy. -/
theorem symm_trans (F : Homotopy f₀ f₁) : (F.symm.trans F).Homotopic (Homotopy.refl f₁) := by
  simpa using trans_symm F.symm

/-- Cancellation: following `F₀` by the difference from `F₀` to `G` is homotopic, relative to
the ends, to `G`. -/
theorem trans_symm_trans (F₀ : Homotopy f₀ f₁) (G : Homotopy f₀ f₂) :
    (F₀.trans (F₀.symm.trans G)).Homotopic G :=
  (trans_assoc _ _ _).symm.trans <| (hcomp (trans_symm F₀) (refl G)).trans (refl_trans G)

/-- Cancellation: the difference from `F₀` to `F₀.trans G` is homotopic, relative to the ends,
to `G`. -/
theorem symm_trans_trans (F₀ : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) :
    (F₀.symm.trans (F₀.trans G)).Homotopic G :=
  (trans_assoc _ _ _).symm.trans <| (hcomp (symm_trans F₀) (refl G)).trans (refl_trans G)

/-- Appending a homotopy and then its reverse preserves the homotopy class relative
to the ends. -/
theorem trans_trans_symm (F : Homotopy f₀ f₁) (G : Homotopy f₁ f₂) :
    ((F.trans G).trans G.symm).Homotopic F :=
  (trans_assoc _ _ _).trans <| (hcomp (refl F) (trans_symm G)).trans (trans_refl F)

/-- The cocycle law for differences: the difference from `F` to `G` followed by the difference
from `G` to `H` is homotopic, relative to the ends, to the difference from `F` to `H`. -/
theorem symm_trans_trans_symm_trans (F : Homotopy f₀ f₁) (G : Homotopy f₀ f₂)
    (H : Homotopy f₀ f₃) :
    ((F.symm.trans G).trans (G.symm.trans H)).Homotopic (F.symm.trans H) :=
  (trans_assoc _ _ _).trans <| hcomp (refl _) (trans_symm_trans G H)

/-- **Interchange.** For a homotopy `K` from `g₀` to `g₁` and a homotopy `F` from `f₀` to `f₁`,
the two ways round the square of homotopies from `g₀ ∘ f₀` to `g₁ ∘ f₁` are homotopic relative to
the ends: `F` followed by `K`, and `K` followed by `F`. -/
theorem comp_trans_compContinuousMap {Z : Type*} [TopologicalSpace Z] {g₀ g₁ : C(Y, Z)}
    (K : Homotopy g₀ g₁) (F : Homotopy f₀ f₁) :
    (((Homotopy.refl g₀).comp F).trans (K.compContinuousMap f₁)).Homotopic
      ((K.compContinuousMap f₀).trans ((Homotopy.refl g₁).comp F)) := by
  -- Interpolate linearly between the two boundary paths of the square with coordinates the
  -- parameters of `K` and `F`.
  refine .of_continuous (fun p ↦
    K (Icc.convexComb ((Path.refl 0).trans .id p.1) (Path.id.trans (Path.refl 1) p.1) p.2.1,
      F (Icc.convexComb (Path.id.trans (Path.refl 1) p.1) ((Path.refl 0).trans .id p.1) p.2.1,
        p.2.2)))
    (by fun_prop) (fun s x ↦ by simp) (fun s x ↦ by simp) (fun t x ↦ ?_) (fun t x ↦ ?_) <;>
  · simp only [Icc.convexComb_zero, Icc.convexComb_one, Path.trans_apply, trans_apply]
    split_ifs <;> simp

/-- Equalities of the ends do not affect whether two homotopies are homotopic. -/
theorem cast {F G : Homotopy f₀ f₁} (h : F.Homotopic G) {g₀ g₁ : C(X, Y)} (h₀ : f₀ = g₀)
    (h₁ : f₁ = g₁) : (F.cast h₀ h₁).Homotopic (G.cast h₀ h₁) := by
  subst h₀ h₁
  exact h

end Homotopic

/-- **Uniqueness of homotopies into a contractible space.** Any two homotopies between the same
maps into a contractible space are homotopic relative to their ends. -/
theorem homotopic_of_contractibleSpace [ContractibleSpace Y] (F G : Homotopy f₀ f₁) :
    F.Homotopic G := by
  obtain ⟨y, ⟨K⟩⟩ := id_nullhomotopic Y
  let c (f : C(X, Y)) : f.Homotopy (const X y) := K.compContinuousMap f
  -- Every homotopy from `f₀` to `f₁` is homotopic to the one contracting `f₀` to `y` and then
  -- expanding `y` to `f₁`.
  have h (F : Homotopy f₀ f₁) :
      F.Homotopic (((c f₀).trans (.refl (const X y))).trans (c f₁).symm) := by
    -- By definition, composing `F` with the identity of `Y` gives `F`, and composing it with a
    -- constant map gives a constant homotopy.
    have h₁ : (F.trans (c f₁)).Homotopic ((c f₀).trans (.refl (const X y))) :=
      Homotopic.comp_trans_compContinuousMap K F
    exact (Homotopic.trans_trans_symm F (c f₁)).symm.trans (h₁.hcomp (.refl _))
  exact (h F).trans (h G).symm

/-- Homotopies between constant maps are homotopic relative to their ends exactly when their
families of paths are homotopic as maps into the space of paths. -/
theorem homotopic_iff_evalAtEquiv {y₀ y₁ : Y} {F G : Homotopy (const X y₀) (const X y₁)} :
    F.Homotopic G ↔ (evalAtEquiv F).Homotopic (evalAtEquiv G) := by
  rw [homotopic_iff_exists]
  constructor
  · rintro ⟨H, h₀, h₁⟩
    refine ⟨{ toContinuousMap := evalAtEquiv (X := I × X) H
              map_zero_left x := Path.ext <| funext fun t ↦ ?_
              map_one_left x := Path.ext <| funext fun t ↦ ?_ }⟩
    · exact (DFunLike.congr_fun (evalAtEquiv_apply (X := I × X) H (0, x)) t).trans <|
        (h₀ t x).trans (DFunLike.congr_fun (evalAtEquiv_apply F x) t).symm
    · exact (DFunLike.congr_fun (evalAtEquiv_apply (X := I × X) H (1, x)) t).trans <|
        (h₁ t x).trans (DFunLike.congr_fun (evalAtEquiv_apply G x) t).symm
  · rintro ⟨K⟩
    refine ⟨evalAtEquiv.symm K.toContinuousMap, fun t x ↦ ?_, fun t x ↦ ?_⟩
    · exact (evalAtEquiv_symm_apply _ t (0, x)).trans <|
        (DFunLike.congr_fun (K.apply_zero x) t).trans <|
          DFunLike.congr_fun (evalAtEquiv_apply F x) t
    · exact (evalAtEquiv_symm_apply _ t (1, x)).trans <|
        (DFunLike.congr_fun (K.apply_one x) t).trans <|
          DFunLike.congr_fun (evalAtEquiv_apply G x) t

end ContinuousMap.Homotopy

namespace ContinuousMap.HomotopyRel

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f₀ f₁ : C(X, Y)}

/-- A homotopy `A`, relative to the ends, from the homotopy `F` to the homotopy `G`, taken at time
`s`: the homotopy `(t, x) ↦ A (s, (t, x))` from `f₀` to `f₁`. -/
def homotopyAt {F G : Homotopy f₀ f₁}
    (A : F.toContinuousMap.HomotopyRel G.toContinuousMap ({0, 1} ×ˢ univ)) (s : I) :
    Homotopy f₀ f₁ where
  toFun q := A (s, q)
  continuous_toFun := by fun_prop
  map_zero_left x := (A.eq_fst s (by simp)).trans (F.apply_zero x)
  map_one_left x := (A.eq_fst s (by simp)).trans (F.apply_one x)

@[simp]
theorem homotopyAt_apply {F G : Homotopy f₀ f₁}
    (A : F.toContinuousMap.HomotopyRel G.toContinuousMap ({0, 1} ×ˢ univ)) (s : I) (q : I × X) :
    A.homotopyAt s q = A (s, q) :=
  (rfl)

@[simp]
theorem homotopyAt_zero {F G : Homotopy f₀ f₁}
    (A : F.toContinuousMap.HomotopyRel G.toContinuousMap ({0, 1} ×ˢ univ)) :
    A.homotopyAt 0 = F :=
  Homotopy.ext A.apply_zero

@[simp]
theorem homotopyAt_one {F G : Homotopy f₀ f₁}
    (A : F.toContinuousMap.HomotopyRel G.toContinuousMap ({0, 1} ×ˢ univ)) :
    A.homotopyAt 1 = G :=
  Homotopy.ext A.apply_one

end ContinuousMap.HomotopyRel
