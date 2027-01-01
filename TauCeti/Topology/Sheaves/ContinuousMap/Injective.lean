/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Topology.ExtremallyDisconnected
public import TauCeti.Topology.Sheaves.ContinuousMap.Basic
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.CategoryTheory.Sites.Limits
import Mathlib.Topology.Instances.AddCircle.Real
import TauCeti.GroupTheory.Divisible.Extension
import TauCeti.Topology.ExtremallyDisconnected

/-!
# Injectivity of the sheaf of continuous maps on an extremally disconnected space

Let `S` be an extremally disconnected compact Hausdorff space and `A` a divisible compact Hausdorff
topological abelian group, for example the circle `ℝ/ℤ`. The sheaf `U ↦ C(U, A)` is an injective
sheaf of abelian groups on `S`, and it is already injective as a presheaf.

## Main statements

* `TopCat.injective_continuousMapAddCommGrpPresheaf`: for `S` and `A` as above, `U ↦ C(U, A)` is an
  injective presheaf of abelian groups.
* `TopCat.injective_continuousMapAddCommGrpSheaf`: for `S` and `A` as above, `U ↦ C(U, A)` is an
  injective sheaf of abelian groups.

## References

* L. Fargues, P. Scholze,
  [*Geometrization of the local Langlands correspondence*](https://arxiv.org/abs/2102.13459),
  Lemma VII.1.7, for `A = ℝ/ℤ`. The source extends a map of sheaves by Zorn's lemma; here all
  sections are extended at once, because `S` is projective among compact Hausdorff spaces.
* A. M. Gleason, *Projective topological spaces*, Illinois J. Math. 2 (1958), 482–489, Theorem 2.5
-/

public section

open CategoryTheory TopologicalSpace Opposite Set DirectSum

universe u v w

section Extension

variable {S : Type u} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ExtremallyDisconnected S]
  {A : Type v} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A]
  [T2Space A] {M : Type w} [AddCommGroup M]

omit [CompactSpace S] [T2Space S] in
/-- A point in the closures of two open subsets is in the closure of their intersection. -/
private theorem mem_closure_inf {V W : Opens S} {x : S} (hV : x ∈ closure (V : Set S))
    (hW : x ∈ closure (W : Set S)) : x ∈ closure ((V ⊓ W : Opens S) : Set S) := by
  rw [Opens.coe_inf, ← ExtremallyDisconnected.closure_inter_closure V.isOpen W.isOpen]
  exact ⟨hV, hW⟩

omit [CompactSpace S] [T2Space S] in
/-- Compatible homomorphisms `Φ W : R W → C(W, A)` have extensions `g W r` of `Φ W r` to `S`, and
these are additive on closures, also for elements with different domains. -/
private theorem exists_extension_add {R : Opens S → AddSubgroup M}
    (hR : Antitone R) (Φ : ∀ W, R W →+ C(W, A))
    (hΦ : ∀ {V W} (h : V ≤ W) (r : R W) (x : V),
      Φ V ⟨r, hR h r.property⟩ x = Φ W r ⟨x, h x.property⟩) :
    ∃ g : ∀ W, R W → C(S, A), (∀ W (r : R W) (x : W), g W r x = Φ W r x) ∧
      ∀ {V₁ V₂ V₃ : Opens S} {x : S}, x ∈ closure (V₁ : Set S) → x ∈ closure (V₂ : Set S) →
        x ∈ closure (V₃ : Set S) → ∀ (r₁ : R V₁) (r₂ : R V₂) (r₃ : R V₃), (r₁ + r₂ : M) = r₃ →
          g V₁ r₁ x + g V₂ r₂ x = g V₃ r₃ x := by
  have hext (W) (r : R W) : ∃ g : C(S, A), ∀ x : W, g x = Φ W r x := by
    have hr (x : W) : Function.extend Subtype.val (Φ W r) 0 x = Φ W r x :=
      Subtype.val_injective.extend_apply _ _ x
    obtain ⟨g, hg⟩ := ExtremallyDisconnected.exists_continuousMap_eqOn W.isOpen
      (f := Function.extend Subtype.val (Φ W r) 0)
      (continuousOn_iff_continuous_domRestrict.mpr ((Φ W r).continuous.congr fun x ↦ (hr x).symm))
    exact ⟨g, fun x ↦ (hg x.property).trans (hr x)⟩
  choose g hg using hext
  refine ⟨g, hg, fun {V₁ V₂ V₃ x} h₁ h₂ h₃ r₁ r₂ r₃ h ↦ ?_⟩
  refine EqOn.closure (s := ((V₁ ⊓ V₂ ⊓ V₃ : Opens S) : Set S)) (f := fun y ↦ _ + _)
    (fun y hy ↦ ?_) (by fun_prop) (by fun_prop) (mem_closure_inf (mem_closure_inf h₁ h₂) h₃)
  have l₁ : V₁ ⊓ V₂ ⊓ V₃ ≤ V₁ := inf_le_left.trans inf_le_left
  have l₂ : V₁ ⊓ V₂ ⊓ V₃ ≤ V₂ := inf_le_left.trans inf_le_right
  have l₃ : V₁ ⊓ V₂ ⊓ V₃ ≤ V₃ := inf_le_right
  have e₁ := (hg _ r₁ ⟨y, l₁ hy⟩).trans (hΦ l₁ r₁ ⟨y, hy⟩).symm
  have e₂ := (hg _ r₂ ⟨y, l₂ hy⟩).trans (hΦ l₂ r₂ ⟨y, hy⟩).symm
  have e₃ := (hg _ r₃ ⟨y, l₃ hy⟩).trans (hΦ l₃ r₃ ⟨y, hy⟩).symm
  beta_reduce
  rw [e₁, e₂, e₃, ← _root_.add_apply, ← map_add]
  exact congrArg (fun r ↦ Φ _ r ⟨y, hy⟩) (Subtype.ext h)

/-- Injectivity of `U ↦ C(U, A)` for a constant presheaf `M`: compatible homomorphisms
`R W → C(W, A)` on a subpresheaf `R` of `M` extend to a homomorphism `M → C(S, A)`. -/
private theorem exists_forall_apply_eq [IsDivisibleBy A ℤ] {R : Opens S → AddSubgroup M}
    (hR : Antitone R) (Φ : ∀ W, R W →+ C(W, A))
    (hΦ : ∀ {V W} (h : V ≤ W) (r : R W) (x : V),
      Φ V ⟨r, hR h r.property⟩ x = Φ W r ⟨x, h x.property⟩) :
    ∃ a : M →+ C(S, A), ∀ W (r : R W) (x : W), a r x = Φ W r x := by
  obtain ⟨g, hg, hadd⟩ := exists_extension_add hR Φ hΦ
  have hzero {V : Opens S} {x : S} (hV : x ∈ closure (V : Set S)) : g V 0 x = 0 := by
    simpa using hadd hV hV hV 0 0 0 (by simp)
  have hagree {V W : Opens S} {x : S} (hV : x ∈ closure (V : Set S))
      (hW : x ∈ closure (W : Set S)) (r : R V) (s : R W) (h : (r : M) = s) :
      g V r x = g W s x := by
    simpa [hzero hV] using hadd hV hV hW r 0 s (by simpa using h)
  -- The points of `E` over `x` are the homomorphisms `M → A` with the values prescribed at `x`.
  let E : Set (S × (M → A)) := {p | (∀ m n, p.2 (m + n) = p.2 m + p.2 n) ∧
    ∀ W (r : R W), p.1 ∈ closure (W : Set S) → p.2 r = g W r p.1}
  have hE : IsClosed E := by
    simp only [E, ofPred_and]
    refine ((isClosed_setOfPred_map_add M A).preimage continuous_snd).inter ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun W ↦ isClosed_iInter fun r ↦ isClosed_imp ?_
      (isClosed_eq (by fun_prop) (by fun_prop))
    exact (ExtremallyDisconnected.open_closure _ W.isOpen).preimage continuous_fst
  have : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  have hsurj : Function.Surjective fun p : E ↦ p.val.1 := fun x ↦ by
    let I : AddSubgroup M :=
      { carrier := {r | ∃ W : Opens S, x ∈ closure (W : Set S) ∧ r ∈ R W}
        zero_mem' := ⟨⊤, subset_closure (Opens.mem_top x), zero_mem _⟩
        add_mem' := fun ⟨V, hV, hr⟩ ⟨W, hW, hs⟩ ↦
          ⟨V ⊓ W, mem_closure_inf hV hW, add_mem (hR inf_le_left hr) (hR inf_le_right hs)⟩
        neg_mem' := fun ⟨W, hW, hr⟩ ↦ ⟨W, hW, neg_mem hr⟩ }
    let χ : I →+ A := AddMonoidHom.mk' (fun r ↦ g _ ⟨r, r.property.choose_spec.2⟩ x) fun r s ↦
      (hadd r.property.choose_spec.1 s.property.choose_spec.1 (r + s).property.choose_spec.1
        _ _ _ rfl).symm
    obtain ⟨ψ, hψ⟩ := AddMonoidHom.exists_comp_eq_of_injective_of_isDivisibleBy
      (f := I.subtype) I.subtype_injective χ
    refine ⟨⟨(x, ψ), map_add ψ, fun W r hx ↦ ?_⟩, rfl⟩
    let z : I := ⟨r, W, hx, r.property⟩
    exact (DFunLike.congr_fun hψ z).trans (hagree z.property.choose_spec.1 hx _ _ rfl)
  obtain ⟨s, hs, hsx⟩ := ExtremallyDisconnected.exists_continuous_rightInverse (by fun_prop) hsurj
  refine ⟨AddMonoidHom.mk' (fun m ↦ ⟨fun x ↦ (s x).val.2 m, by fun_prop⟩)
    fun m n ↦ ContinuousMap.ext fun x ↦ (s x).property.1 m n, fun W r x ↦ ?_⟩
  have h := (s x).property.2 W r (by rw [hsx]; exact subset_closure x.property)
  rw [hsx] at h
  exact h.trans (hg W r x)

end Extension

namespace TopCat

section Relations

variable {S : TopCat.{u}} (G : S.Presheaf AddCommGrpCat.{max u v})

open scoped Classical in
/-- The sum in `G(W)` of the restrictions of those sections of `G` whose domain contains `W`. -/
private noncomputable def sumRestrict (W : Opens S) :
    (⨁ U : Opens S, G.obj (op U)) →+ G.obj (op W) :=
  DirectSum.toAddMonoid fun U ↦ if h : W ≤ U then (G.map (homOfLE h).op).hom else 0

open scoped Classical in
private theorem sumRestrict_of {W U : Opens S} (h : W ≤ U) (s : G.obj (op U)) :
    sumRestrict G W (DirectSum.of (fun U : Opens S ↦ G.obj (op U)) U s) =
      G.map (homOfLE h).op s := by
  simp [sumRestrict, h]

open scoped Classical in
private theorem sumRestrict_of_self {W : Opens S} (s : G.obj (op W)) :
    sumRestrict G W (DirectSum.of (fun U : Opens S ↦ G.obj (op U)) W s) = s := by
  rw [sumRestrict_of G le_rfl, Subsingleton.elim (homOfLE (le_refl W)) (𝟙 W), op_id, G.map_id,
    ConcreteCategory.id_apply]

private theorem sumRestrict_of_le {V W : Opens S} (h : V ≤ W)
    {r : ⨁ U : Opens S, G.obj (op U)} (hr : ∀ U, ¬ W ≤ U → r U = 0) :
    sumRestrict G V r = G.map (homOfLE h).op (sumRestrict G W r) := by
  classical
  rw [← DirectSum.sum_support_of r]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hW : W ≤ U := by_contra fun hW ↦ DFinsupp.mem_support_iff.mp hU (hr U hW)
  rw [sumRestrict_of G hW, sumRestrict_of G (h.trans hW), ← ConcreteCategory.comp_apply,
    ← G.map_comp, ← op_comp, homOfLE_comp]

end Relations

variable (S : TopCat.{u}) [CompactSpace S] [T2Space S] [ExtremallyDisconnected S]
  (A : Type v) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [CompactSpace A]
  [T2Space A] [IsDivisibleBy A ℤ]

variable {S A} in
open scoped Classical in
/-- All sections of `G` can be extended to `S` at once: a morphism `g` from a subpresheaf `F` of `G`
to `U ↦ C(U, A)` comes from a homomorphism on `⨁ U, G(U)` that is compatible with restrictions. -/
private theorem exists_directSum_hom {F G : S.Presheaf AddCommGrpCat.{max u v}} (f : F ⟶ G) [Mono f]
    (g : F ⟶ continuousMapAddCommGrpPresheaf S A) :
    ∃ a : (⨁ U : Opens S, G.obj (op U)) →+ C(S, A),
      (∀ (U : Opens S) (s : F.obj (op U)),
        (a (.of (fun U : Opens S ↦ G.obj (op U)) U (f.app (op U) s))).comp
          ⟨Subtype.val, continuous_subtypeVal⟩ = g.app (op U) s) ∧
      ∀ {U V : Opens S} (h : V ≤ U) (s : G.obj (op U)) (x : V),
        a (.of (fun U : Opens S ↦ G.obj (op U)) V (G.map (homOfLE h).op s)) x =
          a (.of (fun U : Opens S ↦ G.obj (op U)) U s) x := by
  have hf (W : Opens S) : Function.Injective (f.app (op W)).hom :=
    (AddCommGrpCat.mono_iff_injective _).mp inferInstance
  let R (W : Opens S) : AddSubgroup (⨁ U : Opens S, G.obj (op U)) :=
    { carrier := {r | (∀ U, ¬ W ≤ U → r U = 0) ∧ sumRestrict G W r ∈ (f.app (op W)).hom.range}
      zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
      add_mem' := fun hr hs ↦ ⟨fun U hU ↦ by simp [hr.1 U hU, hs.1 U hU], by
        simpa using add_mem hr.2 hs.2⟩
      neg_mem' := fun hr ↦
        ⟨fun U hU ↦ (DFinsupp.neg_apply _ _).trans (by rw [hr.1 U hU, neg_zero]),
          by simpa using hr.2⟩ }
  have hres {V W : Opens S} (h : V ≤ W) (r : R W) (y : F.obj (op W))
      (hy : f.app (op W) y = sumRestrict G W r) :
      f.app (op V) (F.map (homOfLE h).op y) = sumRestrict G V r := by
    rw [sumRestrict_of_le G h r.property.1, ← hy]
    exact NatTrans.naturality_apply f _ y
  have hR : Antitone R := fun V W h r hr ↦
    ⟨fun U hU ↦ hr.1 U fun hW ↦ hU (h.trans hW), hr.2.elim fun y hy ↦
      ⟨_, hres h ⟨r, hr⟩ y hy⟩⟩
  choose y hy using fun (W : Opens S) (r : R W) ↦ r.property.2
  let Φ (W : Opens S) : R W →+ C(W, A) := AddMonoidHom.mk' (fun r ↦ g.app (op W) (y W r))
    fun r s ↦ by
      refine (congrArg _ (hf W ?_)).trans (map_add (g.app (op W)).hom (y W r) (y W s))
      refine (hy W (r + s)).trans (((map_add _ _ _).trans ?_).symm)
      exact (congrArg₂ (· + ·) (hy W r) (hy W s)).trans (map_add _ _ _).symm
  have hΦ {W : Opens S} (r : R W) (z : F.obj (op W))
      (hz : f.app (op W) z = sumRestrict G W r) : Φ W r = g.app (op W) z :=
    congrArg (g.app (op W)) (hf W ((hy W r).trans hz.symm))
  obtain ⟨a, ha⟩ := exists_forall_apply_eq hR Φ fun {V W} h r x ↦ by
    rw [hΦ _ _ (hres h r _ (hy W r)), hΦ r _ (hy W r)]
    exact DFunLike.congr_fun (F := C(V, A)) ((NatTrans.naturality_apply g (homOfLE h).op _).trans
      (continuousMapAddCommGrpPresheaf_map_apply (homOfLE h).op (g.app (op W) (y W r)))) x
  let ι (U : Opens S) := DirectSum.of (fun U : Opens S ↦ G.obj (op U)) U
  have hι {U : Opens S} (s : G.obj (op U)) {V : Opens S} (h : V ≤ U) (W) (hW : ¬ V ≤ W) :
      ι U s W = 0 := DirectSum.of_eq_of_ne _ _ _ fun e ↦ hW (e ▸ h)
  refine ⟨a, fun U s ↦ ContinuousMap.ext fun x ↦ ?_, fun {U V} hVU s x ↦ ?_⟩
  · have h₀ := sumRestrict_of_self G (f.app (op U) s)
    have h := ha U ⟨ι U (f.app (op U) s), fun W hW ↦ hι _ le_rfl _ hW, s, h₀.symm⟩ x
    rwa [hΦ _ s h₀.symm] at h
  · have h₀ : sumRestrict G V (ι V (G.map (homOfLE hVU).op s) - ι U s) = 0 := by
      rw [map_sub, sumRestrict_of_self, sumRestrict_of G hVU, sub_self]
    have hr : ι V (G.map (homOfLE hVU).op s) - ι U s ∈ R V := by
      refine ⟨fun W hW ↦ ?_, h₀ ▸ zero_mem _⟩
      rw [DirectSum.sub_apply, hι _ le_rfl _ hW, hι _ hVU _ hW, sub_zero]
    have h := ha _ ⟨_, hr⟩ x
    rw [hΦ ⟨_, hr⟩ 0 ((map_zero _).trans h₀.symm), map_zero, map_sub,
      _root_.sub_apply] at h
    exact sub_eq_zero.mp h

/-- For an extremally disconnected compact Hausdorff space `S` and a divisible compact Hausdorff
topological abelian group `A`, the presheaf `U ↦ C(U, A)` is an injective presheaf of abelian
groups. -/
instance injective_continuousMapAddCommGrpPresheaf :
    Injective (continuousMapAddCommGrpPresheaf S A) where
  factors {F G} g f _ := by
    classical
    obtain ⟨a, haf, hres⟩ := exists_directSum_hom f g
    refine ⟨{ app U := AddCommGrpCat.ofHom
                ((ContinuousMap.compAddMonoidHom' ⟨Subtype.val, continuous_subtypeVal⟩).comp
                  (a.comp (DirectSum.of (fun U : Opens S ↦ G.obj (op U)) U.unop)))
              naturality U V i := ?_ }, ?_⟩
    · ext s
      refine Eq.trans ?_ (continuousMapAddCommGrpPresheaf_map_apply i _).symm
      -- both sides are now restrictions of the maps `a (of U s)`; compare them at each point
      exact ContinuousMap.ext fun x ↦ hres i.unop.le s x
    · ext U s
      exact haf U.unop s

/-- For an extremally disconnected compact Hausdorff space `S` and a divisible compact Hausdorff
topological abelian group `A`, for example the circle, the sheaf `U ↦ C(U, A)` is an injective
sheaf of abelian groups. -/
instance injective_continuousMapAddCommGrpSheaf :
    Injective (continuousMapAddCommGrpSheaf S A) :=
  (sheafToPresheaf _ _).injective_of_map_injective
    (injective_continuousMapAddCommGrpPresheaf S A)

/-- The sheaf of continuous maps to the circle `ℝ/ℤ` is injective. -/
example : Injective (continuousMapAddCommGrpSheaf S UnitAddCircle) :=
  inferInstance

end TopCat
