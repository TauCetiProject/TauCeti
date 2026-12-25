/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Operations
public import TauCeti.Topology.Sheaves.Cech.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Exact
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Sites.SheafCohomology.LongExactSequence
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Flasque.Basic
import TauCeti.Topology.Sheaves.InjectiveImage
import TauCeti.CategoryTheory.Limits.Lattice

/-!
# Cartan's criterion: Čech acyclicity on a basis implies cohomological acyclicity

Let `X` be a topological space and `B` a set of opens of `X` which is closed under binary
intersections, consists of quasi-compact opens, and is a basis of the topology inside each of its
members. Let `F` be a sheaf of abelian groups on `X` which is Čech acyclic for the finite covers of
members of `B` by members of `B`: for every finite nonempty family `U i` in `B` and every `Y ∈ B`
contained in their union, the augmented Čech complex of `V ↦ F(Y ∩ V)` for `U`, that is, of the
cover of `Y` by the opens `Y ∩ U i`, is exact (`TauCeti.Topology.IsCechAcyclicOn`). Then `F` has
no cohomology in positive degrees on the members of `B`
(`TauCeti.Topology.subsingleton_H'_succ_of_isCechAcyclicOn`).

This is how the vanishing of the higher cohomology of a quasi-coherent sheaf on an affine scheme is
deduced from the exactness of the Čech complexes of standard covers, with `B` the basic opens.

The proof gives more: Čech classes need not vanish, it is enough that a set `Φ` of endomorphisms of
`F` annihilates them. Then every product of `2 ^ n` elements of `Φ` annihilates `Hⁿ⁺¹(Y, F)`. For an
action of a commutative ring and an idempotent ideal `I`, such as the ideal of almost mathematics,
`I` itself annihilates all positive cohomology. Cartan's criterion is the case `Φ = {1}`.

The proof is by dimension shifting along the chosen embedding `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` of `F` into an
injective sheaf, which is flasque, so that its Čech complexes are exact for all finite covers
(`TopCat.Sheaf.quasiIso_cechAugmentation_prod_of_isFlasque`).

* If `φ ∈ Φ` kills the Čech classes of degree one, then `φ s` lifts to `I(Y)` for every section `s`
  of `Q` over `Y ∈ B`: the section lifts locally, hence, `Y` being quasi-compact, on a finite cover
  of `Y` by members of `B`, and the differences of the local lifts form a Čech cocycle of `F`.
  So `φ` annihilates `H¹(Y, F)`.
* A product of two elements of `Φ` kills the positive degree Čech classes of `Q`: one factor lifts a
  cocycle of `Q` to a cochain of `I`, and the other corrects the lift to a cocycle.
* Finally `Hⁿ⁺¹(Y, Q) ⟶ Hⁿ⁺²(Y, F)` is onto, and induction on the degree, for all sheaves at
  once, concludes.

## Main definitions

* `TauCeti.Topology.IsCechAcyclicOn B F`: `F` is Čech acyclic for the finite covers of members of
  `B` by members of `B`.

## Main results

* `TauCeti.Topology.cohomologyPresheafFunctor_map_app_eq_zero_of_mem_pow`: the bound for a set of
  endomorphisms which annihilate the Čech classes.
* `TauCeti.Topology.cohomologyPresheafFunctor_map_app_eq_zero_of_isIdempotentElem`: almost Čech
  acyclicity on `B` implies almost vanishing of cohomology on `B`.
* `TauCeti.Topology.subsingleton_H'_succ_of_isCechAcyclicOn`: Cartan's criterion, `Hⁿ⁺¹(Y, F) = 0`
  for every member `Y` of `B`.
* `TauCeti.Topology.prod_pi_mem_of_inf_mem`: a set of opens closed under binary intersections
  contains the finite intersections `Y ∩ U (a 0) ∩ ⋯ ∩ U (a n)` of its members.

## References

* The Stacks Project, Lemma 20.11.9 (Cartan's criterion), whose proof is followed here, and
  Lemma 30.2.2 (tag 01XB), where it is applied to the standard opens of an affine scheme.
* P. Scholze, *Perfectoid spaces*, the proof of Proposition 6.14, for the almost version.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian TauCeti.CategoryTheory
open scoped Pointwise

universe u

namespace TauCeti.Topology

variable {X : TopCat.{u}}

/-- A sheaf `F` of abelian groups on `X` is *Čech acyclic on* a set `B` of opens if for every
finite nonempty family `U i` of members of `B` and every member `Y` of `B` contained in their union,
the augmented Čech complex `0 ⟶ F(Y) ⟶ Č⁰(U, F(Y ∩ -)) ⟶ Č¹(U, F(Y ∩ -)) ⟶ ⋯` of the cover of `Y`
by the opens `Y ∩ U i` is exact. -/
def IsCechAcyclicOn (B : Set (Opens X))
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) : Prop :=
  ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X), Y ∈ B →
    (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i →
      QuasiIso (cechAugmentation U isTerminalTop ((prod.functor.obj Y).op ⋙ F.obj))

variable {B : Set (Opens X)}

/-- Unfolding `IsCechAcyclicOn`: Čech acyclicity on `B` is the exactness of the augmented Čech
complexes of the finite covers of members of `B` by members of `B`. -/
theorem isCechAcyclicOn_iff {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} :
    IsCechAcyclicOn B F ↔
      ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X), Y ∈ B →
        (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i →
          QuasiIso (cechAugmentation U isTerminalTop ((prod.functor.obj Y).op ⋙ F.obj)) :=
  Iff.rfl

section

variable (hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B) (hcpt : ∀ U ∈ B, IsCompact (U : Set X))
  (hbasis : ∀ U ∈ B, ∀ V : Opens X, V ≤ U → ∀ x ∈ V, ∃ W ∈ B, x ∈ W ∧ W ≤ V)

include hinf in
/-- A set of opens closed under binary intersections contains the intersection of a member with
finitely many members. -/
private lemma inf_finsetInf_mem {ι : Type u} {U : ι → Opens X} (hU : ∀ i, U i ∈ B) {Y : Opens X}
    (hY : Y ∈ B) (s : Finset ι) : Y ⊓ s.inf U ∈ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hY
  | insert a s _ ih =>
    rw [Finset.inf_insert, inf_left_comm]
    exact hinf _ (hU a) _ ih

include hinf in
/-- If a set `B` of opens is closed under binary intersections, then the product of a member `Y`
with finitely many members `U (a 0), …, U (a n)`, which in the poset of opens is their
intersection, is again a member. -/
theorem prod_pi_mem_of_inf_mem {ι : Type u} {U : ι → Opens X} (hU : ∀ i, U i ∈ B) {Y : Opens X}
    (hY : Y ∈ B) (n : ℕ) (a : Fin (n + 1) → ι) : (Y ⨯ ∏ᶜ fun j ↦ U (a j)) ∈ B := by
  classical
  rw [CompleteLattice.prod_eq_inf, CompleteLattice.finite_product_eq_finset_univ_inf]
  exact Finset.inf_image Finset.univ a U ▸ inf_finsetInf_mem hinf hU hY _

/-- The Čech complex, for the family `U`, of the sheaf restricted to `Y`. -/
-- An `abbrev`, so that the lemmas about `cechComplexFunctor` apply to it.
private abbrev cechOn {ι : Type u} (U : ι → Opens X) (Y : Opens X) :
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ CochainComplex AddCommGrpCat.{u} ℕ :=
  sheafToPresheaf _ AddCommGrpCat.{u} ⋙
    (Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj (prod.functor.obj Y).op ⋙
      cechComplexFunctor U

/-- Every cocycle of degree `n + 1` is sent by `f` to a coboundary. -/
private def KillsCocycles {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (n : ℕ) : Prop :=
  ∀ z : K.X (n + 1), K.d (n + 1) (n + 2) z = 0 → ∃ v : L.X n, L.d n (n + 1) v = f.f (n + 1) z

/-- A map which vanishes on the homology of degree `n + 1` sends cocycles to coboundaries. -/
private lemma killsCocycles_of_homologyMap_eq_zero {K L : CochainComplex AddCommGrpCat.{u} ℕ}
    (f : K ⟶ L) (n : ℕ) (hf : HomologicalComplex.homologyMap f (n + 1) = 0) :
    KillsCocycles f n := by
  intro z hz
  have h₁ := ShortComplex.exact_of_f_is_kernel
    (ShortComplex.mk (K.iCycles (n + 1)) (K.d (n + 1) (n + 2)) (K.iCycles_d _ _))
    (K.cyclesIsKernel (n + 1) (n + 2) (by simp))
  obtain ⟨c, hc⟩ := (ShortComplex.ab_exact_iff _).1 h₁ z hz
  have h₂ := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (L.toCycles n (n + 1)) (L.homologyπ (n + 1)) (L.toCycles_comp_homologyπ _ _))
    (L.homologyIsCokernel n (n + 1) (by simp))
  have h₃ : L.homologyπ (n + 1) (HomologicalComplex.cyclesMap f (n + 1) c) = 0 := by
    rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality, hf, comp_zero]
    rfl
  obtain ⟨v, hv⟩ := (ShortComplex.ab_exact_iff _).1 h₂ _ h₃
  refine ⟨v, ?_⟩
  have h₄ := congrArg (L.iCycles (n + 1)) hv
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.toCycles_i] at h₄
  rw [h₄, ← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i,
    ConcreteCategory.comp_apply]
  exact congrArg _ hc

/-- The diagram chase behind dimension shifting: `a : K₁ ⟶ K₂` and `b : K₂ ⟶ K₃` are exact at
`K₂`, and `α`, `β`, `γ` are compatible endomorphisms. -/
private lemma exists_cocycle_of_killsCocycles {K₁ K₂ K₃ : CochainComplex AddCommGrpCat.{u} ℕ}
    (a : K₁ ⟶ K₂) (b : K₂ ⟶ K₃) (α : K₁ ⟶ K₁) (β : K₂ ⟶ K₂) (γ : K₃ ⟶ K₃)
    (hab : a ≫ b = 0) (haβ : α ≫ a = a ≫ β) (hbγ : β ≫ b = b ≫ γ) (m : ℕ)
    (ha : Function.Injective (a.f (m + 2)))
    (hex : ∀ x : K₂.X (m + 1), b.f (m + 1) x = 0 → ∃ z, a.f (m + 1) z = x)
    (hα : KillsCocycles α m) (c : K₂.X m) (hc : b.f (m + 1) (K₂.d m (m + 1) c) = 0) :
    ∃ w : K₂.X m, K₂.d m (m + 1) w = 0 ∧ b.f m w = γ.f m (b.f m c) := by
  have comm {K L : CochainComplex AddCommGrpCat.{u} ℕ} (f : K ⟶ L) (i j : ℕ) (x : K.X i) :
      L.d i j (f.f i x) = f.f j (K.d i j x) := by
    rw [← ConcreteCategory.comp_apply, f.comm, ConcreteCategory.comp_apply]
  obtain ⟨z, hz⟩ := hex _ hc
  have hdz : K₁.d (m + 1) (m + 2) z = 0 := by
    apply ha
    rw [map_zero, ← comm a, hz, ← ConcreteCategory.comp_apply, K₂.d_comp_d]
    rfl
  obtain ⟨v, hv⟩ := hα z hdz
  refine ⟨β.f m c - a.f m v, ?_, ?_⟩
  · rw [map_sub, comm β, comm a, hv, ← hz, sub_eq_zero, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply (α.f _), ← HomologicalComplex.comp_f,
      ← HomologicalComplex.comp_f, haβ]
  · have h₁ : b.f m (a.f m v) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, hab]
      rfl
    rw [map_sub, h₁, sub_zero, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, hbγ,
      HomologicalComplex.comp_f, ConcreteCategory.comp_apply]

/-- The Čech complex of the restriction to `Y` sends the zero morphism to zero. -/
private lemma cechOn_map_zero {ι : Type u} (U : ι → Opens X) (Y : Opens X)
    (G H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :
    (cechOn U Y).map (0 : G ⟶ H) = 0 := by
  ext1 m
  change ((cechComplexFunctor U).map (0 : (prod.functor.obj Y).op ⋙ G.obj ⟶
    (prod.functor.obj Y).op ⋙ H.obj)).f m = 0
  rw [cechComplexFunctor_map_f]
  refine Limits.Pi.hom_ext _ _ fun a ↦ ?_
  erw [Limits.Pi.map_π, zero_comp]
  exact comp_zero

/- The next two lemmas give the coordinates of a cochain on elements. Rewriting with the morphism
equalities fails on elements, because the index type of the Čech product unfolds. -/

/-- The coordinates of the image of a cochain under a morphism of presheaves. -/
private lemma cechπ_map_apply {ι : Type u} (U : ι → Opens X)
    {P Q : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}} (α : P ⟶ Q) (n : ℕ) (a : Fin (n + 1) → ι)
    (x : ((cechComplexFunctor U).obj P).X n) :
    Pi.π (fun a : Fin (n + 1) → ι ↦ Q.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        (((cechComplexFunctor U).map α).f n x) =
      α.app _ (Pi.π (fun a : Fin (n + 1) → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a x) :=
  ConcreteCategory.congr_hom (cechComplexFunctor_map_f_π U P α n a) x

/-- The coordinates of the degree-zero augmentation are restrictions. -/
private lemma cechπ_augmentation_apply {ι : Type u} (U : ι → Opens X)
    (P : (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u}) (a : Fin 1 → ι) (x : P.obj (op ⊤)) :
    Pi.π (fun a : Fin 1 → ι ↦ P.obj (op (∏ᶜ fun j ↦ U (a j)))) a
        (cechAugmentation₀ U isTerminalTop P x) =
      P.map (isTerminalTop.from (∏ᶜ fun j ↦ U (a j))).op x :=
  ConcreteCategory.congr_hom (cechAugmentation₀_comp_π U isTerminalTop P a) x

/-- A Čech cochain lifts along a morphism of sheaves if all its components lift. -/
private lemma exists_cechOn_map_f_eq {G H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : G ⟶ H) {ι : Type u} (U : ι → Opens X) (Y : Opens X) (m : ℕ)
    (y : ((cechOn U Y).obj H).X m)
    (hy : ∀ a : Fin (m + 1) → ι, ∃ t : G.obj.obj (op (Y ⨯ ∏ᶜ fun j ↦ U (a j))),
      f.hom.app _ t = Pi.π (fun a : Fin (m + 1) → ι ↦
        H.obj.obj (op (Y ⨯ ∏ᶜ fun j ↦ U (a j)))) a y) :
    ∃ c : ((cechOn U Y).obj G).X m, ((cechOn U Y).map f).f m c = y := by
  choose t ht using hy
  let c : ((cechOn U Y).obj G).X m := (Concrete.productEquiv
    (fun a : Fin (m + 1) → ι ↦ G.obj.obj (op (Y ⨯ ∏ᶜ fun j ↦ U (a j))))).symm t
  refine ⟨c, cechComplexFunctor_obj_X_ext U _ fun a ↦ ?_⟩
  dsimp only [cechOn, Functor.comp_obj, Functor.comp_map]
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    cechXIso_hom_π]
  erw [cechComplexFunctor_map_f_π, ConcreteCategory.comp_apply]
  exact (congrArg _ (Concrete.productEquiv_symm_apply_π _ t a)).trans (ht a)

/-- Exactness of the Čech complexes of `0 ⟶ F ⟶ I ⟶ Q`, for the chosen injective `I`. -/
private lemma cechOn_injectiveCokernelSequence
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {ι : Type u} (U : ι → Opens X)
    (Y : Opens X) (m : ℕ) :
    Function.Injective (((cechOn U Y).map (injectiveCokernelSequence F).f).f m) ∧
      ∀ x, ((cechOn U Y).map (injectiveCokernelSequence F).g).f m x = 0 →
        ∃ z, ((cechOn U Y).map (injectiveCokernelSequence F).f).f m z = x := by
  have hS := shortExact_map_cechComplexFunctor U
    (F.injectiveImageSequence.map ((Functor.whiskeringLeft _ _ AddCommGrpCat.{u}).obj
      (prod.functor.obj Y).op))
    (fun _ _ ↦ F.injectiveImageSequence_map_shortExact _)
  have hm := hS.map_of_exact (HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) m)
  refine ⟨(AddCommGrpCat.mono_iff_injective _).1 hm.mono_f, fun x hx ↦
    (ShortComplex.ab_exact_iff _).1 hm.exact x ?_⟩
  let j : Limits.image (cokernel.π (Injective.ι F)).hom ⟶ (cokernel (Injective.ι F)).obj :=
    Limits.image.ι _
  have : Mono (((cechComplexFunctor U).map
      (Functor.whiskerLeft (prod.functor.obj Y).op j)).f m) := by
    have : Mono j := inferInstanceAs (Mono (Limits.image.ι _))
    have (a : Fin (m + 1) → ι) : Mono ((Functor.whiskerLeft (prod.functor.obj Y).op j).app
        (op (∏ᶜ fun k ↦ U (a k)))) := (NatTrans.mono_iff_mono_app j).1 inferInstance _
    rw [cechComplexFunctor_map_f]
    exact Limits.Pi.map_mono _
  apply (AddCommGrpCat.mono_iff_injective _).1 this
  rw [map_zero, ← ConcreteCategory.comp_apply]
  change (((cechComplexFunctor U).map (Functor.whiskerLeft (prod.functor.obj Y).op
    F.injectiveImageSequence.g)).f m ≫
      ((cechComplexFunctor U).map (Functor.whiskerLeft (prod.functor.obj Y).op j)).f m) x = 0
  rw [← HomologicalComplex.comp_f, ← Functor.map_comp, ← Functor.whiskerLeft_comp]
  erw [Limits.image.fac]
  exact hx

/-- An endomorphism of `F` extends to the sequence `0 ⟶ F ⟶ I ⟶ Q ⟶ 0`. -/
private lemma exists_injectiveCokernelSequence_hom
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : End F) :
    ∃ τ : End (injectiveCokernelSequence F), (End.asHom τ).τ₁ = End.asHom φ := by
  let e := Injective.factorThru (End.asHom φ ≫ Injective.ι F) (Injective.ι F)
  have he : Injective.ι F ≫ e = End.asHom φ ≫ Injective.ι F := Injective.comp_factorThru _ _
  exact ⟨End.of (X := injectiveCokernelSequence F) (ShortComplex.homMk (End.asHom φ) e
    (cokernel.map _ _ (End.asHom φ) e he.symm) he.symm (cokernel.π_desc _ _ _).symm), rfl⟩

include hcpt hbasis in
/-- If `Φ` kills the Čech classes of degree one, every section of `Q` over a member of `B`, after
applying the induced endomorphism, lifts to `I`. -/
private lemma exists_app_eq_of_killsCocycles
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (τ : End (injectiveCokernelSequence F))
    (hτ : ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X), Y ∈ B →
      (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i → KillsCocycles ((cechOn U Y).map (End.asHom τ).τ₁) 0)
    {Y : Opens X} (hY : Y ∈ B) (s : (cokernel (Injective.ι F)).obj.obj (op Y)) :
    ∃ t : (Injective.under F).obj.obj (op Y),
      (cokernel.π (Injective.ι F)).hom.app (op Y) t = (End.asHom τ).τ₃.hom.app (op Y) s := by
  choose V hVB hxV hVY t ht using fun x : Y ↦
    TopCat.Sheaf.exists_mem_lift_of_epi (hbasis Y hY) (cokernel.π (Injective.ι F)) s x.val
      x.property
  obtain ⟨c, hc⟩ := (hcpt Y hY).elim_finite_subcover (fun x : Y ↦ (V x : Set X))
    (fun x ↦ (V x).isOpen) (fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxV _⟩)
  cases isEmpty_or_nonempty c with
  | inl _ =>
    have hY₀ : Y = ⊥ := eq_bot_iff.2 fun y hy ↦ by
      obtain ⟨x, hx, -⟩ := Set.mem_iUnion₂.1 (hc hy)
      exact isEmptyElim (⟨x, hx⟩ : c)
    have := AddCommGrpCat.subsingleton_of_isZero ((isZero_zero _).of_iso
      ((isZero_zero _).isoIsTerminal
        (TopCat.Sheaf.isTerminalOfEqEmpty (cokernel (Injective.ι F)) hY₀)).symm)
    exact ⟨0, @Subsingleton.elim _ this _ _⟩
  | inr _ => ?_
  let U : c → Opens X := fun x ↦ V x
  have hYU : Y ≤ ⨆ x, U x := by
    intro y hy
    obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (hc hy)
    exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, hyx⟩
  let π := cokernel.π (Injective.ι F)
  let s' : ((prod.functor.obj Y).op ⋙ (cokernel (Injective.ι F)).obj).obj (op ⊤) :=
    (cokernel (Injective.ι F)).obj.map (prod.fst : Y ⨯ ⊤ ⟶ Y).op s
  let y : ((cechOn U Y).obj (cokernel (Injective.ι F))).X 0 :=
    cechAugmentation₀ U isTerminalTop
      ((prod.functor.obj Y).op ⋙ (cokernel (Injective.ι F)).obj) s'
  have hdy : ((cechOn U Y).obj (cokernel (Injective.ι F))).d 0 1 y = 0 := by
    dsimp only [y]
    rw [← ConcreteCategory.comp_apply]
    exact ConcreteCategory.congr_hom (cechAugmentation₀_comp_d U isTerminalTop _) s'
  obtain ⟨c₀, hc₀⟩ := exists_cechOn_map_f_eq π U Y 0 y fun a ↦ by
    let r : Y ⨯ (∏ᶜ fun j ↦ U (a j)) ⟶ U (a 0) := prod.snd ≫ Pi.π _ 0
    refine ⟨(Injective.under F).obj.map r.op (t (a 0).val), ?_⟩
    change _ = Pi.π (fun a : Fin 1 → c ↦ (cokernel (Injective.ι F)).obj.obj
      (op (Y ⨯ ∏ᶜ fun j ↦ U (a j)))) a (cechAugmentation₀ U isTerminalTop
        ((prod.functor.obj Y).op ⋙ (cokernel (Injective.ι F)).obj) s')
    refine Eq.trans ?_ (cechπ_augmentation_apply U
      ((prod.functor.obj Y).op ⋙ (cokernel (Injective.ι F)).obj) a s').symm
    dsimp only [s']
    rw [NatTrans.naturality_apply, ht]
    dsimp
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (cokernel (Injective.ι F)).obj.map
      (Subsingleton.elim _ _)) s
  have hzero : (injectiveCokernelSequence F).f ≫ (injectiveCokernelSequence F).g = 0 :=
    (injectiveCokernelSequence F).zero
  obtain ⟨w, hdw, hw⟩ := exists_cocycle_of_killsCocycles
    ((cechOn U Y).map (injectiveCokernelSequence F).f)
    ((cechOn U Y).map (injectiveCokernelSequence F).g)
    ((cechOn U Y).map (End.asHom τ).τ₁) ((cechOn U Y).map (End.asHom τ).τ₂)
    ((cechOn U Y).map (End.asHom τ).τ₃)
    (by rw [← Functor.map_comp, hzero, cechOn_map_zero])
    (by rw [← Functor.map_comp, ← Functor.map_comp, (End.asHom τ).comm₁₂])
    (by rw [← Functor.map_comp, ← Functor.map_comp, (End.asHom τ).comm₂₃]) 0
    (cechOn_injectiveCokernelSequence F U Y 2).1 (cechOn_injectiveCokernelSequence F U Y 1).2
    (hτ U Y hY (fun x ↦ hVB x) hYU) c₀ (by
      rw [← ConcreteCategory.comp_apply (HomologicalComplex.d _ _ _), ← HomologicalComplex.Hom.comm,
        ConcreteCategory.comp_apply]
      exact (congrArg _ hc₀).trans hdy)
  have hexact := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _
      (cechAugmentation₀_comp_d U isTerminalTop
        ((prod.functor.obj Y).op ⋙ (Injective.under F).obj)))
    (Classical.choice ((quasiIsoAt_cechAugmentation_zero_iff_isLimit U isTerminalTop _).1 (by
      have : TopCat.Presheaf.IsFlasque (TopCat.Sheaf.presheaf (Injective.under F)) :=
        isFlasque_of_injective (Injective.under F)
      exact (TopCat.Sheaf.quasiIso_cechAugmentation_prod_of_isFlasque
        (Injective.under F) U Y hYU).quasiIsoAt 0)))
  obtain ⟨t', ht'⟩ := (ShortComplex.ab_exact_iff _).1 hexact w hdw
  refine ⟨(Injective.under F).obj.map (prod.lift (𝟙 Y) (isTerminalTop.from Y)).op t', ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (cokernel (Injective.ι F)) U Y (fun i ↦ homOfLE (hVY i))
    hYU _ _ fun i ↦ ?_
  -- compare the components of index `i` of the two cochains
  have h := congrArg (Pi.π (fun a : Fin 1 → c ↦ (cokernel (Injective.ι F)).obj.obj
    (op (Y ⨯ ∏ᶜ fun j ↦ U (a j)))) fun _ ↦ i) (hw.trans (congrArg _ hc₀))
  dsimp only [y] at h
  have h' := (cechπ_map_apply U (Functor.whiskerLeft (prod.functor.obj Y).op
    (cokernel.π (Injective.ι F)).hom) 0 (fun _ ↦ i) w).symm.trans (h.trans (cechπ_map_apply U
      (Functor.whiskerLeft (prod.functor.obj Y).op (End.asHom τ).τ₃.hom) 0 (fun _ ↦ i) y))
  dsimp only [y] at h'
  rw [← ht'] at h'
  erw [cechπ_augmentation_apply, cechπ_augmentation_apply] at h'
  replace h := h'
  clear h'
  dsimp [s'] at h
  let e : U i ⟶ Y ⨯ ∏ᶜ fun _ : Fin 1 ↦ U i := prod.lift (homOfLE (hVY i)) (Pi.lift fun _ ↦ 𝟙 _)
  have h' := congrArg ((cokernel (Injective.ι F)).obj.map e.op) h
  simp only [NatTrans.naturality_apply, ← Functor.map_comp_apply, ← op_comp] at h' ⊢
  convert h' using 4

include hinf hcpt hbasis in
/-- The bound, for cohomology written as `Ext` groups and Čech classes written with cocycles. -/
private lemma comp_mk₀_eq_zero_of_mem_pow {Y : Opens X} (hY : Y ∈ B) (n : ℕ)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (Φ : Set (End F))
    (hΦ : ∀ φ ∈ Φ, ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X),
      Y ∈ B → (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i → ∀ m, KillsCocycles ((cechOn U Y).map (End.asHom φ)) m)
    {φ : End F} (hφ : φ ∈ Φ ^ 2 ^ n)
    (x : Ext ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj Y) F (n + 1)) :
    x.comp (Ext.mk₀ (End.asHom φ)) (add_zero _) = 0 := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero, pow_one] at hφ
    have hE := injectiveCokernelSequence_shortExact F
    obtain ⟨τ, hτ⟩ := exists_injectiveCokernelSequence_hom φ
    obtain rfl : φ = End.of (X := F) (End.asHom τ).τ₁ := End.ext hτ.symm
    have : Injective (injectiveCokernelSequence F).X₂ := by dsimp; infer_instance
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hE x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨t, ht⟩ := exists_app_eq_of_killsCocycles hcpt hbasis τ
      (fun ι _ _ U Y hY hU hYU ↦ hΦ _ hφ U Y hY hU hYU 0) hY
      (freeYonedaSheafSectionsEquiv _ Y (injectiveCokernelSequence F).X₃ s)
    have hs : s ≫ (End.asHom τ).τ₃ =
        (freeYonedaSheafSectionsEquiv _ Y (injectiveCokernelSequence F).X₂).symm t ≫
          (injectiveCokernelSequence F).g := by
      apply (freeYonedaSheafSectionsEquiv _ Y (injectiveCokernelSequence F).X₃).injective
      rw [freeYonedaSheafSectionsEquiv_naturality_right,
        freeYonedaSheafSectionsEquiv_naturality_right, AddEquiv.apply_symm_apply]
      exact ht.symm
    rw [Ext.comp_assoc_of_third_deg_zero, hE.extClass_naturality hE (End.asHom τ),
      ← Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, hs, ← Ext.mk₀_comp_mk₀,
      Ext.comp_assoc_of_second_deg_zero, hE.comp_extClass, Ext.comp_zero]
  | succ n ih =>
    have hE := injectiveCokernelSequence_shortExact F
    let S : Set (End (injectiveCokernelSequence F).X₃) :=
      {η | ∃ τ : End (injectiveCokernelSequence F), (End.of (X := F) (End.asHom τ).τ₁) ∈ Φ ∧
        (End.of (X := (injectiveCokernelSequence F).X₃) (End.asHom τ).τ₃) = η}
    have lift (k : ℕ) : ∀ ψ ∈ Φ ^ k,
        ∃ τ : End (injectiveCokernelSequence F), (End.asHom τ).τ₁ = End.asHom ψ ∧
          (End.of (X := (injectiveCokernelSequence F).X₃) (End.asHom τ).τ₃) ∈ S ^ k := by
      induction k with
      | zero =>
        intro ψ hψ
        rw [pow_zero, Set.mem_one] at hψ
        subst hψ
        refine ⟨1, rfl, ?_⟩
        rw [pow_zero, Set.mem_one]
        rfl
      | succ k ihk =>
        intro ψ hψ
        rw [pow_succ] at hψ
        obtain ⟨α, hα, β, hβ, rfl⟩ := Set.mem_mul.1 hψ
        obtain ⟨τ, hτ, hτS⟩ := ihk α hα
        obtain ⟨σ, hσ⟩ := exists_injectiveCokernelSequence_hom β
        have hσS : End.of (X := (injectiveCokernelSequence F).X₃) (End.asHom σ).τ₃ ∈ S :=
          ⟨σ, by rwa [show End.of (X := F) (End.asHom σ).τ₁ = β from End.ext hσ], rfl⟩
        refine ⟨τ * σ, ?_, ?_⟩
        · simp only [End.mul_asHom]
          change (End.asHom σ).τ₁ ≫ (End.asHom τ).τ₁ = End.asHom β ≫ End.asHom α
          rw [hτ, hσ]
        · rw [pow_succ]
          exact Set.mul_mem_mul hτS hσS
    obtain ⟨τ, hτ₁, hτ⟩ := lift _ φ hφ
    obtain rfl : φ = End.of (X := F) (End.asHom τ).τ₁ := End.ext hτ₁.symm
    rw [pow_succ', pow_mul, sq] at hτ
    have : Injective (injectiveCokernelSequence F).X₂ := by dsimp; infer_instance
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hE x (Ext.eq_zero_of_injective _) rfl
    have hy : y.comp (Ext.mk₀ (End.asHom τ).τ₃) (add_zero _) = 0 := by
      refine ih (S * S) ?_ hτ y
      rintro _ ⟨_, ⟨τ₁, hτ₁, rfl⟩, _, ⟨τ₂, hτ₂, rfl⟩, rfl⟩ ι _ _ U Y' hY' hU hYU m z hz
      have hzero : (injectiveCokernelSequence F).f ≫ (injectiveCokernelSequence F).g = 0 :=
        (injectiveCokernelSequence F).zero
      -- first lift `τ₂ z` to the injective sheaf, then correct the lift with `τ₁`
      obtain ⟨c, hc⟩ := exists_cechOn_map_f_eq (injectiveCokernelSequence F).g U Y' (m + 1)
        (((cechOn U Y').map (End.asHom τ₂).τ₃).f (m + 1) z) fun a ↦ by
          obtain ⟨t, ht⟩ := exists_app_eq_of_killsCocycles hcpt hbasis τ₂
            (fun ι _ _ U Y hY hU hYU ↦ hΦ _ hτ₂ U Y hY hU hYU 0)
            (by
              simpa [CompleteLattice.prod_eq_inf] using
                prod_pi_mem_of_inf_mem hinf hU hY' (m + 1) a)
            (Pi.π (fun a : Fin (m + 2) → ι ↦ (injectiveCokernelSequence F).X₃.obj.obj
              (op (Y' ⨯ ∏ᶜ fun j ↦ U (a j)))) a z)
          exact ⟨t, ht.trans (cechπ_map_apply U (Functor.whiskerLeft (prod.functor.obj Y').op
            (End.asHom τ₂).τ₃.hom) (m + 1) a z).symm⟩
      obtain ⟨w, hdw, hw⟩ := exists_cocycle_of_killsCocycles
        ((cechOn U Y').map (injectiveCokernelSequence F).f)
        ((cechOn U Y').map (injectiveCokernelSequence F).g)
        ((cechOn U Y').map (End.asHom τ₁).τ₁) ((cechOn U Y').map (End.asHom τ₁).τ₂)
        ((cechOn U Y').map (End.asHom τ₁).τ₃)
        (by rw [← Functor.map_comp, hzero, cechOn_map_zero])
        (by rw [← Functor.map_comp, ← Functor.map_comp, (End.asHom τ₁).comm₁₂])
        (by rw [← Functor.map_comp, ← Functor.map_comp, (End.asHom τ₁).comm₂₃]) (m + 1)
        (cechOn_injectiveCokernelSequence F U Y' (m + 3)).1
        (cechOn_injectiveCokernelSequence F U Y' (m + 2)).2
        (hΦ _ hτ₁ U Y' hY' hU hYU (m + 1)) c (by
          rw [← ConcreteCategory.comp_apply (HomologicalComplex.d _ _ _),
            ← HomologicalComplex.Hom.comm, ConcreteCategory.comp_apply, hc,
            ← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm,
            ConcreteCategory.comp_apply, hz, map_zero])
      have : TopCat.Presheaf.IsFlasque (TopCat.Sheaf.presheaf (Injective.under F)) :=
        isFlasque_of_injective (Injective.under F)
      have hI : ((cechOn U Y').obj (Injective.under F)).ExactAt (m + 1) :=
        (quasiIsoAt_iff_exactAt (cechAugmentation U isTerminalTop
          ((prod.functor.obj Y').op ⋙ (Injective.under F).obj)) (m + 1)
          (HomologicalComplex.exactAt_single_obj _ _ _ _ (by simp))).1
          ((TopCat.Sheaf.quasiIso_cechAugmentation_prod_of_isFlasque
            (Injective.under F) U Y' hYU).quasiIsoAt _)
      rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp),
        ShortComplex.ab_exact_iff] at hI
      obtain ⟨v, hv⟩ := hI w hdw
      refine ⟨((cechOn U Y').map (injectiveCokernelSequence F).g).f m v, ?_⟩
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm, ConcreteCategory.comp_apply]
      refine (congrArg _ hv).trans (hw.trans ?_)
      rw [hc, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]
      rfl
    rw [Ext.comp_assoc_of_third_deg_zero, hE.extClass_naturality hE (End.asHom τ),
      ← Ext.comp_assoc_of_second_deg_zero, hy, Ext.zero_comp]

include hinf hcpt hbasis in
/-- Let `B` be a set of quasi-compact opens which is closed under binary intersections and is a
basis inside each of its members, and `Φ` a set of endomorphisms of an abelian sheaf `F`. If each
element of `Φ` is zero on the positive degree Čech cohomology of the finite covers of members of `B`
by members of `B`, then each product of `2 ^ n` elements of `Φ` is zero on `Hⁿ⁺¹(Y, F)` for `Y` in
`B`. -/
theorem cohomologyPresheafFunctor_map_app_eq_zero_of_mem_pow
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (Φ : Set (End F))
    (hΦ : ∀ φ ∈ Φ, ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X),
      Y ∈ B → (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i → ∀ m, HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map (Functor.whiskerLeft (prod.functor.obj Y).op (End.asHom φ).hom))
        (m + 1) = 0)
    {Y : Opens X} (hY : Y ∈ B) (n : ℕ) {φ : End F} (hφ : φ ∈ Φ ^ 2 ^ n) :
    ((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) (n + 1)).map
      (End.asHom φ)).app (op Y) = 0 := by
  ext x
  exact comp_mk₀_eq_zero_of_mem_pow hinf hcpt hbasis hY n Φ
    (fun ψ hψ ι _ _ U Y' hY' hU hYU m ↦
      killsCocycles_of_homologyMap_eq_zero _ m (hΦ ψ hψ U Y' hY' hU hYU m)) hφ x

include hinf hcpt hbasis in
/-- **Almost Cartan criterion.** Let a commutative ring `V` act on an abelian sheaf `F`, and let `I`
be an idempotent ideal of `V`. With `B` as in Cartan's criterion, if `I` annihilates the positive
degree Čech cohomology of the finite covers of members of `B` by members of `B`, then `I`
annihilates `Hⁿ⁺¹(Y, F)` for every `Y` in `B`. -/
theorem cohomologyPresheafFunctor_map_app_eq_zero_of_isIdempotentElem {V : Type*} [CommRing V]
    {I : Ideal V} (hI : IsIdempotentElem I)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (ρ : V →+* End F)
    (hρ : ∀ a ∈ I, ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X),
      Y ∈ B → (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i → ∀ m, HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map
          (Functor.whiskerLeft (prod.functor.obj Y).op (End.asHom (ρ a)).hom))
        (m + 1) = 0)
    {Y : Opens X} (hY : Y ∈ B) (n : ℕ) {a : V} (ha : a ∈ I) :
    ((Sheaf.cohomologyPresheafFunctor (Opens.grothendieckTopology X) (n + 1)).map
      (End.asHom (ρ a))).app
      (op Y) = 0 := by
  have hΦ : ∀ φ ∈ ρ '' (I : Set V), ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X)
      (Y : Opens X), Y ∈ B → (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i →
        ∀ m, KillsCocycles ((cechOn U Y).map (End.asHom φ)) m := by
    rintro _ ⟨b, hb, rfl⟩ ι _ _ U Y' hY' hU hYU m
    exact killsCocycles_of_homologyMap_eq_zero _ m (hρ b hb U Y' hY' hU hYU m)
  have hpow : I ^ 2 ^ n = I := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n two_ne_zero)
    rw [hk]
    exact hI.pow_succ_eq k
  have ha' : a ∈ Submodule.span V ((I : Set V) ^ 2 ^ n) := by
    rwa [← Submodule.span_pow, Submodule.span_eq, hpow]
  have key : ∀ x : Ext ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj Y) F (n + 1),
      x.comp (Ext.mk₀ (End.asHom (ρ a))) (add_zero _) = 0 := by
    clear ha
    induction ha' using Submodule.span_induction with
    | mem b hb =>
      exact comp_mk₀_eq_zero_of_mem_pow hinf hcpt hbasis hY n _ hΦ
        (Set.image_pow ρ (I : Set V) _ ▸ Set.mem_image_of_mem ρ hb)
    | zero =>
      intro x
      rw [map_zero]
      change x.comp (Ext.mk₀ (0 : F ⟶ F)) (add_zero _) = 0
      rw [Ext.mk₀_zero, Ext.comp_zero]
    | add b c _ _ hb hc =>
      intro x
      rw [map_add]
      change x.comp (Ext.mk₀ (End.asHom (ρ b) + End.asHom (ρ c))) (add_zero _) = 0
      rw [Ext.mk₀_add, Ext.comp_add, hb, hc, add_zero]
    | smul r b _ hb =>
      intro x
      have h : End.asHom (ρ (r • b)) = End.asHom (ρ r) ≫ End.asHom (ρ b) := by
        rw [smul_eq_mul, mul_comm, map_mul]
        rfl
      rw [h, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hb]
  ext x
  exact key x

include hinf hcpt hbasis in
/-- **Cartan's criterion.** Let `B` be a set of quasi-compact opens of `X` which is closed under
binary intersections and contains, inside each of its members, a basis of the topology of that
member. A sheaf of abelian groups which is Čech acyclic for the finite covers of members of `B` by
members of `B` has no cohomology in positive degrees on the members of `B`. -/
theorem subsingleton_H'_succ_of_isCechAcyclicOn (hF : IsCechAcyclicOn B F) {Y : Opens X}
    (hY : Y ∈ B) (n : ℕ) : Subsingleton (F.H' (n + 1) Y) := by
  have hΦ : ∀ φ ∈ ({1} : Set (End F)), ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X)
      (Y : Opens X), Y ∈ B → (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i → ∀ m, HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map (Functor.whiskerLeft (prod.functor.obj Y).op (End.asHom φ).hom))
        (m + 1) = 0 := by
    intro φ _ ι _ _ U Y' hY' hU hYU m
    have := hF U Y' hY' hU hYU
    have hex := (quasiIsoAt_iff_exactAt (cechAugmentation U isTerminalTop
      ((prod.functor.obj Y').op ⋙ F.obj)) (m + 1)
      (HomologicalComplex.exactAt_single_obj _ _ _ _ (by simp))).1 inferInstance
    exact hex.isZero_homology.eq_of_src _ _
  have h := cohomologyPresheafFunctor_map_app_eq_zero_of_mem_pow hinf hcpt hbasis _ hΦ hY n
    (φ := (1 : End F)) (by rw [Set.singleton_pow, one_pow]; rfl)
  rw [show End.asHom (1 : End F) = 𝟙 F from rfl] at h
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app] at h
  exact AddCommGrpCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).2 h)

end

end TauCeti.Topology
