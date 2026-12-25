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
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Sites.EpiMono
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic
import TauCeti.Algebra.Homology.ShortComplex.Injective
import TauCeti.Topology.Sheaves.Exact
import TauCeti.Topology.Sheaves.Flasque.Basic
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
action of a commutative ring on `F`: if an idempotent ideal `𝔞` of the ring, such as the ideal of
almost mathematics, annihilates the positive degree Čech classes of these covers, then `𝔞`
annihilates `Hⁿ⁺¹(Y, F)` for all `n` and all `Y ∈ B`. Cartan's criterion is the case `Φ = {1}`.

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

/- The degree-`m` term of `(cechOn U Y).obj G` is by definition the product of the sections of `G`,
so the elementwise coordinate lemmas of the Čech complex apply to it. -/

/-- A Čech cochain lifts along a morphism of sheaves if all its components lift. -/
private lemma exists_cechOn_map_f_eq {G H : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (f : G ⟶ H) {ι : Type u} (U : ι → Opens X) (Y : Opens X) (m : ℕ)
    (y : ((cechOn U Y).obj H).X m)
    (hy : ∀ a : Fin (m + 1) → ι, ∃ t : G.obj.obj (op (Y ⨯ ∏ᶜ fun j ↦ U (a j))),
      f.hom.app _ t = Pi.π (fun a : Fin (m + 1) → ι ↦
        H.obj.obj (op (Y ⨯ ∏ᶜ fun j ↦ U (a j)))) a
          ((cechXIso U ((prod.functor.obj Y).op ⋙ H.obj) m).hom y)) :
    ∃ c : ((cechOn U Y).obj G).X m, ((cechOn U Y).map f).f m c = y :=
  exists_cechComplexFunctor_map_f_eq U _ (Functor.whiskerLeft (prod.functor.obj Y).op f.hom) m y hy

/-- Exactness of the Čech complexes of `0 ⟶ F ⟶ I ⟶ Q`, for the chosen injective `I`. -/
private lemma cechOn_injectiveCokernelSequence
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) {ι : Type u} (U : ι → Opens X)
    (Y : Opens X) (m : ℕ) :
    Function.Injective (((cechOn U Y).map (injectiveCokernelSequence F).f).f m) ∧
      ∀ x, ((cechOn U Y).map (injectiveCokernelSequence F).g).f m x = 0 →
        ∃ z, ((cechOn U Y).map (injectiveCokernelSequence F).f).f m z = x := by
  let E := cechOn U Y ⋙ HomologicalComplex.eval AddCommGrpCat.{u} (ComplexShape.up ℕ) m
  have hE := injectiveCokernelSequence_shortExact F
  have := hE.mono_f
  have hex := hE.exact.map_of_mono_of_preservesKernel E hE.mono_f inferInstance
  exact ⟨(AddCommGrpCat.mono_iff_injective _).1
      (inferInstanceAs (Mono (E.map (injectiveCokernelSequence F).f))),
    fun x hx ↦ (ShortComplex.ab_exact_iff _).1 hex x hx⟩

/-- An endomorphism of `F` extends to an endomorphism of `0 ⟶ F ⟶ I ⟶ Q ⟶ 0`. -/
private lemma exists_end_injectiveCokernelSequence
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (φ : End F) :
    ∃ τ : End (injectiveCokernelSequence F), (End.asHom τ).τ₁ = End.asHom φ := by
  have : Injective (injectiveCokernelSequence F).X₂ := by dsimp; infer_instance
  have hE := injectiveCokernelSequence_shortExact F
  exact ⟨End.of (X := injectiveCokernelSequence F) (hE.homOfInjective (End.asHom φ)),
    hE.homOfInjective_τ₁ _⟩

/-- Let `τ` be an endomorphism of `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` whose component on `F` vanishes on the Čech
cohomology of degree `m + 1`. If `c` is a cochain of `I` of degree `m` whose image in `Q` is a
cocycle, then the image of `c` in `Q`, after applying `τ`, is the image of a cocycle of `I`. -/
private lemma exists_cechOn_d_eq_zero {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (τ : End (injectiveCokernelSequence F)) {ι : Type u} (U : ι → Opens X) (Y : Opens X) (m : ℕ)
    (hτ : HomologicalComplex.homologyMap ((cechOn U Y).map (End.asHom τ).τ₁) (m + 1) = 0)
    (c : ((cechOn U Y).obj (injectiveCokernelSequence F).X₂).X m)
    (hc : ((cechOn U Y).obj (injectiveCokernelSequence F).X₃).d m (m + 1)
      (((cechOn U Y).map (injectiveCokernelSequence F).g).f m c) = 0) :
    ∃ w : ((cechOn U Y).obj (injectiveCokernelSequence F).X₂).X m,
      ((cechOn U Y).obj (injectiveCokernelSequence F).X₂).d m (m + 1) w = 0 ∧
        ((cechOn U Y).map (injectiveCokernelSequence F).g).f m w =
          ((cechOn U Y).map (End.asHom τ).τ₃).f m
            (((cechOn U Y).map (injectiveCokernelSequence F).g).f m c) := by
  have hzero : (injectiveCokernelSequence F).f ≫ (injectiveCokernelSequence F).g = 0 :=
    (injectiveCokernelSequence F).zero
  exact HomologicalComplex.addCommGrpCat_exists_d_eq_zero_and_f_eq
    ((cechOn U Y).map (injectiveCokernelSequence F).f)
    ((cechOn U Y).map (injectiveCokernelSequence F).g)
    ((cechOn U Y).map (End.asHom τ).τ₁) ((cechOn U Y).map (End.asHom τ).τ₂)
    ((cechOn U Y).map (End.asHom τ).τ₃)
    (by rw [← Functor.map_comp, hzero, Functor.map_zero])
    (by rw [← Functor.map_comp, ← Functor.map_comp, (End.asHom τ).comm₁₂])
    (by rw [← Functor.map_comp, ← Functor.map_comp, (End.asHom τ).comm₂₃])
    (cechOn_injectiveCokernelSequence F U Y (m + 2)).1
    (cechOn_injectiveCokernelSequence F U Y (m + 1)).2
    ((HomologicalComplex.addCommGrpCat_homologyMap_eq_zero_iff _ _ _ (by simp) (by simp)).1 hτ)
    c hc

/-- A degree-zero cocycle of an injective sheaf on a finite cover of `Y` comes from a section over
`Y`. -/
private lemma exists_cechAugmentation₀_eq_of_d_eq_zero
    (G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) [Injective G] {ι : Type u}
    [Finite ι] (U : ι → Opens X) (Y : Opens X) (hYU : Y ≤ ⨆ i, U i)
    (w : ((cechOn U Y).obj G).X 0) (hw : ((cechOn U Y).obj G).d 0 1 w = 0) :
    ∃ t : ((prod.functor.obj Y).op ⋙ G.obj).obj (op ⊤),
      cechAugmentation₀ U isTerminalTop ((prod.functor.obj Y).op ⋙ G.obj) t = w := by
  have hexact := ShortComplex.exact_of_f_is_kernel (ShortComplex.mk _ _
      (cechAugmentation₀_comp_d U isTerminalTop ((prod.functor.obj Y).op ⋙ G.obj)))
    (Classical.choice ((quasiIsoAt_cechAugmentation_zero_iff_isLimit U isTerminalTop _).1 (by
      have : TopCat.Presheaf.IsFlasque (TopCat.Sheaf.presheaf G) := isFlasque_of_injective G
      exact (TopCat.Sheaf.quasiIso_cechAugmentation_prod_of_isFlasque G U Y hYU).quasiIsoAt 0)))
  exact (ShortComplex.ab_exact_iff _).1 hexact w hw

/-- Let `τ` be an endomorphism of `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` whose component on `F` vanishes on the first
Čech cohomology of a finite cover `U` of `Y`. If a section `s` of `Q` over `Y` lifts to `I` on each
member of the cover, then `τ s` lifts to `I` over `Y`. -/
private lemma exists_app_eq_of_cover {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (τ : End (injectiveCokernelSequence F)) {ι : Type u} [Finite ι]
    (U : ι → Opens X) (Y : Opens X) (hUY : ∀ i, U i ≤ Y) (hYU : Y ≤ ⨆ i, U i)
    (hτ : HomologicalComplex.homologyMap ((cechOn U Y).map (End.asHom τ).τ₁) 1 = 0)
    (s : (cokernel (Injective.ι F)).obj.obj (op Y))
    (t : ∀ i, (Injective.under F).obj.obj (op (U i)))
    (ht : ∀ i, (cokernel.π (Injective.ι F)).hom.app (op (U i)) (t i) =
      (cokernel (Injective.ι F)).obj.map (homOfLE (hUY i)).op s) :
    ∃ t' : (Injective.under F).obj.obj (op Y),
      (cokernel.π (Injective.ι F)).hom.app (op Y) t' = (End.asHom τ).τ₃.hom.app (op Y) s := by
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
    refine ⟨(Injective.under F).obj.map r.op (t (a 0)), ?_⟩
    refine Eq.trans ?_ (cechAugmentation₀_comp_π_apply U isTerminalTop
      ((prod.functor.obj Y).op ⋙ (cokernel (Injective.ι F)).obj) a s').symm
    dsimp only [s']
    rw [NatTrans.naturality_apply, ht]
    dsimp
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp]
    exact ConcreteCategory.congr_hom (congrArg (cokernel (Injective.ι F)).obj.map
      (Subsingleton.elim _ _)) s
  obtain ⟨w, hdw, hw⟩ := exists_cechOn_d_eq_zero τ U Y 0 hτ c₀ ((congrArg _ hc₀).trans hdy)
  obtain ⟨t', ht'⟩ := exists_cechAugmentation₀_eq_of_d_eq_zero (Injective.under F) U Y hYU w hdw
  refine ⟨(Injective.under F).obj.map (prod.lift (𝟙 Y) (isTerminalTop.from Y)).op t', ?_⟩
  refine TopCat.Sheaf.eq_of_locally_eq' (cokernel (Injective.ι F)) U Y (fun i ↦ homOfLE (hUY i))
    hYU _ _ fun i ↦ ?_
  -- compare the components of index `i` of the two cochains
  have h := congrArg (fun z ↦ Pi.π (fun a : Fin 1 → ι ↦ (cokernel (Injective.ι F)).obj.obj
    (op (Y ⨯ ∏ᶜ fun j ↦ U (a j)))) (fun _ ↦ i)
      ((cechXIso U ((prod.functor.obj Y).op ⋙ (cokernel (Injective.ι F)).obj) 0).hom z))
    (hw.trans (congrArg _ hc₀))
  dsimp only [y] at h
  have h' := (cechComplexFunctor_map_f_π_apply U _ (Functor.whiskerLeft (prod.functor.obj Y).op
    (cokernel.π (Injective.ι F)).hom) 0 (fun _ ↦ i) w).symm.trans (h.trans
      (cechComplexFunctor_map_f_π_apply U _
        (Functor.whiskerLeft (prod.functor.obj Y).op (End.asHom τ).τ₃.hom) 0 (fun _ ↦ i) y))
  dsimp only [y] at h'
  rw [← ht'] at h'
  -- `erw`: the presheaf is `Y`-restricted by composition, which the lemma sees only up to unfolding
  erw [cechAugmentation₀_comp_π_apply, cechAugmentation₀_comp_π_apply] at h'
  replace h := h'
  clear h'
  dsimp [s'] at h
  let e : U i ⟶ Y ⨯ ∏ᶜ fun _ : Fin 1 ↦ U i := prod.lift (homOfLE (hUY i)) (Pi.lift fun _ ↦ 𝟙 _)
  have h' := congrArg ((cokernel (Injective.ι F)).obj.map e.op) h
  simp only [NatTrans.naturality_apply, ← Functor.map_comp_apply, ← op_comp] at h' ⊢
  convert h' using 4

include hcpt hbasis in
/-- Let `τ` be an endomorphism of `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` whose component on `F` vanishes on the first
Čech cohomology of the finite covers of members of `B` by members of `B`. Then for every section `s`
of `Q` over a member of `B`, the section `τ s` lifts to `I`. -/
private lemma exists_app_eq_of_homologyMap_eq_zero
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (τ : End (injectiveCokernelSequence F))
    (hτ : ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X), Y ∈ B →
      (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i →
        HomologicalComplex.homologyMap ((cechOn U Y).map (End.asHom τ).τ₁) 1 = 0)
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
  exact exists_app_eq_of_cover τ U Y (fun x ↦ hVY x) hYU (hτ U Y hY (fun x ↦ hVB x) hYU) s
    (fun x ↦ t x) fun x ↦ ht x

include hinf hcpt hbasis in
/-- Let `τ₁` and `τ₂` be endomorphisms of `0 ⟶ F ⟶ I ⟶ Q ⟶ 0`, where the component of `τ₂` on `F`
vanishes on the first Čech cohomology of the covers by members of `B`, and that of `τ₁` on the
degree `m + 2` Čech cohomology of the cover `U`. Then the composite of the components on `Q`
vanishes on the degree `m + 1` Čech cohomology of `U`. -/
private lemma homologyMap_cechOn_comp_eq_zero
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (τ₁ τ₂ : End (injectiveCokernelSequence F))
    (hτ₂ : ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X), Y ∈ B →
      (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i →
        HomologicalComplex.homologyMap ((cechOn U Y).map (End.asHom τ₂).τ₁) 1 = 0)
    {ι : Type u} [Finite ι] (U : ι → Opens X) (Y : Opens X) (hY : Y ∈ B)
    (hU : ∀ i, U i ∈ B) (hYU : Y ≤ ⨆ i, U i) (m : ℕ)
    (hτ₁ : HomologicalComplex.homologyMap ((cechOn U Y).map (End.asHom τ₁).τ₁) (m + 2) = 0) :
    HomologicalComplex.homologyMap
      ((cechOn U Y).map ((End.asHom τ₂).τ₃ ≫ (End.asHom τ₁).τ₃)) (m + 1) = 0 := by
  refine (HomologicalComplex.addCommGrpCat_homologyMap_eq_zero_iff _ _ _ (k := m) (m := m + 2)
    (by simp) (by simp)).2 fun z hz ↦ ?_
  -- first lift `τ₂ z` to the injective sheaf, then correct the lift with `τ₁`
  obtain ⟨c, hc⟩ := exists_cechOn_map_f_eq (injectiveCokernelSequence F).g U Y (m + 1)
    (((cechOn U Y).map (End.asHom τ₂).τ₃).f (m + 1) z) fun a ↦ by
      obtain ⟨t, ht⟩ := exists_app_eq_of_homologyMap_eq_zero hcpt hbasis τ₂ hτ₂
        (by simpa [CompleteLattice.prod_eq_inf] using prod_pi_mem_of_inf_mem hinf hU hY (m + 1) a)
        (Pi.π (fun a : Fin (m + 2) → ι ↦ (injectiveCokernelSequence F).X₃.obj.obj
          (op (Y ⨯ ∏ᶜ fun j ↦ U (a j)))) a
            ((cechXIso U ((prod.functor.obj Y).op ⋙ (injectiveCokernelSequence F).X₃.obj)
              (m + 1)).hom z))
      exact ⟨t, ht.trans (cechComplexFunctor_map_f_π_apply U _ (Functor.whiskerLeft
        (prod.functor.obj Y).op (End.asHom τ₂).τ₃.hom) (m + 1) a z).symm⟩
  obtain ⟨w, hdw, hw⟩ := exists_cechOn_d_eq_zero τ₁ U Y (m + 1) hτ₁ c (by
    rw [hc, ← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm,
      ConcreteCategory.comp_apply, hz, map_zero])
  have : TopCat.Presheaf.IsFlasque (TopCat.Sheaf.presheaf (Injective.under F)) :=
    isFlasque_of_injective (Injective.under F)
  have hI : ((cechOn U Y).obj (Injective.under F)).ExactAt (m + 1) :=
    ((quasiIso_cechAugmentation_iff U isTerminalTop _).1
      (TopCat.Sheaf.quasiIso_cechAugmentation_prod_of_isFlasque (Injective.under F) U Y hYU)).2 m
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 2) (by simp) (by simp),
    ShortComplex.ab_exact_iff] at hI
  obtain ⟨v, hv⟩ := hI w hdw
  refine ⟨((cechOn U Y).map (injectiveCokernelSequence F).g).f m v, ?_⟩
  rw [← ConcreteCategory.comp_apply, HomologicalComplex.Hom.comm, ConcreteCategory.comp_apply]
  refine (congrArg _ hv).trans (hw.trans ?_)
  rw [hc, ← ConcreteCategory.comp_apply, ← HomologicalComplex.comp_f, ← Functor.map_comp]

/-- The endomorphisms of `Q` induced by those endomorphisms of `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` whose component
on `F` lies in `Φ`. -/
private def inducedOnCokernel {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (Φ : Set (End F)) : Set (End (injectiveCokernelSequence F).X₃) :=
  {η | ∃ τ : End (injectiveCokernelSequence F), (End.of (X := F) (End.asHom τ).τ₁) ∈ Φ ∧
    (End.of (X := (injectiveCokernelSequence F).X₃) (End.asHom τ).τ₃) = η}

/-- A product of `k` elements of `Φ` extends to an endomorphism of `0 ⟶ F ⟶ I ⟶ Q ⟶ 0` which
induces on `Q` a product of `k` endomorphisms induced by `Φ`. -/
private lemma exists_end_mem_pow {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}}
    (Φ : Set (End F)) (k : ℕ) : ∀ ψ ∈ Φ ^ k,
      ∃ τ : End (injectiveCokernelSequence F), (End.asHom τ).τ₁ = End.asHom ψ ∧
        (End.of (X := (injectiveCokernelSequence F).X₃) (End.asHom τ).τ₃) ∈
          inducedOnCokernel Φ ^ k := by
  induction k with
  | zero =>
    intro ψ hψ
    rw [pow_zero, Set.mem_one] at hψ
    subst hψ
    refine ⟨1, rfl, ?_⟩
    rw [pow_zero, Set.mem_one]
    rfl
  | succ k ih =>
    intro ψ hψ
    rw [pow_succ] at hψ
    obtain ⟨α, hα, β, hβ, rfl⟩ := Set.mem_mul.1 hψ
    obtain ⟨τ, hτ, hτS⟩ := ih α hα
    obtain ⟨σ, hσ⟩ := exists_end_injectiveCokernelSequence β
    have hσS : End.of (X := (injectiveCokernelSequence F).X₃) (End.asHom σ).τ₃ ∈
        inducedOnCokernel Φ :=
      ⟨σ, by rwa [show End.of (X := F) (End.asHom σ).τ₁ = β from End.ext hσ], rfl⟩
    refine ⟨τ * σ, ?_, ?_⟩
    · rw [End.mul_asHom, ShortComplex.comp_τ₁, hτ, hσ, End.mul_asHom]
    · rw [pow_succ]
      exact Set.mul_mem_mul hτS hσS

include hinf hcpt hbasis in
/-- The bound, for cohomology written as `Ext` groups and Čech classes written with cocycles. -/
private lemma comp_mk₀_eq_zero_of_mem_pow {Y : Opens X} (hY : Y ∈ B) (n : ℕ)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}} (Φ : Set (End F))
    (hΦ : ∀ φ ∈ Φ, ∀ ⦃ι : Type u⦄ [Finite ι] [Nonempty ι] (U : ι → Opens X) (Y : Opens X),
      Y ∈ B → (∀ i, U i ∈ B) → Y ≤ ⨆ i, U i → ∀ m,
        HomologicalComplex.homologyMap ((cechOn U Y).map (End.asHom φ)) (m + 1) = 0)
    {φ : End F} (hφ : φ ∈ Φ ^ 2 ^ n)
    (x : Ext ((freeYonedaSheafFunctor (Opens.grothendieckTopology X)).obj Y) F (n + 1)) :
    x.comp (Ext.mk₀ (End.asHom φ)) (add_zero _) = 0 := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero, pow_one] at hφ
    have hE := injectiveCokernelSequence_shortExact F
    have : Injective (injectiveCokernelSequence F).X₂ := by dsimp; infer_instance
    obtain ⟨τ, hτ⟩ := exists_end_injectiveCokernelSequence φ
    obtain rfl : φ = End.of (X := F) (End.asHom τ).τ₁ := End.ext hτ.symm
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hE x (Ext.eq_zero_of_injective _) rfl
    obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
    obtain ⟨t, ht⟩ := exists_app_eq_of_homologyMap_eq_zero hcpt hbasis τ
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
    obtain ⟨τ, hτ₁, hτ⟩ := exists_end_mem_pow Φ _ φ hφ
    obtain rfl : φ = End.of (X := F) (End.asHom τ).τ₁ := End.ext hτ₁.symm
    rw [pow_succ', pow_mul, sq] at hτ
    have : Injective (injectiveCokernelSequence F).X₂ := by dsimp; infer_instance
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ hE x (Ext.eq_zero_of_injective _) rfl
    have hy : y.comp (Ext.mk₀ (End.asHom τ).τ₃) (add_zero _) = 0 := by
      refine ih (inducedOnCokernel Φ * inducedOnCokernel Φ) ?_ hτ y
      rintro _ ⟨_, ⟨τ₁, hτ₁, rfl⟩, _, ⟨τ₂, hτ₂, rfl⟩, rfl⟩ ι _ _ U Y' hY' hU hYU m
      exact homologyMap_cechOn_comp_eq_zero hinf hcpt hbasis τ₁ τ₂
        (fun ι _ _ U Y hY hU hYU ↦ hΦ _ hτ₂ U Y hY hU hYU 0) U Y' hY' hU hYU m
        (hΦ _ hτ₁ U Y' hY' hU hYU (m + 1))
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
  exact comp_mk₀_eq_zero_of_mem_pow hinf hcpt hbasis hY n Φ hΦ hφ x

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
        ∀ m, HomologicalComplex.homologyMap ((cechOn U Y).map (End.asHom φ)) (m + 1) = 0 := by
    rintro _ ⟨b, hb, rfl⟩ ι _ _ U Y' hY' hU hYU m
    exact hρ b hb U Y' hY' hU hYU m
  have hpow : I ^ 2 ^ n = I := hI.pow_eq (pow_ne_zero n two_ne_zero)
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
      rw [End.zero_asHom, Ext.mk₀_zero, Ext.comp_zero]
    | add b c _ _ hb hc =>
      intro x
      rw [map_add]
      rw [End.add_asHom, Ext.mk₀_add, Ext.comp_add, hb, hc, add_zero]
    | smul r b _ hb =>
      intro x
      have h : End.asHom (ρ (r • b)) = End.asHom (ρ r) ≫ End.asHom (ρ b) := by
        rw [smul_eq_mul, mul_comm, map_mul, End.mul_asHom]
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
    exact (((quasiIso_cechAugmentation_iff U isTerminalTop _).1
      (hF U Y' hY' hU hYU)).2 m).isZero_homology.eq_of_src _ _
  have h := cohomologyPresheafFunctor_map_app_eq_zero_of_mem_pow hinf hcpt hbasis _ hΦ hY n
    (φ := (1 : End F)) (by rw [Set.singleton_pow, one_pow]; rfl)
  rw [End.one_asHom] at h
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app] at h
  exact AddCommGrpCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).2 h)

end

end TauCeti.Topology
