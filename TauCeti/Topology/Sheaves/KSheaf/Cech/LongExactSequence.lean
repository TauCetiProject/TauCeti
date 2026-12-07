/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import TauCeti.Topology.Sheaves.KSheaf.Cech.Stalk
import TauCeti.Topology.Sheaves.KSheaf.Kernel

/-!
# The long exact sequence of compact-cover Čech cohomology for stalkwise exact sequences

Let `0 ⟶ F ⟶ G ⟶ H ⟶ 0` be a sequence of K-presheaves of modules on a compact Hausdorff space,
whose values are colimits over compact neighbourhoods (the third K-sheaf axiom), and which is
short exact on every stalk `F({x}) ⟶ G({x}) ⟶ H({x})` and at the empty set. It need not be
exact on the other compact sets. Pardon's Lemma A.4.20 says that it still induces a long exact
sequence of compact-cover Čech cohomology
`⋯ ⟶ Hⁿ(F) ⟶ Hⁿ(G) ⟶ Hⁿ(H) ⟶ Hⁿ⁺¹(F) ⟶ Hⁿ⁺¹(G) ⟶ ⋯`.

The sequence `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0` of the right map `g : G ⟶ H` is short exact on every
compact set, so it has the long exact sequence of
`TauCeti.CategoryTheory.cechCohomologyδ`. The comparison maps `F ⟶ ker g` and
`coim g ≅ im g ⟶ H` are isomorphisms on stalks and at `∅`, so they induce isomorphisms on Čech
cohomology (`TopCat.KPresheaf.isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton`
for the first, and the vanishing of the Čech cohomology of `coker g` for the second). The connecting
map `TopCat.KPresheaf.compactCoverCechCohomologyδ` is transported along these isomorphisms.

The vanishing at `∅` cannot be dropped: the Čech complexes of a cover by two disjoint compact sets
see the values on their empty intersection.

## Main definitions

* `TopCat.KPresheaf.compactCoverCechCohomologyδ`: the connecting map `Hⁿ(H) ⟶ Hⁿ⁺¹(F)`.

## Main results

* `TopCat.KPresheaf.map_comp_compactCoverCechCohomologyδ_comp_map`: the connecting map is that of
  `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`, up to the isomorphisms induced by `coim g ⟶ H` and `F ⟶ ker g`.
* `TopCat.KPresheaf.compactCoverCechCohomology_exact₁`,
  `TopCat.KPresheaf.compactCoverCechCohomology_exact₂` and
  `TopCat.KPresheaf.compactCoverCechCohomology_exact₃`: exactness of the long exact sequence at
  `F`, `G` and `H` (Pardon, Lemma A.4.20).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A.4,
  Lemma A.4.20.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.CategoryTheory TauCeti.Topology

universe u

namespace TopCat.KPresheaf

variable {X : TopCat.{u}} [CompactSpace X] [T2Space X] {R : Type u} [Ring R]
  {S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)}
  (h₁ : ∀ K : Compacts X, Nonempty (IsColimit (S.X₁.coconeOfCompacts K)))
  (h₂ : ∀ K : Compacts X, Nonempty (IsColimit (S.X₂.coconeOfCompacts K)))
  (h₃ : ∀ K : Compacts X, Nonempty (IsColimit (S.X₃.coconeOfCompacts K)))
  (hbot : (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op ⊥))).ShortExact)
  (hstalk : ∀ x : X, (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op {x}))).ShortExact)

/-- The sequence `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0` of the right map `g` of `S`, which is short exact
on every compact set. -/
private abbrev kernelCoimage (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) :
    ShortComplex (KPresheaf (ModuleCat.{u} R) X) :=
  ShortComplex.mk (kernel.ι S.g) (Abelian.coimage.π S.g) (by simp)

omit [CompactSpace X] [T2Space X] in
private lemma shortExact_kernelCoimage (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) :
    (kernelCoimage S).ShortExact :=
  { exact := ShortComplex.exact_cokernel (kernel.ι S.g) }

/-- The map from the coimage of the right map `g` of `S` to its target. -/
private abbrev coimageToTarget (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) :
    Abelian.coimage S.g ⟶ S.X₃ :=
  Abelian.coimageImageComparison S.g ≫ Abelian.image.ι S.g

omit [CompactSpace X] [T2Space X] in
private lemma coimage_π_comp_coimageToTarget (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) :
    Abelian.coimage.π S.g ≫ coimageToTarget S = S.g :=
  Abelian.coimage_image_factorisation S.g

omit [CompactSpace X] [T2Space X] in
/-- At a compact set where `S` is short exact, `S.X₁ ⟶ ker g` is an isomorphism. -/
private lemma isIso_kernelLift_app {L : Compacts X}
    (hL : (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op L))).ShortExact) :
    IsIso ((kernel.lift S.g S.f S.zero).app (op L)) := by
  have hfac : (kernel.lift S.g S.f S.zero).app (op L) ≫ (kernel.ι S.g).app (op L) =
      S.f.app (op L) := by
    rw [← NatTrans.comp_app, kernel.lift_ι]
  have : Mono (S.f.app (op L)) := hL.mono_f
  have : Mono ((kernel.lift S.g S.f S.zero).app (op L)) := mono_of_mono_fac hfac
  -- compare `0 ⟶ F(L) ⟶ G(L) ⟶ H(L)` with `0 ⟶ (ker g)(L) ⟶ G(L) ⟶ H(L)`
  let φ : S.map ((evaluation _ (ModuleCat.{u} R)).obj (op L)) ⟶
      (ShortComplex.kernelSequence S.g).map ((evaluation _ (ModuleCat.{u} R)).obj (op L)) :=
    { τ₁ := (kernel.lift S.g S.f S.zero).app (op L)
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := hfac.trans (Category.comp_id _).symm }
  have : Mono ((kernel.ι S.g).app (op L)) :=
    ((evaluation _ (ModuleCat.{u} R)).obj (op L)).map_mono (kernel.ι S.g)
  have : Epi ((kernel.lift S.g S.f S.zero).app (op L)) :=
    ShortComplex.epi_of_mono_of_epi_of_mono φ hL.exact
      (inferInstanceAs (Mono ((kernel.ι S.g).app (op L)))) (inferInstanceAs (Epi (𝟙 _)))
      (inferInstanceAs (Mono (𝟙 _)))
  exact isIso_of_mono_of_epi ((kernel.lift S.g S.f S.zero).app (op L))

omit [CompactSpace X] [T2Space X] in
/-- At a compact set where `S` is short exact, the cokernel of `g` vanishes. -/
private lemma isZero_cokernel_obj {L : Compacts X}
    (hL : (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op L))).ShortExact) :
    IsZero ((cokernel S.g).obj (op L)) :=
  have : Epi (S.g.app (op L)) := hL.epi_g
  (isZero_cokernel_of_epi (S.g.app (op L))).of_iso
    (PreservesCokernel.iso ((evaluation _ (ModuleCat.{u} R)).obj (op L)) S.g)

include h₁ h₂ h₃ hbot hstalk in
/-- `S.X₁ ⟶ ker g` induces isomorphisms on compact-cover Čech cohomology. -/
private lemma isIso_map_kernelLift (n : ℕ) :
    IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (kernel.lift S.g S.f S.zero)) :=
  isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton _ h₁
    (fun K ↦ nonempty_isColimit_coconeOfCompacts_kernel S.g K (h₂ K) (h₃ K))
    (isIso_kernelLift_app hbot) (fun x ↦ isIso_kernelLift_app (hstalk x)) n

include h₂ h₃ hbot hstalk in
/-- `coim g ⟶ S.X₃` induces isomorphisms on compact-cover Čech cohomology. -/
private lemma isIso_map_coimageToTarget (n : ℕ) :
    IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (coimageToTarget S)) := by
  -- `im g ⟶ H` has the cokernel of `g`, which has no Čech cohomology, as cokernel
  have hC (m : ℕ) : IsZero ((compactCoverCechCohomology X (ModuleCat.{u} R) m).obj
      (cokernel S.g)) :=
    isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton (isZero_cokernel_obj hbot)
      (fun K ↦ nonempty_isColimit_coconeOfCompacts_cokernel S.g K (h₂ K) (h₃ K))
      (fun x ↦ isZero_cokernel_obj (hstalk x)) m
  let T := ShortComplex.mk (Abelian.image.ι S.g) (cokernel.π S.g) (by simp)
  have hT : T.ShortExact := { exact := ShortComplex.exact_kernel (cokernel.π S.g) }
  have : IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.image.ι S.g)) :=
    isIso_cechCohomology_map_f_of_isZero _ _ (fun _ ↦ hT.map_of_exact _) hC n
  rw [Functor.map_comp]
  infer_instance

/-- The connecting map of the long exact sequence of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`. -/
private abbrev kernelCoimageδ (S : ShortComplex (KPresheaf (ModuleCat.{u} R) X)) (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).obj (Abelian.coimage S.g) ⟶
      (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).obj (kernel S.g) :=
  cechCohomologyδ FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n

/-- **The connecting map of a stalkwise short exact sequence of K-presheaves.** For a sequence
`0 ⟶ F ⟶ G ⟶ H ⟶ 0` of K-presheaves of modules on a compact Hausdorff space satisfying the third
K-sheaf axiom, which is short exact on every stalk and at `∅`, the connecting map
`Hⁿ(H) ⟶ Hⁿ⁺¹(F)` on compact-cover Čech cohomology. It is the connecting map of
`0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`, composed with the inverses of the isomorphisms induced by
`coim g ⟶ H` and `F ⟶ ker g`. -/
def compactCoverCechCohomologyδ (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).obj S.X₃ ⟶
      (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).obj S.X₁ :=
  have := isIso_map_coimageToTarget h₂ h₃ hbot hstalk n
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  inv ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (coimageToTarget S)) ≫
    kernelCoimageδ S n ≫
      inv ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
        (kernel.lift S.g S.f S.zero))

/-- `Hⁿ(g)` factors through `Hⁿ(coim g)`. -/
private lemma map_g_eq (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.g =
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.coimage.π S.g) ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (coimageToTarget S) := by
  rw [← Functor.map_comp, coimage_π_comp_coimageToTarget]

/-- `Hⁿ(f)` factors through `Hⁿ(ker g)`. -/
private lemma map_f_eq (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.f =
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (kernel.lift S.g S.f S.zero) ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (kernel.ι S.g) := by
  rw [← Functor.map_comp, kernel.lift_ι]

/-- **The connecting map through `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`.** Composed with the maps induced
by `coim g ⟶ H` and `F ⟶ ker g`, the connecting map of a stalkwise short exact sequence is the
connecting map of the objectwise short exact sequence `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`. -/
theorem map_comp_compactCoverCechCohomologyδ_comp_map (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map
        (Abelian.coimageImageComparison S.g ≫ Abelian.image.ι S.g) ≫
      compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
          (kernel.lift S.g S.f S.zero) =
      cechCohomologyδ (S := ShortComplex.mk (kernel.ι S.g) (Abelian.coimage.π S.g) (by simp))
        FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
        (fun _ ↦ ShortComplex.ShortExact.map_of_exact
          { exact := ShortComplex.exact_cokernel (kernel.ι S.g) } _) n := by
  simp [compactCoverCechCohomologyδ]

/-- The right map followed by the connecting map is zero. -/
@[reassoc (attr := simp)]
theorem compactCoverCechCohomology_comp_δ (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.g ≫
      compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n = 0 := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  rw [← cancel_mono ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
    (kernel.lift S.g S.f S.zero)), zero_comp, Category.assoc, map_g_eq, Category.assoc,
    map_comp_compactCoverCechCohomologyδ_comp_map]
  exact cechCohomology_comp_δ (S := kernelCoimage S) _ _ _ n

/-- The connecting map followed by the left map is zero. -/
@[reassoc (attr := simp)]
theorem compactCoverCechCohomologyδ_comp (n : ℕ) :
    compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n ≫
      (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map S.f = 0 := by
  have := isIso_map_coimageToTarget h₂ h₃ hbot hstalk n
  rw [← cancel_epi ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (coimageToTarget S)),
    comp_zero, map_f_eq, reassoc_of% map_comp_compactCoverCechCohomologyδ_comp_map]
  exact cechCohomologyδ_comp (S := kernelCoimage S) _ _ _ n

include h₁ h₂ h₃ hbot hstalk in
/-- **Pardon, Lemma A.4.20, exactness at the middle term.** For a sequence `0 ⟶ F ⟶ G ⟶ H ⟶ 0` of
K-presheaves of modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is
short exact on every stalk and at `∅`, the sequence `Hⁿ(F) ⟶ Hⁿ(G) ⟶ Hⁿ(H)` of compact-cover Čech
cohomology is exact. -/
theorem compactCoverCechCohomology_exact₂ (n : ℕ) :
    (S.map (compactCoverCechCohomology X (ModuleCat.{u} R) n)).Exact := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk n
  have := isIso_map_coimageToTarget h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₂ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  exact ShortComplex.isoMk
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (kernel.lift S.g S.f S.zero))).symm (Iso.refl _)
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (coimageToTarget S)))
    (by simp [map_f_eq]) (by simp [map_g_eq])

/-- **Pardon, Lemma A.4.20, exactness at the right term.** For a sequence `0 ⟶ F ⟶ G ⟶ H ⟶ 0` of
K-presheaves of modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is
short exact on every stalk and at `∅`, the sequence `Hⁿ(G) ⟶ Hⁿ(H) ⟶ Hⁿ⁺¹(F)` of compact-cover
Čech cohomology is exact. -/
theorem compactCoverCechCohomology_exact₃ (n : ℕ) :
    (ShortComplex.mk ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.g)
      (compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)
      (compactCoverCechCohomology_comp_δ h₁ h₂ h₃ hbot hstalk n)).Exact := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  have := isIso_map_coimageToTarget h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₃ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  refine ShortComplex.isoMk (Iso.refl _)
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (coimageToTarget S)))
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
      (kernel.lift S.g S.f S.zero))).symm (by simp [map_g_eq]) ?_
  rw [← cancel_mono ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
    (kernel.lift S.g S.f S.zero))]
  simp only [Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  exact map_comp_compactCoverCechCohomologyδ_comp_map h₁ h₂ h₃ hbot hstalk n

/-- **Pardon, Lemma A.4.20, exactness at the left term.** For a sequence `0 ⟶ F ⟶ G ⟶ H ⟶ 0` of
K-presheaves of modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is
short exact on every stalk and at `∅`, the sequence `Hⁿ(H) ⟶ Hⁿ⁺¹(F) ⟶ Hⁿ⁺¹(G)` of compact-cover
Čech cohomology is exact. -/
theorem compactCoverCechCohomology_exact₁ (n : ℕ) :
    (ShortComplex.mk (compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)
      ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map S.f)
      (compactCoverCechCohomologyδ_comp h₁ h₂ h₃ hbot hstalk n)).Exact := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  have := isIso_map_coimageToTarget h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₁ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  refine ShortComplex.isoMk
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (coimageToTarget S)))
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
      (kernel.lift S.g S.f S.zero))).symm (Iso.refl _) ?_ (by simp [map_f_eq])
  rw [← cancel_mono ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
    (kernel.lift S.g S.f S.zero))]
  simp only [Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc, IsIso.inv_hom_id,
    Category.comp_id]
  exact map_comp_compactCoverCechCohomologyδ_comp_map h₁ h₂ h₃ hbot hstalk n

end TopCat.KPresheaf
