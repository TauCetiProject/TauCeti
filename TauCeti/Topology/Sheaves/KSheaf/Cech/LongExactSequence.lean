/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.LongExactSequence
public import TauCeti.Topology.Sheaves.KSheaf.Cech.Basic
import TauCeti.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.Topology.Sheaves.KSheaf.Cech.Stalk
import TauCeti.Topology.Sheaves.KSheaf.Kernel

/-!
# The long exact sequence of compact-cover Čech cohomology for stalkwise exact sequences

Let `0 ⟶ F ⟶ G ⟶ H ⟶ 0` be a sequence of K-presheaves of modules on a compact Hausdorff space,
whose values are colimits over compact neighbourhoods (the third K-sheaf axiom), and which is
short exact on every stalk `F({x}) ⟶ G({x}) ⟶ H({x})` and at the empty set. It need not be
exact on the other compact sets. Pardon's Lemma A.4.20 says that it still induces a long exact
sequence of compact-cover Čech cohomology
`0 ⟶ H⁰(F) ⟶ H⁰(G) ⟶ H⁰(H) ⟶ H¹(F) ⟶ ⋯ ⟶ Hⁿ(F) ⟶ Hⁿ(G) ⟶ Hⁿ(H) ⟶ Hⁿ⁺¹(F) ⟶ ⋯`.

The sequence `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0` of the right map `g : G ⟶ H` is short exact on every
compact set, so it has the long exact sequence of
`TauCeti.CategoryTheory.cechCohomologyδ`. The comparison maps `F ⟶ ker g` and
`coim g ≅ im g ⟶ H` are isomorphisms on stalks and at `∅`, so they induce isomorphisms on Čech
cohomology (`TopCat.KPresheaf.isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton`
for the first, and the vanishing of the Čech cohomology of `coker g` for the second). The connecting
map `TopCat.KPresheaf.compactCoverCechCohomologyδ` is transported along these isomorphisms.

The short exactness at `∅` cannot be dropped: the Čech complexes of a cover by two disjoint compact
sets see the values on their empty intersection.

## Main definitions

* `TopCat.KPresheaf.compactCoverCechCohomologyδ`: the connecting map `Hⁿ(H) ⟶ Hⁿ⁺¹(F)`.

## Main results

* `TopCat.KPresheaf.map_comp_compactCoverCechCohomologyδ_comp_map`: the connecting map is that of
  `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`, up to the isomorphisms induced by `coim g ⟶ H` and `F ⟶ ker g`.
* `TopCat.KPresheaf.compactCoverCechCohomologyδ_naturality`: the connecting map is natural in
  morphisms of stalkwise short exact sequences.
* `TopCat.KPresheaf.mono_compactCoverCechCohomology_map_zero`: exactness at `H⁰(F)`, that is,
  `H⁰(F) ⟶ H⁰(G)` is a monomorphism (Pardon, Lemma A.4.20).
* `TopCat.KPresheaf.compactCoverCechCohomology_exact₁`: exactness at `Hⁿ⁺¹(F)`, after the
  connecting map (Pardon, Lemma A.4.20).
* `TopCat.KPresheaf.compactCoverCechCohomology_exact₂` and
  `TopCat.KPresheaf.compactCoverCechCohomology_exact₃`: exactness at `Hⁿ(G)` and `Hⁿ(H)`
  (Pardon, Lemma A.4.20).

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

include h₁ h₂ h₃ hbot hstalk in
/-- `S.X₁ ⟶ ker g` induces isomorphisms on compact-cover Čech cohomology. -/
private lemma isIso_map_kernelLift (n : ℕ) :
    IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (kernel.lift S.g S.f S.zero)) :=
  isIso_compactCoverCechCohomology_map_of_forall_isIso_app_singleton _ h₁
    (fun K ↦ nonempty_isColimit_coconeOfCompacts_kernel S.g K (h₂ K) (h₃ K))
    (((evaluation _ _).obj (op ⊥)).isIso_map_kernelLift_of_shortExact hbot)
    (fun x ↦ ((evaluation _ _).obj (op ({x} : Compacts X))).isIso_map_kernelLift_of_shortExact
      (hstalk x)) n

include h₂ h₃ hbot hstalk in
/-- `coim g ⟶ S.X₃` induces isomorphisms on compact-cover Čech cohomology. -/
private lemma isIso_map_factorThruCoimage (n : ℕ) :
    IsIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)) := by
  -- `im g ⟶ H` has the cokernel of `g`, which has no Čech cohomology, as cokernel
  have hC (L : Compacts X)
      (hL : (S.map ((evaluation _ (ModuleCat.{u} R)).obj (op L))).ShortExact) :
      IsZero ((cokernel S.g).obj (op L)) :=
    have : Epi (((evaluation _ (ModuleCat.{u} R)).obj (op L)).map S.g) := hL.epi_g
    ((evaluation _ (ModuleCat.{u} R)).obj (op L)).isZero_obj_cokernel_of_epi_map S.g
  have := isIso_cechCohomology_map_image_ι_of_isZero_cokernel _ _ S.g
    (isZero_compactCoverCechCohomology_obj_of_forall_isZero_singleton (hC ⊥ hbot)
      (fun K ↦ nonempty_isColimit_coconeOfCompacts_cokernel S.g K (h₂ K) (h₃ K))
      (fun x ↦ hC _ (hstalk x))) n
  -- `coim g ⟶ H` is `coim g ≅ im g` followed by `im g ⟶ H`
  have hfac : Abelian.factorThruCoimage S.g =
      Abelian.coimageImageComparison S.g ≫ Abelian.image.ι S.g := by
    rw [← cancel_epi (Abelian.coimage.π S.g), Abelian.coimage.fac,
      Abelian.coimage_image_factorisation]
  rw [hfac, Functor.map_comp]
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
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  inv ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g)) ≫
    kernelCoimageδ S n ≫
      inv ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
        (kernel.lift S.g S.f S.zero))

/-- The connecting map, preceded by the map induced by `coim g ⟶ H`, is the connecting map of
`0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0` followed by the inverse of the map induced by `F ⟶ ker g`. -/
private lemma map_factorThruCoimage_comp_compactCoverCechCohomologyδ (n : ℕ) :
    have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g) ≫
        compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n =
      kernelCoimageδ S n ≫ inv ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
        (kernel.lift S.g S.f S.zero)) := by
  simp [compactCoverCechCohomologyδ]

/-- `Hⁿ(g)` factors through `Hⁿ(coim g)`. -/
private lemma map_g_eq (n : ℕ) :
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map S.g =
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.coimage.π S.g) ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g) := by
  rw [← Functor.map_comp, Abelian.coimage.fac]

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
    (compactCoverCechCohomology X (ModuleCat.{u} R) n).map (Abelian.factorThruCoimage S.g) ≫
      compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
          (kernel.lift S.g S.f S.zero) =
      cechCohomologyδ (S := ShortComplex.mk (kernel.ι S.g) (Abelian.coimage.π S.g) (by simp))
        FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
        (fun _ ↦ ShortComplex.ShortExact.map_of_exact
          { exact := ShortComplex.exact_cokernel (kernel.ι S.g) } _) n := by
  simp [compactCoverCechCohomologyδ]

/-- **Naturality of the connecting map.** A morphism `φ : S ⟶ T` of stalkwise short exact
sequences of K-presheaves satisfying the third K-sheaf axiom commutes with the connecting maps of
`S` and `T`. -/
@[reassoc]
theorem compactCoverCechCohomologyδ_naturality
    {T : ShortComplex (KPresheaf (ModuleCat.{u} R) X)}
    (h₁' : ∀ K : Compacts X, Nonempty (IsColimit (T.X₁.coconeOfCompacts K)))
    (h₂' : ∀ K : Compacts X, Nonempty (IsColimit (T.X₂.coconeOfCompacts K)))
    (h₃' : ∀ K : Compacts X, Nonempty (IsColimit (T.X₃.coconeOfCompacts K)))
    (hbot' : (T.map ((evaluation _ (ModuleCat.{u} R)).obj (op ⊥))).ShortExact)
    (hstalk' : ∀ x : X, (T.map ((evaluation _ (ModuleCat.{u} R)).obj (op {x}))).ShortExact)
    (φ : S ⟶ T) (n : ℕ) :
    compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n ≫
        (compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map φ.τ₁ =
      (compactCoverCechCohomology X (ModuleCat.{u} R) n).map φ.τ₃ ≫
        compactCoverCechCohomologyδ h₁' h₂' h₃' hbot' hstalk' n := by
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  have := isIso_map_kernelLift h₁' h₂' h₃' hbot' hstalk' (n + 1)
  -- the morphism induced by `φ` on the sequences `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  let ψ₁ := kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm
  let ψ : kernelCoimage S ⟶ kernelCoimage T :=
    { τ₁ := ψ₁
      τ₂ := φ.τ₂
      τ₃ := cokernel.map (kernel.ι S.g) (kernel.ι T.g) ψ₁ φ.τ₂ (by simp [ψ₁])
      comm₁₂ := by simp [ψ₁]
      comm₂₃ := by simp }
  have hker : φ.τ₁ ≫ kernel.lift T.g T.f T.zero = kernel.lift S.g S.f S.zero ≫ ψ.τ₁ := by
    rw [← cancel_mono (kernel.ι T.g)]
    simp [ψ, ψ₁, φ.comm₁₂]
  have hcoim : Abelian.factorThruCoimage S.g ≫ φ.τ₃ = ψ.τ₃ ≫ Abelian.factorThruCoimage T.g := by
    rw [← cancel_epi (Abelian.coimage.π S.g)]
    simp [ψ, φ.comm₂₃]
  rw [← cancel_epi ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)), ← cancel_mono
      ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map (kernel.lift T.g T.f T.zero)),
    Category.assoc, Category.assoc, ← Functor.map_comp, hker, Functor.map_comp,
    reassoc_of% map_comp_compactCoverCechCohomologyδ_comp_map, ← Functor.map_comp_assoc, hcoim,
    Functor.map_comp_assoc, Category.assoc, Category.assoc,
    map_comp_compactCoverCechCohomologyδ_comp_map]
  exact cechCohomologyδ_naturality (S := kernelCoimage S) _ _ _
    (fun _ ↦ (shortExact_kernelCoimage T).map_of_exact _) ψ n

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
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  rw [← cancel_epi ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)),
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
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₂ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  exact ShortComplex.isoMk
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (kernel.lift S.g S.f S.zero))).symm (Iso.refl _)
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)))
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
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₃ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  exact ShortComplex.isoMk (Iso.refl _)
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)))
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
      (kernel.lift S.g S.f S.zero))).symm (by simp [map_g_eq])
    (map_factorThruCoimage_comp_compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)

/-- **Pardon, Lemma A.4.20, exactness at the left term.** For a sequence `0 ⟶ F ⟶ G ⟶ H ⟶ 0` of
K-presheaves of modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is
short exact on every stalk and at `∅`, the sequence `Hⁿ(H) ⟶ Hⁿ⁺¹(F) ⟶ Hⁿ⁺¹(G)` of compact-cover
Čech cohomology is exact. -/
theorem compactCoverCechCohomology_exact₁ (n : ℕ) :
    (ShortComplex.mk (compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)
      ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map S.f)
      (compactCoverCechCohomologyδ_comp h₁ h₂ h₃ hbot hstalk n)).Exact := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk (n + 1)
  have := isIso_map_factorThruCoimage h₂ h₃ hbot hstalk n
  -- the sequence is isomorphic to that of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  refine ShortComplex.exact_of_iso ?_ (cechCohomology_exact₁ (S := kernelCoimage S)
    FiniteCompactCover.toFormalCoproduct (fun _ _ h ↦ h)
    (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _) n)
  exact ShortComplex.isoMk
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) n).map
      (Abelian.factorThruCoimage S.g)))
    (asIso ((compactCoverCechCohomology X (ModuleCat.{u} R) (n + 1)).map
      (kernel.lift S.g S.f S.zero))).symm (Iso.refl _)
    (map_factorThruCoimage_comp_compactCoverCechCohomologyδ h₁ h₂ h₃ hbot hstalk n)
    (by simp [map_f_eq])

include h₁ h₂ h₃ hbot hstalk in
/-- **Pardon, Lemma A.4.20, the initial term.** For a sequence `0 ⟶ F ⟶ G ⟶ H ⟶ 0` of
K-presheaves of modules on a compact Hausdorff space satisfying the third K-sheaf axiom, which is
short exact on every stalk and at `∅`, the map `H⁰(F) ⟶ H⁰(G)` on compact-cover Čech cohomology
is a monomorphism. -/
theorem mono_compactCoverCechCohomology_map_zero :
    Mono ((compactCoverCechCohomology X (ModuleCat.{u} R) 0).map S.f) := by
  have := isIso_map_kernelLift h₁ h₂ h₃ hbot hstalk 0
  -- `ker g ⟶ G` is monic in degree zero, by the long exact sequence of `0 ⟶ ker g ⟶ G ⟶ coim g ⟶ 0`
  have := mono_cechCohomology_map_zero (S := kernelCoimage S) FiniteCompactCover.toFormalCoproduct
    (fun _ _ h ↦ h) (fun _ ↦ (shortExact_kernelCoimage S).map_of_exact _)
  rw [map_f_eq]
  exact mono_comp _ _

end TopCat.KPresheaf
