/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.LocalCohomology.LongExactSequence
import TauCeti.Topology.Sheaves.SupportedCohomology.Composition
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Support truncation and the edge comparison for module coefficients

Let `R` be a commutative ring, `F` a sheaf of `R`-modules on a topological space `X` and `S` a
closed subset. This file relates the cohomology `H_Sⁿ(W, F)` with supports in `S` to the local
cohomology sheaves `𝓗_Sⁿ(F)` when the latter vanish below some degree or outside a single degree,
keeping the `R`-module structures throughout. The same statements for sheaves of abelian groups are
in `TauCeti.Topology.Sheaves.LocalCohomology.Basic`.

*Support truncation* says that if `𝓗_S^q(F) = 0` for all `q < n`, then `H_Z^q(W, F) = 0` for all
`q < n`, every closed `Z ≤ S`, and every open `W`. The *edge comparison* says that under the same
hypothesis the presheaf `W ↦ H_Sⁿ(W, F)` is already a sheaf, so the sheafification map is an
`R`-linear isomorphism `H_Sⁿ(W, F) ≃ₗ[R] 𝓗_Sⁿ(F)(W)`, and that for every closed `Z ≤ S` it
restricts to an isomorphism `H_Zⁿ(W, F) ≃ₗ[R] Γ_Z(W, 𝓗_Sⁿ(F))` onto the sections supported in `Z`.
When moreover `𝓗_S^q(F) = 0` for all `q ≤ n + j` with `q ≠ n` (in particular when `𝓗_S^q(F) = 0`
for all `q ≠ n`), the *degenerate edge comparison* identifies `H_Z^{n+j}(-, F)` with
`H_Z^j(-, 𝓗_Sⁿ(F))`, both as presheaves of `R`-modules and after sheafification; in particular, if
`𝓗_Sⁿ(F)` is flasque, `H_Z^k(W, F) = 0` whenever `k ≠ n` and `𝓗_S^q(F) = 0` for `q ≤ k`, `q ≠ n`.
For a real-analytic manifold `M` of dimension `n` in a complexification `X`, where purity gives
`𝓗_M^q(𝓞_X) = 0` for `q ≠ n`, these identify the complex vector space of sections of `𝓗_Mⁿ(𝓞_X)`
over `W` supported in `Z ≤ M` with `H_Zⁿ(W, 𝓞_X)` and reduce the flasqueness of `𝓗_Mⁿ(𝓞_X)` to
the vanishing of `H_Z^{n+1}(W, 𝓞_X)`.

The proofs proceed by dimension shifting along an embedding `F ⟶ I` into an injective sheaf, for
the more general statements in which `Γ_S(F)` is only assumed flasque and `𝓗_S^q(F)` vanishes in
the relevant positive degrees. If `𝓗_S¹(F) = 0`, the supported-section functor keeps
`0 ⟶ F ⟶ I ⟶ I / F ⟶ 0` short exact
(`CategoryTheory.Sheaf.shortExact_map_supportedSubmoduleFunctor`); so `Γ_S(I / F)` is flasque as a
quotient of the flasque sheaf `Γ_S(I)` by `Γ_S(F)`, and the connecting maps
`H_S^q(-, I / F) ⟶ H_S^{q+1}(-, F)` are isomorphisms for `q > 0`. In degree one, for `Γ_S(F)`
flasque, the degree-zero connecting maps identify `H_S¹(-, F)` and `𝓗_S¹(F)` with the cokernel
sheaf of `Γ_S(I) ⟶ Γ_S(I / F)`, whose sections are computed objectwise, and the image of
`Γ_S(I) ⟶ Γ_S(I / F)` (equivalently, the kernel of the quotient map `Γ_S(I / F) ⟶ 𝓗_S¹(F)`) is
flasque. For `n = 0` the inclusion `Γ_S(F) ⟶ F` induces an isomorphism on `H_Zʲ` by the four lemma
along `Γ_S(F) ⟶ Γ_S(I)`.

## Main declarations

* `CategoryTheory.Sheaf.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf` and
  `CategoryTheory.Sheaf.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf_of_le`:
  support truncation on `S` and on any closed `Z ≤ S`;
* `CategoryTheory.Sheaf.isSheaf_supportedModuleHPresheaf_of_isZero_supportedModuleHSheaf`: if
  `𝓗_S^q(F) = 0` for `q < n`, the presheaf `W ↦ H_Sⁿ(W, F)` is a sheaf;
* `CategoryTheory.Sheaf.supportedModuleHSectionsEquiv`: under the same hypothesis,
  `H_Sⁿ(W, F) ≃ₗ[R] 𝓗_Sⁿ(F)(W)`, given by the sheafification map;
* `CategoryTheory.Sheaf.supportedModuleHEdgeEquiv` and
  `CategoryTheory.Sheaf.supportedModuleHPresheafIsoSupportedSubmodule`: the degree-zero degenerate
  edge comparison `H_Zⁿ(W, F) ≃ₗ[R] Γ_Z(W, 𝓗_Sⁿ(F))` for closed `Z ≤ S`;
* `CategoryTheory.Sheaf.isIso_supportedModuleHPresheafFunctor_map_supportedSubmoduleι`,
  `CategoryTheory.Sheaf.bijective_postcomp_mk₀_supportedSubmoduleι` and
  `CategoryTheory.Sheaf.isIso_supportedModuleHSheafFunctor_map_supportedSubmoduleι`: when
  `𝓗_S^{q+1}(F) = 0` for `q < j`, the inclusion `Γ_S(F) ⟶ F` induces
  `H_Z^j(-, Γ_S(F)) ≅ H_Z^j(-, F)` for closed `Z ≤ S`;
* `CategoryTheory.Sheaf.supportedModuleHPresheafEdgeIso`,
  `CategoryTheory.Sheaf.supportedModuleHHigherEdgeEquiv` and
  `CategoryTheory.Sheaf.supportedModuleHSheafEdgeIso`: when `𝓗_S^q(F) = 0` for `q ≤ n + j`,
  `q ≠ n` and `Z ≤ S`, the degenerate edge comparison `H_Z^{n+j}(-, F) ≅ H_Z^j(-, 𝓗_Sⁿ(F))` on
  presheaves, sections, and local cohomology sheaves;
* `CategoryTheory.Sheaf.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf_of_isFlasque`
  and
  `CategoryTheory.Sheaf.isZero_supportedModuleHSheaf_of_isZero_supportedModuleHSheaf_of_isFlasque`:
  vanishing of `H_Z^k(W, F)` and `𝓗_Z^k(F)` for `k ≠ n` when `𝓗_S^q(F) = 0` for `q ≤ k`, `q ≠ n`
  and `𝓗_Sⁿ(F)` is flasque.

## References

* A. Grothendieck, *Local cohomology*, Lecture Notes in Mathematics 41, §1.
* M. Kashiwara and P. Schapira, *Sheaves on Manifolds*, §2.6.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace Abelian

universe u

namespace CategoryTheory.Sheaf

variable {X : TopCat.{u}} {R : Type u} [CommRing R]
  (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (S : Closeds X)

noncomputable section

section truncation

variable {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is short exact with `F₂` flasque, `Γ_S(F₁)` flasque and
`𝓗_S¹(F₁) = 0`, then `H_S¹(W, F₁) = 0` for every open `W`. This is the base step of
`CategoryTheory.Sheaf.subsingleton_supportedModuleH_succ_of_isZero_supportedModuleHSheaf_succ`,
which states the conclusion without the auxiliary short exact sequence. -/
private theorem subsingleton_supportedModuleH_one_of_shortExact (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj]
    [TopCat.Presheaf.IsFlasque (T.X₁.supportedSubmoduleSheaf S).obj]
    (h : IsZero (T.X₁.supportedModuleHSheaf S 1)) (W : Opens X) :
    Subsingleton (T.X₁.supportedModuleH S W 1) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  -- `c` is the connecting image of a section of `F₃` supported in `S`, which comes from `F₂`
  -- because `Γ_S(F₂) ⟶ Γ_S(F₃)` is surjective on sections, `Γ_S(F₁)` being flasque
  obtain ⟨s, rfl⟩ := (ModuleCat.epi_iff_surjective _).1
    (epi_supportedModuleHPresheafδZero_app S hT (op W)) c
  have hΓ := shortExact_map_supportedSubmoduleFunctor S hT h
  have : TopCat.Presheaf.IsFlasque (T.map (supportedSubmoduleFunctor S)).X₁.obj := ‹_›
  obtain ⟨t, rfl⟩ := hΓ.surjective_app_of_isFlasque (op W) s
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (supportedSubmoduleFunctor_map_g_hom_supportedModuleHPresheafδZero S hT) (op W)) t

/-- The dimension-shifting form of support truncation: if `Γ_S(F)` is flasque and the local
cohomology sheaves `𝓗_S^{q+1}(F)` vanish for `q < n`, then `H_S^{q+1}(W, F) = 0` for every
`q < n` and every open `W`. -/
theorem subsingleton_supportedModuleH_succ_of_isZero_supportedModuleHSheaf_succ
    [TopCat.Presheaf.IsFlasque (F.supportedSubmoduleSheaf S).obj] {n : ℕ}
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S (q + 1))) {q : ℕ} (hq : q < n)
    (W : Opens X) : Subsingleton (F.supportedModuleH S W (q + 1)) := by
  induction n generalizing F q with
  | zero => omega
  | succ n ih =>
    -- embed `F` into an injective sheaf `F₂ = I(F)` with quotient `F₃`
    let T := TauCeti.injectiveCokernelSequence F
    have hT : T.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
    have h₁ : IsZero (T.X₁.supportedModuleHSheaf S 1) := h 0 (by omega)
    have : TopCat.Presheaf.IsFlasque T.X₂.obj := isFlasque_of_injective_moduleCat _
    -- `Γ_S(F₃)` is flasque, as the quotient of the flasque sheaf `Γ_S(F₂)` by `Γ_S(F)`
    have : TopCat.Presheaf.IsFlasque (T.X₃.supportedSubmoduleSheaf S).obj :=
      isFlasque_supportedSubmoduleSheaf_X₃_of_shortExact S hT h₁
    rcases q with _ | q
    · exact subsingleton_supportedModuleH_one_of_shortExact S hT h₁ W
    · have hsub := ih T.X₃ (fun q hq ↦ isZero_supportedModuleHSheaf_X₃_of_shortExact S hT
        (h (q + 1) (by omega))) (q := q) (by omega)
      have := isIso_supportedModuleHPresheafδ_succ S hT q
      exact ((asIso (supportedModuleHPresheafδ S hT (q + 1))).app (op W)).toLinearEquiv.toEquiv
        |>.subsingleton_congr.mp hsub

/-- **Support truncation.** If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q < n`,
then the cohomology modules `H_S^q(W, F)` with supports in `S` vanish for all `q < n` and every
open `W`. -/
theorem subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf {n : ℕ}
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) {q : ℕ} (hq : q < n) (W : Opens X) :
    Subsingleton (F.supportedModuleH S W q) := by
  rcases q with _ | q
  · have : Subsingleton (F.supportedSubmodule S W) := ModuleCat.subsingleton_of_isZero
      ((F.isZero_supportedSubmoduleSheaf_obj S (h 0 (by omega))).obj (op W))
    exact (F.supportedModuleHZeroEquiv S W).injective.subsingleton
  · have := F.isFlasque_supportedSubmoduleSheaf_obj_of_isZero S (h 0 (by omega))
    exact F.subsingleton_supportedModuleH_succ_of_isZero_supportedModuleHSheaf_succ S
      (fun q hq ↦ h (q + 1) (by omega)) (by omega : q < n - 1) W

end truncation

section edge

variable {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))}

/-- If `F₂` is flasque, `H_S¹(W, F₁)` is the cokernel of `Γ_S(W, F₂) ⟶ Γ_S(W, F₃)`, through the
degree-zero connecting map. -/
private def isColimitSupportedModuleHδZero (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj] (W : Opens X) :
    IsColimit (CokernelCofork.ofπ (f := ((supportedSubmoduleFunctor S).map T.g).hom.app (op W))
      ((supportedModuleHPresheafδZero S hT).app (op W)) (by
        rw [← NatTrans.comp_app, supportedSubmoduleFunctor_map_g_hom_supportedModuleHPresheafδZero,
          NatTrans.app_zero])) :=
  (exact_supportedModuleHPresheafδZero_app S hT (op W)).gIsCokernel

/-- If `F₂` and `Γ_S(F₁)` are flasque, the sections over `W` of the cokernel sheaf of
`Γ_S(F₂) ⟶ Γ_S(F₃)` are the cokernel of `Γ_S(W, F₂) ⟶ Γ_S(W, F₃)`. -/
private def isColimitCokernelπApp (hT : T.ShortExact) [TopCat.Presheaf.IsFlasque T.X₂.obj]
    [TopCat.Presheaf.IsFlasque (T.X₁.supportedSubmoduleSheaf S).obj] (W : Opens X) :
    IsColimit (CokernelCofork.ofπ (f := (T.map (supportedSubmoduleFunctor S)).g.hom.app (op W))
      ((cokernel.π (T.map (supportedSubmoduleFunctor S)).g).hom.app (op W))
      (by simp [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom])) :=
  have := hT.mono_f
  have : Mono (T.map (supportedSubmoduleFunctor S)).f := mono_supportedSubmoduleFunctor_map S T.f
  have hT' := exact_map_supportedSubmoduleFunctor S hT.exact
  have : TopCat.Presheaf.IsFlasque (T.map (supportedSubmoduleFunctor S)).X₁.obj := ‹_›
  have : TopCat.Presheaf.IsFlasque (T.map (supportedSubmoduleFunctor S)).X₂.obj :=
    isFlasque_supportedSubmoduleSheaf T.X₂ S
  have : Epi ((cokernel.π (T.map (supportedSubmoduleFunctor S)).g).hom.app (op W)) :=
    (ModuleCat.epi_iff_surjective _).2 (hT'.surjective_cokernel_π_app_of_isFlasque (op W))
  have hex : (ShortComplex.mk ((T.map (supportedSubmoduleFunctor S)).g.hom.app (op W))
      ((cokernel.π (T.map (supportedSubmoduleFunctor S)).g).hom.app (op W))
      (by simp [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom])).Exact :=
    (ShortComplex.moduleCat_exact_iff _).2 fun c hc ↦
      (hT'.exact_cokernel_π_app_of_isFlasque (op W) c).1 hc
  hex.gIsCokernel

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is short exact with `F₂` and `Γ_S(F₁)` flasque, `H_S¹(W, F₁)` is
the module of sections over `W` of the cokernel of `Γ_S(F₂) ⟶ Γ_S(F₃)`. -/
private def supportedModuleHOneIsoCokernel (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj]
    [TopCat.Presheaf.IsFlasque (T.X₁.supportedSubmoduleSheaf S).obj] (W : Opens X) :
    (T.X₁.supportedModuleHPresheaf S 1).obj (op W) ≅
      (cokernel (T.map (supportedSubmoduleFunctor S)).g).obj.obj (op W) :=
  IsColimit.coconePointUniqueUpToIso (isColimitSupportedModuleHδZero S hT W)
    (isColimitCokernelπApp S hT W)

@[reassoc]
private lemma supportedModuleHPresheafδZero_supportedModuleHOneIsoCokernel (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj]
    [TopCat.Presheaf.IsFlasque (T.X₁.supportedSubmoduleSheaf S).obj] (W : Opens X) :
    (supportedModuleHPresheafδZero S hT).app (op W) ≫ (supportedModuleHOneIsoCokernel S hT W).hom =
      (cokernel.π (T.map (supportedSubmoduleFunctor S)).g).hom.app (op W) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (isColimitSupportedModuleHδZero S hT W)
    (isColimitCokernelπApp S hT W) WalkingParallelPair.one

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is short exact with `F₂` and `Γ_S(F₁)` flasque, the presheaf
`W ↦ H_S¹(W, F₁)` is isomorphic to the cokernel of `Γ_S(F₂) ⟶ Γ_S(F₃)` in sheaves. -/
private def supportedModuleHPresheafOneIsoCokernel (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj]
    [TopCat.Presheaf.IsFlasque (T.X₁.supportedSubmoduleSheaf S).obj] :
    T.X₁.supportedModuleHPresheaf S 1 ≅ (cokernel (T.map (supportedSubmoduleFunctor S)).g).obj :=
  NatIso.ofComponents (fun W ↦ supportedModuleHOneIsoCokernel S hT W.unop) fun {W W'} f ↦ by
    -- both composites agree after precomposing with the epimorphism `Γ_S(W, F₃) ⟶ H_S¹(W, F₁)`
    rw [← cancel_epi ((supportedModuleHPresheafδZero S hT).app W), ← NatTrans.naturality_assoc,
      supportedModuleHPresheafδZero_supportedModuleHOneIsoCokernel,
      supportedModuleHPresheafδZero_supportedModuleHOneIsoCokernel_assoc]
    exact (cokernel.π (T.map (supportedSubmoduleFunctor S)).g).hom.naturality f

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is short exact with `F₂` and `Γ_S(F₁)` flasque, the presheaf
`W ↦ H_S¹(W, F₁)` is a sheaf: it is isomorphic to the cokernel of `Γ_S(F₂) ⟶ Γ_S(F₃)` in
sheaves. This is the base step of
`CategoryTheory.Sheaf.isSheaf_supportedModuleHPresheaf_succ_of_isZero_supportedModuleHSheaf_succ`,
which states the conclusion without the auxiliary short exact sequence. -/
private theorem isSheaf_supportedModuleHPresheaf_one_of_shortExact (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj]
    [TopCat.Presheaf.IsFlasque (T.X₁.supportedSubmoduleSheaf S).obj] :
    (T.X₁.supportedModuleHPresheaf S 1).IsSheaf :=
  (Presheaf.isSheaf_of_iso_iff (supportedModuleHPresheafOneIsoCokernel S hT)).2
    (cokernel (T.map (supportedSubmoduleFunctor S)).g).property

/-- If `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` is short exact with `F₂` and `Γ_S(F₁)` flasque, the local
cohomology sheaf `𝓗_S¹(F₁)` is the cokernel of `Γ_S(F₂) ⟶ Γ_S(F₃)`. -/
private def supportedModuleHSheafOneIsoCokernel (hT : T.ShortExact)
    [TopCat.Presheaf.IsFlasque T.X₂.obj]
    [TopCat.Presheaf.IsFlasque (T.X₁.supportedSubmoduleSheaf S).obj] :
    T.X₁.supportedModuleHSheaf S 1 ≅ cokernel (T.map (supportedSubmoduleFunctor S)).g :=
  (presheafToSheaf _ _).mapIso (supportedModuleHPresheafOneIsoCokernel S hT) ≪≫
    (sheafificationIso _).symm

/-- The dimension-shifting form of the edge comparison: if `Γ_S(F)` is flasque and the local
cohomology sheaves `𝓗_S^{q+1}(F)` vanish for `q < n`, then the presheaf `W ↦ H_Sⁿ⁺¹(W, F)` is a
sheaf. -/
theorem isSheaf_supportedModuleHPresheaf_succ_of_isZero_supportedModuleHSheaf_succ
    [TopCat.Presheaf.IsFlasque (F.supportedSubmoduleSheaf S).obj] {n : ℕ}
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S (q + 1))) :
    (F.supportedModuleHPresheaf S (n + 1)).IsSheaf := by
  induction n generalizing F with
  | zero =>
    have : TopCat.Presheaf.IsFlasque (TauCeti.injectiveCokernelSequence F).X₂.obj :=
      isFlasque_of_injective_moduleCat _
    exact isSheaf_supportedModuleHPresheaf_one_of_shortExact
      (T := TauCeti.injectiveCokernelSequence F) S (TauCeti.injectiveCokernelSequence_shortExact F)
  | succ n ih =>
    -- embed `F` into an injective sheaf `F₂ = I(F)` with quotient `F₃`
    let T := TauCeti.injectiveCokernelSequence F
    have hT : T.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
    have : TopCat.Presheaf.IsFlasque T.X₂.obj := isFlasque_of_injective_moduleCat _
    -- `Γ_S(F₃)` is flasque, as the quotient of the flasque sheaf `Γ_S(F₂)` by `Γ_S(F)`
    have : TopCat.Presheaf.IsFlasque (T.X₃.supportedSubmoduleSheaf S).obj :=
      isFlasque_supportedSubmoduleSheaf_X₃_of_shortExact S hT (h 0 (by omega))
    -- and `H_Sⁿ⁺¹(-, F₃) ≅ H_Sⁿ⁺²(-, F)` by the connecting isomorphism
    have := isIso_supportedModuleHPresheafδ_succ S hT n
    exact (Presheaf.isSheaf_of_iso_iff (asIso (supportedModuleHPresheafδ S hT (n + 1)))).1
      (ih T.X₃ fun q hq ↦ isZero_supportedModuleHSheaf_X₃_of_shortExact S hT (h (q + 1) (by omega)))

/-- If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q < n`, then the presheaf
`W ↦ H_Sⁿ(W, F)` of cohomology with supports in `S` is already a sheaf. -/
theorem isSheaf_supportedModuleHPresheaf_of_isZero_supportedModuleHSheaf {n : ℕ}
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) :
    (F.supportedModuleHPresheaf S n).IsSheaf := by
  rcases n with _ | n
  · exact F.isSheaf_supportedModuleHPresheaf_zero S
  · have := F.isFlasque_supportedSubmoduleSheaf_obj_of_isZero S (h 0 (by omega))
    exact F.isSheaf_supportedModuleHPresheaf_succ_of_isZero_supportedModuleHSheaf_succ S
      fun q hq ↦ h (q + 1) (by omega)

variable {n : ℕ}

/-- **Edge comparison.** If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q < n`, the
sheafification map identifies `H_Sⁿ(W, F)` with the sections of `𝓗_Sⁿ(F)` over `W`. -/
def supportedModuleHSectionsEquiv (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q))
    (W : Opens X) :
    F.supportedModuleH S W n ≃ₗ[R] (F.supportedModuleHSheaf S n).obj.obj (op W) :=
  have := isIso_toSheafify _
    (F.isSheaf_supportedModuleHPresheaf_of_isZero_supportedModuleHSheaf S h)
  (asIso ((toSheafify _ (F.supportedModuleHPresheaf S n)).app (op W))).toLinearEquiv

/-- The edge comparison `H_Sⁿ(W, F) ≃ₗ[R] 𝓗_Sⁿ(F)(W)` is the sheafification map. -/
@[simp]
lemma supportedModuleHSectionsEquiv_apply (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q))
    (W : Opens X) (x : F.supportedModuleH S W n) :
    F.supportedModuleHSectionsEquiv S h W x =
      (toSheafify (Opens.grothendieckTopology X) (F.supportedModuleHPresheaf S n)).app (op W) x :=
  (rfl)

/-- The edge comparison `H_Sⁿ(W, F) ≃ₗ[R] 𝓗_Sⁿ(F)(W)` is compatible with restriction to a smaller
open `W' ≤ W`. -/
lemma supportedModuleHSectionsEquiv_map (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q))
    {W' W : Opens X} (hW : W' ≤ W) (x : F.supportedModuleH S W n) :
    F.supportedModuleHSectionsEquiv S h W'
        ((F.supportedModuleHPresheaf S n).map (homOfLE hW).op x) =
      (F.supportedModuleHSheaf S n).obj.map (homOfLE hW).op
        (F.supportedModuleHSectionsEquiv S h W x) :=
  congr($((toSheafify _ (F.supportedModuleHPresheaf S n)).naturality (homOfLE hW).op) x)

variable {S} {Z : Closeds X}

/-- If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q < n`, then enlarging the
support `H_Zⁿ(W, F) ⟶ H_Sⁿ(W, F)` is injective for every closed `Z ≤ S`. -/
theorem supportedModuleHPresheafMap_app_injective_of_isZero_supportedModuleHSheaf
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (W : Opens X) :
    Function.Injective ((F.supportedModuleHPresheafMap hZS n).app (op W)) := by
  rcases n with _ | m
  · -- in degree zero, enlarging the support is the inclusion `Γ_Z(W, F) ≤ Γ_S(W, F)`
    intro x y hxy
    refine (F.supportedModuleHZeroEquiv Z W).injective (Subtype.ext ?_)
    exact (F.coe_supportedModuleHZeroEquiv_supportedModuleHPresheafMap_app hZS W x).symm.trans
      ((congrArg (fun z ↦ (F.supportedModuleHZeroEquiv S W z : F.obj.obj (op W))) hxy).trans
        (F.coe_supportedModuleHZeroEquiv_supportedModuleHPresheafMap_app hZS W y))
  · -- the kernel is the image of `H_Sᵐ(W ∖ Z, F)`, which vanishes by support truncation
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ :=
      (F.exact_supportedModuleHδ_supportedModuleHPresheafMap_app hZS W (add_comm 1 m) x).1 hx
    have := F.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf S h
      (Nat.lt_succ_self m) (W ⊓ Z.compl)
    rw [Subsingleton.elim y 0]
    exact map_zero _

/-- **Degenerate edge comparison.** If the local cohomology sheaves `𝓗_S^q(F)` vanish for all
`q < n`, then for every closed `Z ≤ S` the cohomology `H_Zⁿ(W, F)` with supports in `Z` is the
module `Γ_Z(W, 𝓗_Sⁿ(F))` of sections of `𝓗_Sⁿ(F)` over `W` supported in `Z`, through enlarging
the support to `S` and the sheafification map. -/
def supportedModuleHEdgeEquiv (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S)
    (W : Opens X) :
    F.supportedModuleH Z W n ≃ₗ[R] (F.supportedModuleHSheaf S n).supportedSubmodule Z W :=
  LinearEquiv.ofBijective
    (((F.supportedModuleHSectionsEquiv S h W).toLinearMap.comp
      ((F.supportedModuleHPresheafMap hZS n).app (op W)).hom).codRestrict _ fun x ↦ by
        -- the restriction to `W ∖ Z` of a class with supports in `Z` vanishes
        rw [mem_supportedSubmodule_iff]
        refine (F.supportedModuleHSectionsEquiv_map S h inf_le_left _).symm.trans ?_
        exact (congrArg _ ((F.exact_supportedModuleHPresheafMap_app_supportedModuleHPresheaf_map
          hZS W n).apply_apply_eq_zero x)).trans (map_zero _))
    ⟨fun x y hxy ↦ F.supportedModuleHPresheafMap_app_injective_of_isZero_supportedModuleHSheaf
      h hZS W ((F.supportedModuleHSectionsEquiv S h W).injective (congrArg Subtype.val hxy)),
      fun s ↦ by
        obtain ⟨y, hy⟩ := (F.supportedModuleHSectionsEquiv S h W).surjective s
        -- a class with supports in `S` comes from `Z` if it restricts to zero on `W ∖ Z`
        obtain ⟨x, rfl⟩ :=
          (F.exact_supportedModuleHPresheafMap_app_supportedModuleHPresheaf_map hZS W n y).1 <|
            (F.supportedModuleHSectionsEquiv S h _).injective <| by
              rw [supportedModuleHSectionsEquiv_map, hy]
              exact ((mem_supportedSubmodule_iff _).1 s.property).trans (map_zero _).symm
        exact ⟨x, Subtype.ext hy⟩⟩

/-- The degenerate edge comparison enlarges the support from `Z` to `S` and then applies the
sheafification map. -/
@[simp]
lemma coe_supportedModuleHEdgeEquiv_apply (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q))
    (hZS : Z ≤ S) (W : Opens X) (x : F.supportedModuleH Z W n) :
    (F.supportedModuleHEdgeEquiv h hZS W x : (F.supportedModuleHSheaf S n).obj.obj (op W)) =
      F.supportedModuleHSectionsEquiv S h W ((F.supportedModuleHPresheafMap hZS n).app (op W) x) :=
  (rfl)

/-- The degenerate edge comparison `H_Zⁿ(W, F) ≃ₗ[R] Γ_Z(W, 𝓗_Sⁿ(F))` is compatible with
restriction to a smaller open `W' ≤ W`. -/
lemma coe_supportedModuleHEdgeEquiv_map (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q))
    (hZS : Z ≤ S) {W' W : Opens X} (hW : W' ≤ W) (x : F.supportedModuleH Z W n) :
    (F.supportedModuleHEdgeEquiv h hZS W'
        ((F.supportedModuleHPresheaf Z n).map (homOfLE hW).op x) :
        (F.supportedModuleHSheaf S n).obj.obj (op W')) =
      (F.supportedModuleHSheaf S n).obj.map (homOfLE hW).op
        (F.supportedModuleHEdgeEquiv h hZS W x) :=
  (F.coe_supportedModuleHEdgeEquiv_apply h hZS W' _).trans <|
    (congrArg (F.supportedModuleHSectionsEquiv S h W')
      congr($((F.supportedModuleHPresheafMap hZS n).naturality (homOfLE hW).op) x)).trans
        (F.supportedModuleHSectionsEquiv_map S h hW _)

/-- **Support truncation for closed subsets.** If the local cohomology sheaves `𝓗_S^q(F)` vanish
for all `q < n`, then for every closed `Z ≤ S` the cohomology modules `H_Z^q(W, F)` with supports
in `Z` vanish for all `q < n` and every open `W`. -/
theorem subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf_of_le
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) {q : ℕ} (hq : q < n)
    (W : Opens X) : Subsingleton (F.supportedModuleH Z W q) := by
  have : Subsingleton ((F.supportedModuleHPresheaf S q).obj (op W)) :=
    F.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf S h hq W
  exact (F.supportedModuleHPresheafMap_app_injective_of_isZero_supportedModuleHSheaf
    (fun i hi ↦ h i (hi.trans hq)) hZS W).subsingleton

/-- If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q < n`, then `𝓗_Z^q(F) = 0` for
all `q < n` and every closed `Z ≤ S`. -/
theorem isZero_supportedModuleHSheaf_of_isZero_supportedModuleHSheaf_of_le
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) {q : ℕ} (hq : q < n) :
    IsZero (F.supportedModuleHSheaf Z q) :=
  F.isZero_supportedModuleHSheaf_of_subsingleton Z fun W ↦
    F.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf_of_le h hZS hq W

/-- **Degenerate edge comparison on presheaves in degree zero.** If the local cohomology sheaves
`𝓗_S^q(F)` vanish for all `q < n`, then for every closed `Z ≤ S` the presheaf `W ↦ H_Zⁿ(W, F)` is
isomorphic to the presheaf `W ↦ Γ_Z(W, 𝓗_Sⁿ(F))` of sections of `𝓗_Sⁿ(F)` supported in `Z`, via
`CategoryTheory.Sheaf.supportedModuleHEdgeEquiv`. -/
def supportedModuleHPresheafIsoSupportedSubmodule
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) :
    F.supportedModuleHPresheaf Z n ≅
      ((F.supportedModuleHSheaf S n).supportedSubmoduleSheaf Z).obj :=
  NatIso.ofComponents (fun W ↦ (F.supportedModuleHEdgeEquiv h hZS W.unop).toModuleIso)
    fun {W₁ W₂} f ↦ by
      ext x
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      have hcomp : ∀ (W : (Opens X)ᵒᵖ) (y : F.supportedModuleH Z W.unop n),
          (F.supportedModuleHEdgeEquiv h hZS W.unop).toModuleIso.hom y =
            F.supportedModuleHEdgeEquiv h hZS W.unop y := fun _ _ ↦ by
        simp [LinearEquiv.toModuleIso_hom]
      refine Subtype.ext ?_
      refine (congrArg Subtype.val (hcomp W₂ _)).trans ?_
      refine (F.coe_supportedModuleHEdgeEquiv_map h hZS (leOfHom f.unop) x).trans ?_
      refine (congrArg ((F.supportedModuleHSheaf S n).obj.map f)
        (congrArg Subtype.val (hcomp W₁ x))).symm.trans ?_
      exact ((F.supportedModuleHSheaf S n).coe_supportedSubmodulePresheaf_map_apply Z f _).symm

/-- On sections over `W`, `CategoryTheory.Sheaf.supportedModuleHPresheafIsoSupportedSubmodule` acts
by `CategoryTheory.Sheaf.supportedModuleHEdgeEquiv`. -/
@[simp]
lemma supportedModuleHPresheafIsoSupportedSubmodule_hom_app_apply
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (W : (Opens X)ᵒᵖ)
    (x : F.supportedModuleH Z W.unop n) :
    (F.supportedModuleHPresheafIsoSupportedSubmodule h hZS).hom.app W x =
      F.supportedModuleHEdgeEquiv h hZS W.unop x :=
  (rfl)

/-- On supported sections over `W`, the inverse of
`CategoryTheory.Sheaf.supportedModuleHPresheafIsoSupportedSubmodule` acts by the inverse of
`CategoryTheory.Sheaf.supportedModuleHEdgeEquiv`. -/
@[simp]
lemma supportedModuleHPresheafIsoSupportedSubmodule_inv_app_apply
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (W : (Opens X)ᵒᵖ)
    (s : (F.supportedModuleHSheaf S n).supportedSubmodule Z W.unop) :
    (F.supportedModuleHPresheafIsoSupportedSubmodule h hZS).inv.app W s =
      (F.supportedModuleHEdgeEquiv h hZS W.unop).symm s :=
  (rfl)

/-- If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q < n`, then for every closed
`Z ≤ S` the presheaf `W ↦ H_Zⁿ(W, F)` of cohomology with supports in `Z` is already a sheaf. -/
theorem isSheaf_supportedModuleHPresheaf_of_isZero_supportedModuleHSheaf_of_le
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) :
    (F.supportedModuleHPresheaf Z n).IsSheaf :=
  (Presheaf.isSheaf_of_iso_iff (F.supportedModuleHPresheafIsoSupportedSubmodule h hZS)).2
    ((F.supportedModuleHSheaf S n).supportedSubmoduleSheaf Z).property

end edge

section higherEdge

variable {S} {Z : Closeds X}

/-- **Degenerate edge comparison for `n = 0`.** If the local cohomology sheaves `𝓗_S^{q+1}(F)`
vanish for all `q < j`, then for every closed `Z ≤ S` the inclusion `Γ_S(F) ⟶ F` induces an
isomorphism of presheaves `H_Z^j(-, Γ_S(F)) ≅ H_Z^j(-, F)`. -/
theorem isIso_supportedModuleHPresheafFunctor_map_supportedSubmoduleι {j : ℕ}
    (h : ∀ q < j, IsZero (F.supportedModuleHSheaf S (q + 1))) (hZS : Z ≤ S) :
    IsIso ((supportedModuleHPresheafFunctor Z j).map (F.supportedSubmoduleι S)) := by
  induction j generalizing F with
  | zero =>
    have : IsIso ((supportedSubmoduleFunctor Z).map (F.supportedSubmoduleι S)).hom :=
      (ObjectProperty.isIso_hom_iff _).2 (F.isIso_supportedSubmoduleFunctor_map_ι hZS)
    rw [(Iso.eq_comp_inv _).2
      (supportedModuleHPresheafZeroIso_hom_naturality Z (F.supportedSubmoduleι S))]
    exact IsIso.comp_isIso' (IsIso.comp_isIso' (Iso.isIso_hom _) ‹_›) (Iso.isIso_inv _)
  | succ j ih =>
    -- embed `F` into an injective sheaf `F₂ = I(F)` with quotient `F₃`; as `𝓗_S¹(F) = 0`,
    -- applying `Γ_S` gives a short exact sequence `Γ_S(T)`
    let T := TauCeti.injectiveCokernelSequence F
    have hT : T.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
    have : TopCat.Presheaf.IsFlasque T.X₂.obj := isFlasque_of_injective_moduleCat _
    let T' := T.map (supportedSubmoduleFunctor S)
    have hT' : T'.ShortExact := shortExact_map_supportedSubmoduleFunctor S hT (h 0 (by omega))
    have : TopCat.Presheaf.IsFlasque T'.X₂.obj := isFlasque_supportedSubmoduleSheaf T.X₂ S
    -- the inclusions `Γ_S(Fᵢ) ⟶ Fᵢ` form a morphism of short exact sequences `Γ_S(T) ⟶ T`
    let φ : T' ⟶ T :=
      { τ₁ := T.X₁.supportedSubmoduleι S
        τ₂ := T.X₂.supportedSubmoduleι S
        τ₃ := T.X₃.supportedSubmoduleι S
        comm₁₂ := (supportedSubmoduleFunctor_map_ι S T.f).symm
        comm₂₃ := (supportedSubmoduleFunctor_map_ι S T.g).symm }
    -- transfer the degree-`j` isomorphisms on `X₂` and `X₃` to degree `j + 1` on `X₁`
    have : IsIso ((supportedModuleHPresheafFunctor Z j).map φ.τ₂) :=
      ih T.X₂ fun q _ ↦ isZero_supportedModuleHSheaf_succ_of_isFlasque S T.X₂ q
    have : IsIso ((supportedModuleHPresheafFunctor Z j).map φ.τ₃) :=
      ih T.X₃ fun q hq ↦ isZero_supportedModuleHSheaf_X₃_of_shortExact S hT (h (q + 1) (by omega))
    exact isIso_supportedModuleHPresheafFunctor_map_τ₁_succ Z hT' hT φ j

/-- If the local cohomology sheaves `𝓗_S^{q+1}(F)` vanish for all `q < j`, then for every closed
`Z ≤ S` the inclusion `Γ_S(F) ⟶ F` induces bijections `H_Z^j(W, Γ_S(F)) ⟶ H_Z^j(W, F)`. -/
theorem bijective_postcomp_mk₀_supportedSubmoduleι {j : ℕ}
    (h : ∀ q < j, IsZero (F.supportedModuleHSheaf S (q + 1))) (hZS : Z ≤ S) (W : Opens X) :
    Function.Bijective ((Ext.mk₀ (F.supportedSubmoduleι S)).postcomp _ (add_zero j) :
      (F.supportedSubmoduleSheaf S).supportedModuleH Z W j → F.supportedModuleH Z W j) := by
  have := F.isIso_supportedModuleHPresheafFunctor_map_supportedSubmoduleι h hZS
  have hbij := (ConcreteCategory.isIso_iff_bijective
    (((supportedModuleHPresheafFunctor Z j).map (F.supportedSubmoduleι S)).app (op W))).1
    inferInstance
  rwa [funext (supportedModuleHPresheafFunctor_map_app_apply Z j _ (op W))] at hbij

/-- If the local cohomology sheaves `𝓗_S^{q+1}(F)` vanish for all `q < j`, then for every closed
`Z ≤ S` the inclusion `Γ_S(F) ⟶ F` induces an isomorphism `𝓗_Z^j(Γ_S(F)) ≅ 𝓗_Z^j(F)`. -/
theorem isIso_supportedModuleHSheafFunctor_map_supportedSubmoduleι {j : ℕ}
    (h : ∀ q < j, IsZero (F.supportedModuleHSheaf S (q + 1))) (hZS : Z ≤ S) :
    IsIso ((supportedModuleHSheafFunctor Z j).map (F.supportedSubmoduleι S)) := by
  have := F.isIso_supportedModuleHPresheafFunctor_map_supportedSubmoduleι h hZS
  exact (presheafToSheaf _ _).map_isIso
    ((supportedModuleHPresheafFunctor Z j).map (F.supportedSubmoduleι S))

/-- The base case `n = 1` of the degenerate edge comparison in positive degrees, for `Γ_S(F)`
flasque and `𝓗_S^{q+2}(F) = 0` for `q < j + 1`: `H_Z^k(-, F) ≅ H_Z^{j+1}(-, 𝓗_S¹(F))` for
`k = j + 2`. -/
private def supportedModuleHPresheafEdgeIsoOne
    [TopCat.Presheaf.IsFlasque (F.supportedSubmoduleSheaf S).obj] {j k : ℕ}
    (h : ∀ q < j + 1, IsZero (F.supportedModuleHSheaf S (q + 2))) (hZS : Z ≤ S)
    (hk : j + 1 + 1 = k) :
    F.supportedModuleHPresheaf Z k ≅
      (F.supportedModuleHSheaf S 1).supportedModuleHPresheaf Z (j + 1) :=
  -- embed `F` into an injective sheaf `F₂` with quotient `F₃`
  let T := TauCeti.injectiveCokernelSequence F
  have hT : T.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
  have : TopCat.Presheaf.IsFlasque T.X₂.obj := isFlasque_of_injective_moduleCat _
  -- `H_Z^{j+1}(-, F₃) ≅ H_Z^{j+2}(-, F)` by the connecting morphism
  have := isIso_supportedModuleHPresheafPostcomp_extClass Z hT hk
  -- `H_Z^{j+1}(-, Γ_S(F₃)) ≅ H_Z^{j+1}(-, F₃)`, since `𝓗_S^{q+1}(F₃) = 0` for `q < j + 1`
  have := T.X₃.isIso_supportedModuleHPresheafFunctor_map_supportedSubmoduleι
    (fun q hq ↦ isZero_supportedModuleHSheaf_X₃_of_shortExact S hT (h q hq)) hZS
  -- `Γ_S(F₃) ⟶ coker(Γ_S(F₂) ⟶ Γ_S(F₃))` has flasque kernel, the image of `Γ_S(F₂)`
  let E := T.map (supportedSubmoduleFunctor S)
  have := hT.mono_f
  have hE : E.Exact := exact_map_supportedSubmoduleFunctor S hT.exact
  have : Mono E.f := mono_supportedSubmoduleFunctor_map S T.f
  have : TopCat.Presheaf.IsFlasque E.X₁.obj := ‹_›
  have : TopCat.Presheaf.IsFlasque E.X₂.obj := isFlasque_supportedSubmoduleSheaf T.X₂ S
  have : TopCat.Presheaf.IsFlasque (Limits.image E.g).obj :=
    hE.shortExact_factorThruImage.isFlasque_X₃_of_isFlasque
  have := isIso_supportedModuleHPresheafFunctor_map_g Z
    (ShortComplex.shortExact_image_ι_cokernel_π E.g) j
  (asIso (supportedModuleHPresheafPostcomp Z hT.extClass hk)).symm ≪≫
    (asIso ((supportedModuleHPresheafFunctor Z (j + 1)).map
      (T.X₃.supportedSubmoduleι S))).symm ≪≫
    asIso ((supportedModuleHPresheafFunctor Z (j + 1)).map (cokernel.π E.g)) ≪≫
    (supportedModuleHPresheafFunctor Z (j + 1)).mapIso
      (supportedModuleHSheafOneIsoCokernel S hT).symm

/-- The dimension-shifting form of the degenerate edge comparison in positive degrees: if `Γ_S(F)`
is flasque and `𝓗_S^{q+1}(F) = 0` for `q < k` with `q ≠ m`, then
`H_Z^k(-, F) ≅ H_Z^{j+1}(-, 𝓗_S^{m+1}(F))` for `k = m + 1 + (j + 1)`. -/
private def supportedModuleHPresheafEdgeIsoSucc (hZS : Z ≤ S) :
    ∀ (F : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) (m : ℕ)
      [TopCat.Presheaf.IsFlasque (F.supportedSubmoduleSheaf S).obj] {j k : ℕ}
      (_ : ∀ q < k, q ≠ m → IsZero (F.supportedModuleHSheaf S (q + 1)))
      (_ : m + 1 + (j + 1) = k),
      F.supportedModuleHPresheaf Z k ≅
        (F.supportedModuleHSheaf S (m + 1)).supportedModuleHPresheaf Z (j + 1)
  | F, 0, _, _, _, h, hk =>
    supportedModuleHPresheafEdgeIsoOne F (fun q hq ↦ h (q + 1) (by omega) (by omega)) hZS
      (by omega)
  | F, m + 1, _, j, k, h, hk =>
    -- embed `F` into an injective sheaf `F₂` with quotient `F₃`
    let T := TauCeti.injectiveCokernelSequence F
    have hT : T.ShortExact := TauCeti.injectiveCokernelSequence_shortExact F
    have : TopCat.Presheaf.IsFlasque T.X₂.obj := isFlasque_of_injective_moduleCat _
    -- `Γ_S(F₃)` is flasque, as the quotient of the flasque sheaf `Γ_S(F₂)` by `Γ_S(F)`
    have : TopCat.Presheaf.IsFlasque (T.X₃.supportedSubmoduleSheaf S).obj :=
      isFlasque_supportedSubmoduleSheaf_X₃_of_shortExact S hT (h 0 (by omega) (by omega))
    -- `H_Z^{k-1}(-, F₃) ≅ H_Z^k(-, F)` and `𝓗_S^{m+1}(F₃) ≅ 𝓗_S^{m+2}(F)` by the connecting
    -- morphisms
    have hk' : m + 1 + j + 1 + 1 = k := by omega
    have := isIso_supportedModuleHPresheafPostcomp_extClass Z hT hk'
    have := isIso_supportedModuleHSheafδ_succ S hT m
    (asIso (supportedModuleHPresheafPostcomp Z hT.extClass hk')).symm ≪≫
      supportedModuleHPresheafEdgeIsoSucc hZS T.X₃ m (k := m + 1 + j + 1)
        (fun q hq hqm ↦
          isZero_supportedModuleHSheaf_X₃_of_shortExact S hT (h (q + 1) (by omega) (by omega)))
        (by omega) ≪≫
      (supportedModuleHPresheafFunctor Z (j + 1)).mapIso
        (asIso (supportedModuleHSheafδ S hT (m + 1)))

/-- The degenerate edge comparison for `n = 0` in positive degrees: if `𝓗_S^{q+1}(F) = 0` for
`q < j + 1`, then `H_Z^k(-, F) ≅ H_Z^{j+1}(-, 𝓗_S⁰(F))` for `k = j + 1`, through
`H_Z^{j+1}(-, Γ_S(F))` and `𝓗_S⁰(F) ≅ Γ_S(F)`. -/
private def supportedModuleHPresheafEdgeIsoOfIsZeroSucc {j k : ℕ}
    (h : ∀ q < j + 1, IsZero (F.supportedModuleHSheaf S (q + 1))) (hZS : Z ≤ S)
    (hk : j + 1 = k) :
    F.supportedModuleHPresheaf Z k ≅
      (F.supportedModuleHSheaf S 0).supportedModuleHPresheaf Z (j + 1) :=
  have := F.isIso_supportedModuleHPresheafFunctor_map_supportedSubmoduleι h hZS
  eqToIso (congrArg (F.supportedModuleHPresheaf Z) hk.symm) ≪≫
    (asIso ((supportedModuleHPresheafFunctor Z (j + 1)).map (F.supportedSubmoduleι S))).symm ≪≫
    (supportedModuleHPresheafFunctor Z (j + 1)).mapIso (F.supportedModuleHSheafZeroIso S).symm

variable {n : ℕ}

/-- The degenerate edge comparison in degree zero, `H_Zⁿ(-, F) ≅ H_Z⁰(-, 𝓗_Sⁿ(F))`, as an
isomorphism of presheaves: `CategoryTheory.Sheaf.supportedModuleHPresheafIsoSupportedSubmodule`
followed by the inverse of `CategoryTheory.Sheaf.supportedModuleHPresheafZeroIso`. -/
private def supportedModuleHPresheafEdgeIsoZero
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) :
    F.supportedModuleHPresheaf Z n ≅ (F.supportedModuleHSheaf S n).supportedModuleHPresheaf Z 0 :=
  F.supportedModuleHPresheafIsoSupportedSubmodule h hZS ≪≫
    ((F.supportedModuleHSheaf S n).supportedModuleHPresheafZeroIso Z).symm

/-- **Degenerate edge comparison.** If the local cohomology sheaves `𝓗_S^q(F)` vanish for all
`q ≤ k` with `q ≠ n` (where `n + j = k`), then for every closed `Z ≤ S` the presheaf
`W ↦ H_Z^k(W, F)` of cohomology with supports in `Z` is isomorphic as a presheaf of `R`-modules to
`W ↦ H_Z^j(W, 𝓗_Sⁿ(F))`.

In degree `j = 0` this is `CategoryTheory.Sheaf.supportedModuleHEdgeEquiv`
(`CategoryTheory.Sheaf.supportedModuleHZeroEquiv_supportedModuleHPresheafEdgeIso_hom_app`). -/
def supportedModuleHPresheafEdgeIso {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (hk : n + j = k) :
    F.supportedModuleHPresheaf Z k ≅ (F.supportedModuleHSheaf S n).supportedModuleHPresheaf Z j :=
  match n, j, h, hk with
  | n, 0, h, hk => eqToIso (congrArg (F.supportedModuleHPresheaf Z) hk.symm) ≪≫
      supportedModuleHPresheafEdgeIsoZero (n := n) F (fun q hq ↦ h q (by omega) hq.ne) hZS
  | 0, j + 1, h, hk =>
    supportedModuleHPresheafEdgeIsoOfIsZeroSucc F
      (fun q hq ↦ h (q + 1) (by omega) (by omega)) hZS (by omega)
  | m + 1, j + 1, h, hk =>
    have := F.isFlasque_supportedSubmoduleSheaf_obj_of_isZero S (h 0 (by omega) (by omega))
    supportedModuleHPresheafEdgeIsoSucc hZS F m
      (fun q hq hqm ↦ h (q + 1) (by omega) (by omega)) hk

/-- In degree zero, the degenerate edge comparison `H_Zⁿ(W, F) ≅ H_Z⁰(W, 𝓗_Sⁿ(F))` is
`CategoryTheory.Sheaf.supportedModuleHEdgeEquiv`, through
`H_Z⁰(W, 𝓗_Sⁿ(F)) ≃ₗ[R] Γ_Z(W, 𝓗_Sⁿ(F))`. -/
@[simp]
lemma supportedModuleHZeroEquiv_supportedModuleHPresheafEdgeIso_hom_app
    (h : ∀ q ≤ n, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (W : Opens X)
    (x : F.supportedModuleH Z W n) :
    (F.supportedModuleHSheaf S n).supportedModuleHZeroEquiv Z W
        ((F.supportedModuleHPresheafEdgeIso h hZS (add_zero n)).hom.app (op W) x) =
      F.supportedModuleHEdgeEquiv (fun q hq ↦ h q hq.le hq.ne) hZS W x := by
  simp only [supportedModuleHPresheafEdgeIso, supportedModuleHPresheafEdgeIsoZero, eqToIso_refl,
    Iso.refl_trans, Iso.trans_hom, Iso.symm_hom]
  rw [supportedModuleHPresheaf_comp_app_apply,
    supportedModuleHPresheafIsoSupportedSubmodule_hom_app_apply,
    supportedModuleHPresheafZeroIso_inv_app_apply, LinearEquiv.apply_symm_apply]

/-- **Degenerate edge comparison on sections.** If the local cohomology sheaves `𝓗_S^q(F)` vanish
for all `q ≤ k` with `q ≠ n` (where `n + j = k`), then for every closed `Z ≤ S` and open `W`,
`H_Z^k(W, F)` is `R`-linearly equivalent to `H_Z^j(W, 𝓗_Sⁿ(F))`. -/
def supportedModuleHHigherEdgeEquiv {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (W : Opens X)
    (hk : n + j = k) :
    F.supportedModuleH Z W k ≃ₗ[R] (F.supportedModuleHSheaf S n).supportedModuleH Z W j :=
  ((F.supportedModuleHPresheafEdgeIso h hZS hk).app (op W)).toLinearEquiv

/-- Evaluating `CategoryTheory.Sheaf.supportedModuleHHigherEdgeEquiv` applies the forward direction
of `CategoryTheory.Sheaf.supportedModuleHPresheafEdgeIso` on `W`. -/
@[simp]
lemma supportedModuleHHigherEdgeEquiv_apply {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (W : Opens X)
    (hk : n + j = k) (x : F.supportedModuleH Z W k) :
    F.supportedModuleHHigherEdgeEquiv h hZS W hk x =
      (F.supportedModuleHPresheafEdgeIso h hZS hk).hom.app (op W) x :=
  (rfl)

/-- Evaluating the inverse of `CategoryTheory.Sheaf.supportedModuleHHigherEdgeEquiv` applies the
inverse of `CategoryTheory.Sheaf.supportedModuleHPresheafEdgeIso` on `W`. -/
@[simp]
lemma supportedModuleHHigherEdgeEquiv_symm_apply {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (W : Opens X)
    (hk : n + j = k) (y : (F.supportedModuleHSheaf S n).supportedModuleH Z W j) :
    (F.supportedModuleHHigherEdgeEquiv h hZS W hk).symm y =
      (F.supportedModuleHPresheafEdgeIso h hZS hk).inv.app (op W) y :=
  (rfl)

/-- The degenerate edge comparison `H_Z^{n+j}(W, F) ≃ₗ[R] H_Z^j(W, 𝓗_Sⁿ(F))` is compatible with
restriction to a smaller open `W' ≤ W`. -/
lemma supportedModuleHHigherEdgeEquiv_map {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S)
    {W' W : Opens X} (hW : W' ≤ W) (hk : n + j = k) (x : F.supportedModuleH Z W k) :
    F.supportedModuleHHigherEdgeEquiv h hZS W' hk
        ((F.supportedModuleHPresheaf Z k).map (homOfLE hW).op x) =
      ((F.supportedModuleHSheaf S n).supportedModuleHPresheaf Z j).map (homOfLE hW).op
        (F.supportedModuleHHigherEdgeEquiv h hZS W hk x) := by
  refine (F.supportedModuleHHigherEdgeEquiv_apply h hZS W' hk _).trans ?_
  rw [supportedModuleHHigherEdgeEquiv_apply]
  have h1 := ModuleCat.comp_apply ((F.supportedModuleHPresheaf Z k).map (homOfLE hW).op)
    ((F.supportedModuleHPresheafEdgeIso h hZS hk).hom.app (op W')) x
  have h2 := congr($((F.supportedModuleHPresheafEdgeIso h hZS hk).hom.naturality (homOfLE hW).op) x)
  have h3 := ModuleCat.comp_apply ((F.supportedModuleHPresheafEdgeIso h hZS hk).hom.app (op W))
    (((F.supportedModuleHSheaf S n).supportedModuleHPresheaf Z j).map (homOfLE hW).op) x
  exact h1.symm.trans (h2.trans h3)

/-- **Degenerate edge comparison for local cohomology sheaves.** If the local cohomology sheaves
`𝓗_S^q(F)` vanish for all `q ≤ k` with `q ≠ n` (where `n + j = k`), then for every closed `Z ≤ S`,
`𝓗_Z^k(F) ≅ 𝓗_Z^j(𝓗_Sⁿ(F))` as sheaves of `R`-modules. -/
def supportedModuleHSheafEdgeIso {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (hk : n + j = k) :
    F.supportedModuleHSheaf Z k ≅ (F.supportedModuleHSheaf S n).supportedModuleHSheaf Z j :=
  (presheafToSheaf _ _).mapIso (F.supportedModuleHPresheafEdgeIso h hZS hk)

/-- The sheaf-level degenerate edge comparison is induced by the presheaf comparison through
sheafification. -/
@[reassoc]
lemma toSheafify_supportedModuleHSheafEdgeIso_hom {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (hk : n + j = k) :
    toSheafify (Opens.grothendieckTopology X) (F.supportedModuleHPresheaf Z k) ≫
        (F.supportedModuleHSheafEdgeIso h hZS hk).hom.hom =
      (F.supportedModuleHPresheafEdgeIso h hZS hk).hom ≫
        toSheafify (Opens.grothendieckTopology X)
          ((F.supportedModuleHSheaf S n).supportedModuleHPresheaf Z j) :=
  (toSheafify_naturality _ _).symm

/-- The inverse of the sheaf-level degenerate edge comparison is induced by the inverse presheaf
comparison through sheafification. -/
@[reassoc]
lemma toSheafify_supportedModuleHSheafEdgeIso_inv {j k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S) (hk : n + j = k) :
    toSheafify (Opens.grothendieckTopology X)
        ((F.supportedModuleHSheaf S n).supportedModuleHPresheaf Z j) ≫
        (F.supportedModuleHSheafEdgeIso h hZS hk).inv.hom =
      (F.supportedModuleHPresheafEdgeIso h hZS hk).inv ≫
        toSheafify (Opens.grothendieckTopology X) (F.supportedModuleHPresheaf Z k) :=
  (toSheafify_naturality _ _).symm

/-- If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q ≤ k` with `q ≠ n` and `𝓗_Sⁿ(F)`
is flasque, then `H_Z^k(W, F) = 0` for `k ≠ n`, every closed `Z ≤ S`, and every open `W`. -/
theorem subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf_of_isFlasque {k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q))
    [TopCat.Presheaf.IsFlasque (F.supportedModuleHSheaf S n).obj] (hZS : Z ≤ S)
    (hk : k ≠ n) (W : Opens X) : Subsingleton (F.supportedModuleH Z W k) := by
  rcases lt_or_gt_of_ne hk with hkn | hkn
  · exact F.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf_of_le (n := k + 1)
      (fun q hq ↦ h q (by omega) (by omega)) hZS (Nat.lt_succ_self k) W
  · exact (F.supportedModuleHHigherEdgeEquiv (j := k - n - 1 + 1) h hZS W
      (by omega)).injective.subsingleton

/-- If the local cohomology sheaves `𝓗_S^q(F)` vanish for all `q ≤ k` with `q ≠ n` and `𝓗_Sⁿ(F)`
is flasque, then `𝓗_Z^k(F) = 0` for `k ≠ n` and every closed `Z ≤ S`. -/
theorem isZero_supportedModuleHSheaf_of_isZero_supportedModuleHSheaf_of_isFlasque {k : ℕ}
    (h : ∀ q ≤ k, q ≠ n → IsZero (F.supportedModuleHSheaf S q))
    [TopCat.Presheaf.IsFlasque (F.supportedModuleHSheaf S n).obj] (hZS : Z ≤ S)
    (hk : k ≠ n) : IsZero (F.supportedModuleHSheaf Z k) :=
  F.isZero_supportedModuleHSheaf_of_subsingleton Z fun W ↦
    F.subsingleton_supportedModuleH_of_isZero_supportedModuleHSheaf_of_isFlasque h hZS hk W

end higherEdge

end

section gluing

open TopologicalSpace.Opens

variable {S} {Z : Closeds X} {n : ℕ}

/-- Degree-`n` classes with support in `Z` glue uniquely when the local
cohomology with support in `S` vanishes below `n`. -/
theorem existsUnique_supportedModuleH_gluing
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S)
    {ι : Type*} (U : ι → Opens X)
    (s : ∀ i, (F.supportedModuleHPresheaf Z n).obj (op (U i)))
    (hs : TopCat.Presheaf.IsCompatible (F.supportedModuleHPresheaf Z n) U s) :
    ∃! t : (F.supportedModuleHPresheaf Z n).obj (op (iSup U)),
      TopCat.Presheaf.IsGluing (F.supportedModuleHPresheaf Z n) U s t :=
  TopCat.Presheaf.IsSheaf.isSheafUniqueGluing
    (F.isSheaf_supportedModuleHPresheaf_of_isZero_supportedModuleHSheaf_of_le h hZS) U s hs

/-- Two supported classes in the first possible degree are equal if their restrictions to
an open cover are equal. -/
theorem supportedModuleH_ext_of_locally_eq
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q)) (hZS : Z ≤ S)
    {ι : Type*} (U : ι → Opens X)
    (s t : (F.supportedModuleHPresheaf Z n).obj (op (iSup U)))
    (hst : ∀ i, (F.supportedModuleHPresheaf Z n).map (Opens.leISup U i).op s =
      (F.supportedModuleHPresheaf Z n).map (Opens.leISup U i).op t) : s = t := by
  have hsh : (F.supportedModuleHPresheaf Z n).IsSheaf :=
    F.isSheaf_supportedModuleHPresheaf_of_isZero_supportedModuleHSheaf_of_le h hZS
  exact TopCat.Sheaf.eq_of_locally_eq
    ⟨F.supportedModuleHPresheaf Z n, hsh⟩ U s t hst

/-- Enlarging the support of a gluing gives the gluing of the enlarged local classes. -/
theorem supportedModuleH_map_gluing
    (h : ∀ q < n, IsZero (F.supportedModuleHSheaf S q))
    {Z' : Closeds X} (hZZ' : Z ≤ Z') (hZ'S : Z' ≤ S)
    {ι : Type*} (U : ι → Opens X)
    (s : ∀ i, (F.supportedModuleHPresheaf Z n).obj (op (U i)))
    (t : (F.supportedModuleHPresheaf Z n).obj (op (iSup U)))
    (t' : (F.supportedModuleHPresheaf Z' n).obj (op (iSup U)))
    (ht : TopCat.Presheaf.IsGluing (F.supportedModuleHPresheaf Z n) U s t)
    (ht' : ∀ i, (F.supportedModuleHPresheaf Z' n).map (Opens.leISup U i).op t' =
      (F.supportedModuleHPresheafMap hZZ' n).app (op (U i)) (s i)) :
    (F.supportedModuleHPresheafMap hZZ' n).app (op (iSup U)) t = t' := by
  apply F.supportedModuleH_ext_of_locally_eq h hZ'S U
  intro i
  rw [ht' i]
  exact congr($((F.supportedModuleHPresheafMap hZZ' n).naturality
    (Opens.leISup U i).op) t) |>.symm.trans
      (congrArg ((F.supportedModuleHPresheafMap hZZ' n).app (op (U i))) (ht i))

end gluing

end CategoryTheory.Sheaf
