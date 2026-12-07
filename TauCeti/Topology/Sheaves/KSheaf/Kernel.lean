/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Topology.Sheaves.KPresheaf
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import TauCeti.Topology.Sets.Compacts

/-!
# Kernels and cokernels of K-presheaves and the colimit axiom

The third K-sheaf axiom asks that the value `F(K)` of a K-presheaf on a compact set `K` be the
colimit of its values over the compact neighbourhoods of `K`
(`TopCat.KPresheaf.coconeOfCompacts`). In an abelian category whose filtered colimits are exact,
this axiom passes to kernels and cokernels of morphisms of K-presheaves: kernels and cokernels in
the functor category are computed objectwise, and the colimit over the compact neighbourhoods of
`K`, which is filtered, commutes with them.

These are the colimit axioms needed to apply stalkwise vanishing theorems to the kernel and the
cokernel of a morphism of K-presheaves, for instance to compare compact-cover Čech cohomology
along a morphism which is an isomorphism on stalks.

## Main results

* `TopCat.KPresheaf.nonempty_isColimit_coconeOfCompacts_kernel`: the kernel of a morphism of
  K-presheaves satisfying the colimit axiom satisfies it.
* `TopCat.KPresheaf.nonempty_isColimit_coconeOfCompacts_cokernel`: so does the cokernel.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), arXiv:1309.2370v6, Appendix A.1,
  Definition A.1.4.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace

universe w v u

namespace TopCat.KPresheaf

variable {X : TopCat.{w}} [T2Space X] [WeaklyLocallyCompactSpace X]
  {C : Type u} [Category.{v} C] [Abelian C] [HasFilteredColimitsOfSize.{w, w} C]
  [AB5OfSize.{w, w} C] {F G : KPresheaf C X} (α : F ⟶ G) (K : Compacts X)

/-- Restriction to the compact neighbourhoods of `K` followed by the colimit over them. -/
private noncomputable abbrev colimNhds (K : Compacts X) : KPresheaf C X ⥤ C :=
  (Functor.whiskeringLeft _ _ C).obj (Set.mono_coe K.compactNhds).functor.op ⋙ colim

/-- Restricting to the compact neighbourhoods of `K` and taking the colimit preserves finite
limits, since the compact neighbourhoods of `K` form a filtered family. -/
private lemma preservesFiniteLimits_colimNhds : PreservesFiniteLimits (colimNhds (C := C) K) := by
  have : PreservesFiniteLimits
      ((Functor.whiskeringLeft _ _ C).obj (Set.mono_coe K.compactNhds).functor.op) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact comp_preservesFiniteLimits _ _

omit [AB5OfSize.{w, w} C] in
/-- Restricting to the compact neighbourhoods of `K` and taking the colimit preserves finite
colimits. -/
private lemma preservesFiniteColimits_colimNhds :
    PreservesFiniteColimits (colimNhds (C := C) K) := by
  have : PreservesFiniteColimits
      ((Functor.whiskeringLeft _ _ C).obj (Set.mono_coe K.compactNhds).functor.op) :=
    ⟨fun _ _ _ ↦ inferInstance⟩
  exact comp_preservesFiniteColimits _ _

/-- The comparison maps from the colimits over the compact neighbourhoods of `K` to the values
at `K`, on the three terms of a short complex of K-presheaves. -/
private noncomputable def colimNhdsHom (S : ShortComplex (KPresheaf C X)) :
    S.map (colimNhds K) ⟶ S.map ((evaluation _ C).obj (op K)) where
  τ₁ := colimit.desc _ (S.X₁.coconeOfCompacts K)
  τ₂ := colimit.desc _ (S.X₂.coconeOfCompacts K)
  τ₃ := colimit.desc _ (S.X₃.coconeOfCompacts K)
  comm₁₂ := colimit.hom_ext fun L ↦ by simp [coconeOfCompacts]
  comm₂₃ := colimit.hom_ext fun L ↦ by simp [coconeOfCompacts]

omit [Abelian C] [AB5OfSize.{w, w} C] in
/-- The comparison map from the colimit over the compact neighbourhoods of `K` is an isomorphism
for a K-presheaf satisfying the colimit axiom at `K`. -/
private lemma isIso_colimit_desc {P : KPresheaf C X}
    (hP : Nonempty (IsColimit (P.coconeOfCompacts K))) :
    IsIso (colimit.desc _ (P.coconeOfCompacts K)) :=
  inferInstanceAs (IsIso ((colimit.isColimit _).coconePointUniqueUpToIso hP.some).hom)

/-- **The colimit axiom passes to kernels.** If `F(K)` is the colimit of the values of `F` over
the compact neighbourhoods of `K`, and likewise for `G`, then the same holds for the kernel of a
morphism `α : F ⟶ G`, in an abelian category with exact filtered colimits. -/
theorem nonempty_isColimit_coconeOfCompacts_kernel
    (hF : Nonempty (IsColimit (F.coconeOfCompacts K)))
    (hG : Nonempty (IsColimit (G.coconeOfCompacts K))) :
    Nonempty (IsColimit ((kernel α).coconeOfCompacts K)) := by
  -- compare the left exact sequences `0 ⟶ ker α ⟶ F ⟶ G` after the colimit and at `K`
  let S := ShortComplex.kernelSequence α
  let φ := colimNhdsHom K S
  have := preservesFiniteLimits_colimNhds (C := C) K
  have := preservesFiniteColimits_colimNhds (C := C) K
  have : IsIso φ.τ₂ := isIso_colimit_desc K hF
  have : IsIso φ.τ₃ := isIso_colimit_desc K hG
  have : Mono (S.map (colimNhds K)).f := (colimNhds K).map_mono (kernel.ι α)
  have : Mono (S.map ((evaluation _ C).obj (op K))).f :=
    ((evaluation _ C).obj (op K)).map_mono (kernel.ι α)
  have : Mono φ.τ₁ := mono_of_mono_fac φ.comm₁₂
  have : Epi φ.τ₁ := ShortComplex.epi_of_mono_of_epi_of_mono φ
    ((ShortComplex.kernelSequence_exact α).map (colimNhds K)) inferInstance inferInstance
    inferInstance
  have : IsIso φ.τ₁ := isIso_of_mono_of_epi _
  exact ⟨@IsColimit.ofPointIso _ _ _ _ _ _ _ (colimit.isColimit _) this⟩

/-- **The colimit axiom passes to cokernels.** If `F(K)` is the colimit of the values of `F` over
the compact neighbourhoods of `K`, and likewise for `G`, then the same holds for the cokernel of a
morphism `α : F ⟶ G`, in an abelian category with exact filtered colimits. -/
theorem nonempty_isColimit_coconeOfCompacts_cokernel
    (hF : Nonempty (IsColimit (F.coconeOfCompacts K)))
    (hG : Nonempty (IsColimit (G.coconeOfCompacts K))) :
    Nonempty (IsColimit ((cokernel α).coconeOfCompacts K)) := by
  -- compare the right exact sequences `F ⟶ G ⟶ coker α ⟶ 0` after the colimit and at `K`
  let S := ShortComplex.cokernelSequence α
  let φ := colimNhdsHom K S
  have := preservesFiniteLimits_colimNhds (C := C) K
  have := preservesFiniteColimits_colimNhds (C := C) K
  have : IsIso φ.τ₁ := isIso_colimit_desc K hF
  have : IsIso φ.τ₂ := isIso_colimit_desc K hG
  have : Epi (S.map (colimNhds K)).g := (colimNhds K).map_epi (cokernel.π α)
  have : Epi (S.map ((evaluation _ C).obj (op K))).g :=
    ((evaluation _ C).obj (op K)).map_epi (cokernel.π α)
  have : Epi φ.τ₃ := epi_of_epi_fac φ.comm₂₃.symm
  have : Mono φ.τ₃ := ShortComplex.mono_of_epi_of_epi_of_mono φ
    ((ShortComplex.cokernelSequence_exact α).map ((evaluation _ C).obj (op K))) inferInstance
    inferInstance inferInstance
  have : IsIso φ.τ₃ := isIso_of_mono_of_epi _
  exact ⟨@IsColimit.ofPointIso _ _ _ _ _ _ _ (colimit.isColimit _) this⟩

end TopCat.KPresheaf
