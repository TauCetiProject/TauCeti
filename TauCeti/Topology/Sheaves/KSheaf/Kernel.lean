/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.Topology.Sheaves.KPresheaf
public import TauCeti.Topology.Sets.Compacts
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Kernels and cokernels of K-presheaves and the colimit axiom

The third K-sheaf axiom asks that the value `F(K)` of a K-presheaf on a compact set `K` be the
colimit of its values over the compact neighbourhoods of `K`
(`TopCat.KPresheaf.coconeOfCompacts`). The colimit over the compact neighbourhoods of `K`, as a
functor on K-presheaves, is `TopCat.KPresheaf.colimNhds`, and the comparison maps of the third
K-sheaf axiom on the three terms of a short complex form the morphism of short complexes
`TopCat.KPresheaf.colimNhdsHom`.

In an abelian category, kernels and cokernels in the functor category are computed objectwise, and
the colimit over the compact neighbourhoods of `K`, which is filtered, is right exact; it is also
left exact when filtered colimits are exact. So the colimit axiom passes to cokernels of morphisms
of K-presheaves, and, when filtered colimits are exact, to kernels.

These are the colimit axioms needed to apply stalkwise vanishing theorems to the kernel and the
cokernel of a morphism of K-presheaves, for instance to compare compact-cover Čech cohomology
along a morphism which is an isomorphism on stalks.

## Main definitions

* `TopCat.KPresheaf.colimNhds`: the colimit over the compact neighbourhoods of `K`.
* `TopCat.KPresheaf.colimNhdsHom`: the comparison maps from these colimits to the values at `K`,
  on the three terms of a short complex.

## Main results

* `TopCat.KPresheaf.isIso_colimit_desc_coconeOfCompacts_iff`: the colimit axiom at `K` holds
  exactly when its comparison map is an isomorphism.
* `TopCat.KPresheaf.nonempty_isColimit_coconeOfCompacts_iff_of_iso`: the colimit axiom is invariant
  under isomorphisms of K-presheaves.
* `TopCat.KPresheaf.preservesFiniteColimits_colimNhds`: the colimit over the compact
  neighbourhoods of `K` is right exact.
* `TopCat.KPresheaf.preservesFiniteLimits_colimNhds`: it is left exact when filtered colimits are
  exact.
* `TopCat.KPresheaf.nonempty_isColimit_coconeOfCompacts_kernel`: the kernel of a morphism of
  K-presheaves satisfying the colimit axiom satisfies it, if filtered colimits are exact.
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

/-- The colimit axiom at `K` holds for a K-presheaf exactly when it holds for an isomorphic one. -/
lemma nonempty_isColimit_coconeOfCompacts_iff_of_iso {X : TopCat.{w}} {C : Type u}
    [Category.{v} C] (K : Compacts X) {P Q : KPresheaf C X} (e : P ≅ Q) :
    Nonempty (IsColimit (P.coconeOfCompacts K)) ↔ Nonempty (IsColimit (Q.coconeOfCompacts K)) :=
  (IsColimit.equivOfNatIsoOfIso
    (Functor.isoWhiskerLeft (Set.subtypeVal_monotone K.compactNhds).functor.op e)
    (P.coconeOfCompacts K) (Q.coconeOfCompacts K)
    (Cocone.ext (e.app (op K)) fun L ↦ by simp [coconeOfCompacts])).nonempty_congr

section Comparison

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] (K : Compacts X)
  [HasColimitsOfShape (K.compactNhds)ᵒᵖ C]

/-- Restriction of a K-presheaf to the compact neighbourhoods of `K` followed by the colimit over
them. The third K-sheaf axiom at `K` compares this colimit with the value at `K`
(`TopCat.KPresheaf.colimNhdsHom`). -/
noncomputable abbrev colimNhds : KPresheaf C X ⥤ C :=
  (Functor.whiskeringLeft _ _ C).obj (Set.subtypeVal_monotone K.compactNhds).functor.op ⋙ colim

/-- The comparison maps from the colimits over the compact neighbourhoods of `K` to the values
at `K`, on the three terms of a short complex of K-presheaves. Each component is the map
`colimit.desc _ (P.coconeOfCompacts K)` of the third K-sheaf axiom. -/
-- `@[expose]` is mandated by the module system: the exported `simps` lemmas unfold the components.
@[expose, simps]
noncomputable def colimNhdsHom [Preadditive C] (S : ShortComplex (KPresheaf C X)) :
    S.map (colimNhds K) ⟶ S.map ((evaluation _ C).obj (op K)) where
  τ₁ := colimit.desc _ (S.X₁.coconeOfCompacts K)
  τ₂ := colimit.desc _ (S.X₂.coconeOfCompacts K)
  τ₃ := colimit.desc _ (S.X₃.coconeOfCompacts K)
  comm₁₂ := colimit.hom_ext fun L ↦ by simp [coconeOfCompacts]
  comm₂₃ := colimit.hom_ext fun L ↦ by simp [coconeOfCompacts]

/-- The third K-sheaf axiom holds at `K` exactly when its comparison map
`colimit.desc _ (P.coconeOfCompacts K)`, a component of `TopCat.KPresheaf.colimNhdsHom`, is an
isomorphism. -/
lemma isIso_colimit_desc_coconeOfCompacts_iff (P : KPresheaf C X) :
    IsIso (colimit.desc _ (P.coconeOfCompacts K)) ↔
      Nonempty (IsColimit (P.coconeOfCompacts K)) := by
  rw [← colimit.isColimit_desc]
  exact (colimit.isColimit _).nonempty_isColimit_iff_isIso_desc.symm

end Comparison

section Abelian

variable {X : TopCat.{w}} {C : Type u} [Category.{v} C] [Abelian C]
  [T2Space X] [WeaklyLocallyCompactSpace X] [HasFilteredColimitsOfSize.{w, w} C]
  {F G : KPresheaf C X} (α : F ⟶ G) (K : Compacts X)

/-- Restricting to the compact neighbourhoods of `K` and taking the colimit preserves finite
limits, since the compact neighbourhoods of `K` form a filtered family. -/
instance preservesFiniteLimits_colimNhds [AB5OfSize.{w, w} C] :
    PreservesFiniteLimits (colimNhds (C := C) K) :=
  comp_preservesFiniteLimits _ _

/-- Restricting to the compact neighbourhoods of `K` and taking the colimit preserves finite
colimits. -/
instance preservesFiniteColimits_colimNhds :
    PreservesFiniteColimits (colimNhds (C := C) K) :=
  comp_preservesFiniteColimits _ _

/-- **The colimit axiom passes to kernels.** If `F(K)` is the colimit of the values of `F` over
the compact neighbourhoods of `K`, and likewise for `G`, then the same holds for the kernel of a
morphism `α : F ⟶ G`, in an abelian category with exact filtered colimits. -/
theorem nonempty_isColimit_coconeOfCompacts_kernel [AB5OfSize.{w, w} C]
    (hF : Nonempty (IsColimit (F.coconeOfCompacts K)))
    (hG : Nonempty (IsColimit (G.coconeOfCompacts K))) :
    Nonempty (IsColimit ((kernel α).coconeOfCompacts K)) := by
  -- compare the left exact sequences `0 ⟶ ker α ⟶ F ⟶ G` after the colimit and at `K`
  let S := ShortComplex.kernelSequence α
  have : IsIso (colimNhdsHom K S).τ₂ := (isIso_colimit_desc_coconeOfCompacts_iff K _).2 hF
  have : IsIso (colimNhdsHom K S).τ₃ := (isIso_colimit_desc_coconeOfCompacts_iff K _).2 hG
  have : Mono (S.map (colimNhds K)).f := (colimNhds K).map_mono (kernel.ι α)
  have : Mono (S.map ((evaluation _ C).obj (op K))).f :=
    ((evaluation _ C).obj (op K)).map_mono (kernel.ι α)
  have : Mono (colimNhdsHom K S).τ₁ := mono_of_mono_fac (colimNhdsHom K S).comm₁₂
  have : Epi (colimNhdsHom K S).τ₁ := ShortComplex.epi_of_mono_of_epi_of_mono (colimNhdsHom K S)
    ((ShortComplex.kernelSequence_exact α).map (colimNhds K)) inferInstance inferInstance
    inferInstance
  exact (isIso_colimit_desc_coconeOfCompacts_iff K _).1
    (isIso_of_mono_of_epi (colimNhdsHom K S).τ₁)

/-- **The colimit axiom passes to cokernels.** If `F(K)` is the colimit of the values of `F` over
the compact neighbourhoods of `K`, and likewise for `G`, then the same holds for the cokernel of a
morphism `α : F ⟶ G`. Only the right exactness of filtered colimits is used, so no exactness
axiom on filtered colimits in `C` is needed. -/
theorem nonempty_isColimit_coconeOfCompacts_cokernel
    (hF : Nonempty (IsColimit (F.coconeOfCompacts K)))
    (hG : Nonempty (IsColimit (G.coconeOfCompacts K))) :
    Nonempty (IsColimit ((cokernel α).coconeOfCompacts K)) := by
  -- compare the right exact sequences `F ⟶ G ⟶ coker α ⟶ 0` after the colimit and at `K`
  let S := ShortComplex.cokernelSequence α
  have : IsIso (colimNhdsHom K S).τ₁ := (isIso_colimit_desc_coconeOfCompacts_iff K _).2 hF
  have : IsIso (colimNhdsHom K S).τ₂ := (isIso_colimit_desc_coconeOfCompacts_iff K _).2 hG
  have : Epi (S.map (colimNhds K)).g := (colimNhds K).map_epi (cokernel.π α)
  have : Epi (S.map ((evaluation _ C).obj (op K))).g :=
    ((evaluation _ C).obj (op K)).map_epi (cokernel.π α)
  have : Epi (colimNhdsHom K S).τ₃ := epi_of_epi_fac (colimNhdsHom K S).comm₂₃.symm
  have : Mono (colimNhdsHom K S).τ₃ := ShortComplex.mono_of_epi_of_epi_of_mono (colimNhdsHom K S)
    ((ShortComplex.cokernelSequence_exact α).map ((evaluation _ C).obj (op K))) inferInstance
    inferInstance inferInstance
  exact (isIso_colimit_desc_coconeOfCompacts_iff K _).1
    (isIso_of_mono_of_epi (colimNhdsHom K S).τ₃)

end Abelian

end TopCat.KPresheaf
