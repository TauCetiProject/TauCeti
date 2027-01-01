/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.InjectiveEnvelope
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.RepresentationTheory.Smooth.Projective
import Mathlib.CategoryTheory.Abelian.Monomorphisms
import TauCeti.RepresentationTheory.Smooth.Res.Exact

/-!
# Injective envelopes of smooth representations

Let `G` be a topological group and `A` a commutative ring. An *injective envelope* of a smooth
representation `V` is an essential monomorphism from `V` to an injective object of the category
`SmoothRep A G`. This file shows that every smooth representation has one.

A morphism of smooth representations is an essential monomorphism among smooth representations
exactly when it is one among all representations of `G`
(`CategoryTheory.ObjectProperty.isEssentialMono_hom_iff`): concretely, it is injective and its range
meets every nonzero subrepresentation of the target. If `V → E` is an injective envelope of `V`
among all representations of `G`, then its image consists of smooth vectors, and `V → E^∞` is an
injective envelope of `V` among smooth representations. An injective envelope is unique up to an
isomorphism under `V`, by `TauCeti.IsEssentialMono.exists_iso`.

Injective envelopes are compatible with passage to a quotient group. Let `φ : G → Q` be an open
quotient map with kernel `N`, and let `M` be a smooth representation of `Q`. If `V` is an injective
envelope of the inflation of `M` to `G`, then `V^N` is an injective envelope of `M`.

## Main results

* `TauCeti.SmoothRep.isEssentialMono_iff`: essential monomorphisms of smooth representations are
  the injective maps with essential range.
* `TauCeti.IsEssentialMono.homEquiv_smoothPartAdjunction`: the corestriction to the smooth vectors
  of an essential monomorphism out of a smooth representation is essential.
* `TauCeti.SmoothRep.exists_injective_and_isEssentialMono`: every smooth representation has an
  injective envelope.
* `TauCeti.SmoothRep.enoughInjectives`: there are enough injective smooth representations.
* `TauCeti.SmoothRep.preservesInjectiveObjects_kerInvariantsFunctor` and
  `TauCeti.IsEssentialMono.homEquiv_resKerInvariantsAdjunction`: invariants under the kernel of
  `φ : G → Q` preserve injective objects and take an injective envelope of an inflated
  representation to an injective envelope over `Q`.

## References

* C. Breuil, F. Herzig, Y. Hu, S. Morra, B. Schraen, *Gelfand–Kirillov dimension and mod `p`
  cohomology for `GL₂`*, Invent. Math. 234 (2023), 1–128;
  [arXiv:2009.03127](https://arxiv.org/abs/2009.03127), §5.3.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra

universe w u v v'

namespace TauCeti

namespace SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

variable [SeparatelyContinuousMul G]

/-- **Essential monomorphisms of smooth representations** are the injective intertwining maps whose
range meets every nonzero subrepresentation of the target. -/
theorem isEssentialMono_iff {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    IsEssentialMono f ↔ Function.Injective f.hom.hom ∧ IsEssential f.hom.hom.range :=
  (ObjectProperty.isEssentialMono_hom_iff f).symm.trans (Rep.isEssentialMono_iff f.hom)

/-- **The smooth part of an injective envelope.** If `j` is an essential monomorphism from a smooth
representation `V` to a representation `E`, then its corestriction `V ⟶ E^∞` to the smooth vectors
is an essential monomorphism of smooth representations. -/
theorem _root_.TauCeti.IsEssentialMono.homEquiv_smoothPartAdjunction {V : SmoothRep.{w} A G}
    {E : Rep.{w} A G} {j : (ι A G).obj V ⟶ E} (hj : IsEssentialMono j) :
    IsEssentialMono ((smoothPartAdjunction A G).homEquiv V E j) :=
  -- The counit is the inclusion `E^∞ → E`.
  have : Mono ((smoothPartAdjunction A G).counit.app E) := by
    rw [smoothPartAdjunction_counit_app, Rep.mono_iff_injective]
    exact E.ρ.smoothVectors.subtype_injective
  hj.homEquiv _

/-- **Every smooth representation has an injective envelope**: an essential monomorphism into an
injective object of `SmoothRep A G`. -/
theorem exists_injective_and_isEssentialMono [Small.{w} A[G]] (V : SmoothRep.{w} A G) :
    ∃ (I : SmoothRep.{w} A G) (j : V ⟶ I), Injective I ∧ IsEssentialMono j := by
  obtain ⟨E, j, hE, hj⟩ := Rep.exists_injective_and_isEssentialMono V.obj
  exact ⟨(smoothPart A G).obj E, _, (smoothPart A G).injective_obj E,
    IsEssentialMono.homEquiv_smoothPartAdjunction (V := V) hj⟩

/-- The category of smooth representations has enough injectives. -/
instance enoughInjectives [Small.{w} A[G]] : EnoughInjectives (SmoothRep.{w} A G) where
  presentation V := by
    obtain ⟨I, j, hI, hj⟩ := exists_injective_and_isEssentialMono V
    exact ⟨⟨I, hI, j, hj.mono⟩⟩

section KerInvariants

variable {Q : Type v'} [Group Q] [TopologicalSpace Q]
  {φ : G →ₜ* Q} (hφ : IsOpenQuotientMap φ)

/-- **Invariants under the kernel preserve injective objects**, being right adjoint to inflation,
which preserves monomorphisms. -/
instance preservesInjectiveObjects_kerInvariantsFunctor :
    (kerInvariantsFunctor.{w} A φ hφ).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (resKerInvariantsAdjunction A φ hφ)

/-- **The kernel invariants of an injective envelope.** Let `φ : G → Q` be an open quotient map with
kernel `N`, and `M` a smooth representation of `Q`. If `j` is an essential monomorphism from the
inflation of `M` to a smooth representation `V` of `G`, then the corresponding map `M ⟶ V^N` is an
essential monomorphism of representations of `Q`. So if `V` is an injective envelope of the
inflation of `M` to `G`, then `V^N` is an injective envelope of `M`. -/
theorem _root_.TauCeti.IsEssentialMono.homEquiv_resKerInvariantsAdjunction {M : SmoothRep.{w} A Q}
    {V : SmoothRep.{w} A G} {j : (resFunctor A φ).obj M ⟶ V} (hj : IsEssentialMono j) :
    IsEssentialMono ((resKerInvariantsAdjunction A φ hφ).homEquiv M V j) := by
  -- The counit is the inclusion `V^N → V`.
  have hval := resKerInvariantsAdjunction_counit_app_hom_hom_apply A φ hφ V
  have : Mono ((resKerInvariantsAdjunction A φ hφ).counit.app V) :=
    (mono_iff_injective _).2 fun v w h ↦
      Subtype.ext ((hval v).symm.trans (h.trans (hval w)))
  exact hj.homEquiv _

end KerInvariants

end SmoothRep

end TauCeti
