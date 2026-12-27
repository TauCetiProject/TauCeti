/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.InjectiveEnvelope
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
public import TauCeti.RepresentationTheory.Smooth.Projective
import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Topology.Algebra.Group.OpenQuotient

/-!
# Injective envelopes of smooth representations

Let `G` be a topological group and `A` a commutative ring. An *injective envelope* of a smooth
representation `V` is an essential monomorphism from `V` to an injective object of the category
`SmoothRep A G`. This file shows that every smooth representation has one.

A morphism of smooth representations is an essential monomorphism among smooth representations
exactly when it is one among all representations of `G`: concretely, it is injective and its range
meets every nonzero subrepresentation of the target. If `V → E` is an injective envelope of `V`
among all representations of `G`, then its image consists of smooth vectors, and `V → E^∞` is an
injective envelope of `V` among smooth representations. An injective envelope is unique up to an
isomorphism under `V`, by `TauCeti.IsEssentialMono.exists_iso`.

Injective envelopes are compatible with passage to a quotient group. Let `φ : G → Q` be an open
quotient map with kernel `N`, and let `M` be a smooth representation of `Q`. If `V` is an injective
envelope of the inflation of `M` to `G`, then `V^N` is an injective envelope of `M`.

## Main results

* `TauCeti.SmoothRep.isEssentialMono_ι_map_iff` and `TauCeti.SmoothRep.isEssentialMono_iff`:
  essential monomorphisms of smooth representations, compared with those of all representations and
  described by their range.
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

open CategoryTheory Representation
open scoped MonoidAlgebra

universe w u v v'

namespace TauCeti

/-- Let `f : V → W` be an intertwining map with essential range, and let `e : W' → W` be an
injective linear map which carries the image of every element of `G` on `W` to the action of some
element of `Q` on `W'`. An intertwining map `f' : V' → W'` of representations of `Q` whose range
contains the preimage under `e` of the range of `f` has essential range. -/
private theorem isEssential_range_of_semilinear {A G Q V V' W W' : Type*} [CommRing A] [Group G]
    [Group Q] [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] [AddCommGroup V']
    [Module A V'] [AddCommGroup W'] [Module A W'] {ρ : Representation A G V}
    {σ : Representation A G W} {ρ' : Representation A Q V'} {σ' : Representation A Q W'}
    {f : ρ.IntertwiningMap σ} (hf : IsEssential f.range) (f' : ρ'.IntertwiningMap σ')
    {e : W' →ₗ[A] W} (he : Function.Injective e)
    (heσ : ∀ g, ∃ q, ∀ w, e (σ' q w) = σ g (e w)) (hef : ∀ v, ∃ v', e (f' v') = f v) :
    IsEssential f'.range := by
  refine isEssential_iff.2 fun S hS ↦ ?_
  let S' : Subrepresentation σ :=
    { toSubmodule := S.toSubmodule.map e
      apply_mem_toSubmodule := by
        rintro g _ ⟨s, hs, rfl⟩
        obtain ⟨q, hq⟩ := heσ g
        exact ⟨σ' q s, S.apply_mem_toSubmodule q hs, hq s⟩ }
  have hS' : S' = ⊥ := by
    refine hf.eq_bot_of_inf_eq_bot (eq_bot_iff.2 ?_)
    rintro _ ⟨⟨v, rfl⟩, s, hs, hsv⟩
    obtain ⟨v', hv'⟩ := hef v
    have h0 : s = 0 := Subrepresentation.mem_bot.1 <|
      hS.le ⟨⟨v', he (hv'.trans hsv.symm)⟩, hs⟩
    exact Subrepresentation.mem_bot.2 (by rw [← hsv, h0, map_zero])
  exact eq_bot_iff.2 fun s hs ↦ Subrepresentation.mem_bot.2 <|
    (map_eq_zero_iff e he).1 (Subrepresentation.mem_bot.1 (hS'.le ⟨s, hs, rfl⟩))

namespace SmoothRep

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]

variable [SeparatelyContinuousMul G]

/-- A morphism of smooth representations is an essential monomorphism in `SmoothRep A G` exactly
when it is one in the category `Rep A G` of all representations. -/
theorem isEssentialMono_ι_map_iff {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    IsEssentialMono ((ι A G).map f) ↔ IsEssentialMono f := by
  refine ⟨fun h ↦ ⟨(ι A G).mono_of_mono_map h.mono, fun g hg ↦ (ι A G).mono_of_mono_map <|
    h.mono_of_mono_comp _ (by simpa using (ι A G).map_mono (f ≫ g))⟩, fun h ↦
    ⟨have := h.mono; inferInstance, fun {X} g hg ↦ ?_⟩⟩
  -- The image of `g` is a quotient of `W`, so it is smooth.
  let r : W.obj.ρ.IntertwiningMap g.hom.range.toRepresentation :=
    g.hom.codRestrict g.hom.range fun v ↦ ⟨v, rfl⟩
  have hr (v : W.obj) : (r v : X) = g.hom v :=
    IntertwiningMap.codRestrict_apply_coe _ _ _ v
  have : IsSmooth g.hom.range.toRepresentation :=
    .of_surjective r fun ⟨x, v, hv⟩ ↦ ⟨v, Subtype.ext ((hr v).trans hv)⟩
  let g' : W ⟶ of g.hom.range.toRepresentation := ObjectProperty.homMk (Rep.ofHom r)
  have hg' : Mono g' := h.mono_of_mono_comp g' <| (mono_iff_injective _).2 fun x y hxy ↦
    (Rep.mono_iff_injective _).1 hg <|
      (hr (f.hom.hom x)).symm.trans ((congrArg Subtype.val hxy).trans (hr (f.hom.hom y)))
  exact (Rep.mono_iff_injective _).2 fun x y hxy ↦
    (mono_iff_injective _).1 hg' (Subtype.ext ((hr x).trans (hxy.trans (hr y).symm)))

/-- **Essential monomorphisms of smooth representations** are the injective intertwining maps whose
range meets every nonzero subrepresentation of the target. -/
theorem isEssentialMono_iff {V W : SmoothRep.{w} A G} (f : V ⟶ W) :
    IsEssentialMono f ↔ Function.Injective f.hom.hom ∧ IsEssential f.hom.hom.range :=
  (isEssentialMono_ι_map_iff f).symm.trans (Rep.isEssentialMono_iff f.hom)

/-- **The smooth part of an injective envelope.** If `j` is an essential monomorphism from a smooth
representation `V` to a representation `E`, then its corestriction `V ⟶ E^∞` to the smooth vectors
is an essential monomorphism of smooth representations. -/
theorem _root_.TauCeti.IsEssentialMono.homEquiv_smoothPartAdjunction {V : SmoothRep.{w} A G}
    {E : Rep.{w} A G} {j : (ι A G).obj V ⟶ E} (hj : IsEssentialMono j) :
    IsEssentialMono ((smoothPartAdjunction A G).homEquiv V E j) := by
  obtain ⟨hinj, hess⟩ := (Rep.isEssentialMono_iff j).1 hj
  have hval (v : V.obj) :
      (((smoothPartAdjunction A G).homEquiv V E j).hom.hom v).val = j.hom v := by
    rw [Adjunction.homEquiv_unit]
    simp
  exact (isEssentialMono_iff _).2
    ⟨fun x y hxy ↦ hinj ((hval x).symm.trans ((congrArg Subtype.val hxy).trans (hval y))),
      isEssential_range_of_semilinear hess _ (e := E.ρ.smoothVectors.toSubmodule.subtype)
        Subtype.val_injective (fun g ↦ ⟨g, fun _ ↦ rfl⟩) fun v ↦ ⟨v, hval v⟩⟩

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
  have : SeparatelyContinuousMul Q := hφ.isQuotientMap.separatelyContinuousMul
  obtain ⟨hinj, hess⟩ := (isEssentialMono_iff j).1 hj
  have hval := coe_resKerInvariantsAdjunction_homEquiv_apply_hom_hom_apply A φ hφ j
  exact (isEssentialMono_iff _).2
    ⟨fun x y hxy ↦ hinj ((hval x).symm.trans ((congrArg Subtype.val hxy).trans (hval y))),
      isEssential_range_of_semilinear hess _
        (e := (invariants (V.obj.ρ.comp (φ : G →* Q).ker.subtype)).subtype)
        Subtype.val_injective
        (fun g ↦ ⟨φ g, Rep.coe_kerInvariants_ρ_apply (φ : G →* Q) hφ.surjective V.obj g⟩)
        fun v ↦ ⟨v, hval v⟩⟩

end KerInvariants

end SmoothRep

end TauCeti
