/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.UniversalClass
public import TauCeti.RepresentationTheory.OfGL
public import TauCeti.RepresentationTheory.QuotSMulTop

import TauCeti.RingTheory.Ideal.ArtinRees

/-!
# Ribet classes are push-forwards of a universal class

Let `σ` be a representation of a group `G` on an `O`-module `P`, `z : G → P` a cocycle,
`𝔐` the span of its values, `W` a subrepresentation and `I` an ideal with `W ∩ 𝔐 ⊆ I • 𝔐`, and
let `ρ` be a representation on an `O`-module `V` killed by `I`. The *Ribet classes*
(`TauCeti.ribetClasses`) are the classes in `H¹(G, V)` of the Ribet cocycles
(`TauCeti.ribetCocycles`), and the class of the universal cocycle (`TauCeti.universalClass`) lies
in `H¹(G, 𝔐 + W)`. The Ribet classes are exactly the push-forwards of the universal class along
the equivariant maps `𝔐 + W → V` vanishing on `W`; this is the description of the Ribet cocycles
in `TauCeti.mem_ribetCocycles_iff_exists_intertwiningMap`, passed to classes. Over a noetherian
ring and for a finite module `P`, the Artin–Rees lemma gives `k` with `I ^ k P ∩ 𝔐 ⊆ I • 𝔐`, so
that `W = I ^ k P` serves for every Ribet class at once. For a family of homomorphisms
`u_x : G →* GL_n(O)`, acting on `P = ∏_x M_n(O)` by left multiplication, `z(g) = (u_x(g) - 1)_x`
is such a cocycle.

The definition of `TauCeti.ribetCocycles` and its provenance are documented in the module
`TauCeti.RepresentationTheory.Homological.GroupCohomology.Cocycle.Ribet` (its Provenance
section).

## Main definitions

* `TauCeti.ribetClasses`: the classes of the Ribet cocycles, a submodule of `H¹(G, V)`.
* `TauCeti.universalClass`: the class of the universal cocycle (`TauCeti.universalClass_def`).

## Main results

* `TauCeti.mem_ribetClasses_iff_exists_map_universalClass`: if `W ∩ 𝔐 ⊆ I • 𝔐` and `I` kills
  `V`, the Ribet classes are the push-forwards of the universal class along the equivariant maps
  `𝔐 + W → V` vanishing on `W`.
* `TauCeti.exists_smul_top_inf_le_and_mem_ribetClasses_iff`: over a noetherian ring and for a
  finite module `P`, some `k` has `I ^ k P ∩ 𝔐 ⊆ I • 𝔐`, and then the Ribet classes are the
  push-forwards of the universal class of `𝔐 + I ^ k P` along the equivariant maps vanishing on
  `I ^ k P`.
* `TauCeti.mem_ribetClasses_iff_exists_map_universalClass_ofGL`: for `u_x : G →* GL_n(O)`,
  `ρ : G →* GL_d(O)` and an ideal `I`, if `I ^ k ∏_x M_n(O) ∩ 𝔐 ⊆ I 𝔐` then the Ribet classes in
  `H¹(G, O^d / I O^d)` are the push-forwards of the class of `g ↦ (u_x(g) - 1)_x` in
  `H¹(G, 𝔐 + I ^ k ∏_x M_n(O))` along the equivariant maps vanishing on `I ^ k ∏_x M_n(O)`.

## References

* K. A. Ribet, *A modular construction of unramified p-extensions of Q(μ_p)*, Invent. Math. 34
  (1976), 151–162.
* M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*, Addison-Wesley, 1969,
  Chapter 10 (the Artin–Rees lemma).
-/

public section

universe u

open groupCohomology

namespace TauCeti

section Classes

variable {G O P V : Type u} [Group G] [CommRing O] [AddCommGroup P] [Module O P]
  [AddCommGroup V] [Module O V] {σ : Representation O G P} {ρ : Representation O G V}
  {z : G → P} (hz : ∀ g h, z (g * h) = z g + σ g (z h)) (W : Subrepresentation σ)

/-- The **Ribet classes** relative to `z : G → M` for a representation `ρ` on `V`: the classes in
`H¹(G, V)` of the Ribet cocycles (`TauCeti.ribetCocycles`), the `1`-cocycles `c` with
`∑_g θ_g • c(g) = 0` whenever `∑_g θ_g • z(g) = 0`. For `z(g) = (u_x(g) - 1)_x` Ribet's method
describes them as the classes of extensions of the trivial module by `V` in which a lift of `1` is
killed by every `∑_g θ_g (g - 1)` with `∑_g θ_g (u_x(g) - 1) = 0` for all `x`; here they are
defined through their cocycles. -/
noncomputable def ribetClasses {M : Type*} [AddCommMonoid M] [Module O M] (z : G → M)
    (ρ : Representation O G V) : Submodule O (H1 (Rep.of ρ)) :=
  ((ribetCocycles O V z (fun g ↦ ρ g) ∅).comap (cocycles₁ (Rep.of ρ)).subtype).map
    (H1π (Rep.of ρ)).hom

/-- A class is a Ribet class exactly when it is the class of a Ribet cocycle. -/
theorem mem_ribetClasses_iff {M : Type*} [AddCommMonoid M] [Module O M] {z : G → M}
    {x : H1 (Rep.of ρ)} : x ∈ ribetClasses z ρ ↔
      ∃ c : cocycles₁ (Rep.of ρ), ⇑c ∈ ribetCocycles O V z (fun g ↦ ρ g) ∅ ∧ H1π _ c = x :=
  Iff.rfl

/-- The universal cocycle is a `1`-cocycle of the representation on `𝔐 + W`. -/
theorem universalCocycle_mem_cocycles₁ :
    universalCocycle hz W ∈ cocycles₁ (Rep.of (cocycleSpan hz ⊔ W).toRepresentation) :=
  (mem_cocycles₁_iff _).mpr fun g h ↦ by
    rw [universalCocycle_mul, add_comm]

/-- The **universal class**: the class in `H¹(G, 𝔐 + W)` of the cocycle `z`, with values in the
sum of the span `𝔐` of its values and a subrepresentation `W`. -/
noncomputable def universalClass : H1 (Rep.of (cocycleSpan hz ⊔ W).toRepresentation) :=
  H1π _ ⟨universalCocycle hz W, universalCocycle_mem_cocycles₁ hz W⟩

/-- The universal class is the class of the universal cocycle. -/
theorem universalClass_def :
    universalClass hz W = H1π _ ⟨universalCocycle hz W, universalCocycle_mem_cocycles₁ hz W⟩ :=
  (rfl)

/-- The push-forward of the universal class along `β` is the class of `β ∘ z`. -/
theorem map_universalClass (β : (cocycleSpan hz ⊔ W).toRepresentation.IntertwiningMap ρ) :
    map (MonoidHom.id G) (Rep.ofHom β) 1 (universalClass hz W) =
      H1π (Rep.of ρ) (mapCocycles₁ (MonoidHom.id G) (Rep.ofHom β)
        (⟨universalCocycle hz W, universalCocycle_mem_cocycles₁ hz W⟩ :
          cocycles₁ (Rep.of (cocycleSpan hz ⊔ W).toRepresentation))) :=
  H1π_comp_map_apply _ _ _

/-- The push-forward along `β` of the universal cocycle is `β ∘ z`. -/
theorem coe_mapCocycles₁_universalCocycle
    (β : (cocycleSpan hz ⊔ W).toRepresentation.IntertwiningMap ρ) :
    ⇑(mapCocycles₁ (MonoidHom.id G) (Rep.ofHom β)
      (⟨universalCocycle hz W, universalCocycle_mem_cocycles₁ hz W⟩ :
        cocycles₁ (Rep.of (cocycleSpan hz ⊔ W).toRepresentation))) =
      β ∘ universalCocycle hz W := by
  rw [coe_mapCocycles₁]
  ext g
  simpa using congrArg β (congrFun (cocycles₁.coe_mk _ (universalCocycle_mem_cocycles₁ hz W)) g)

/-- **Ribet classes are the push-forwards of the universal class.** Let `z` be a cocycle for `σ`,
`𝔐` the span of its values, `W` a subrepresentation and `I` an ideal with `W ∩ 𝔐 ⊆ I • 𝔐`, and
let `I` kill `V`. Then the Ribet classes in `H¹(G, V)` are exactly the classes `β_*(d)`, for `d`
the universal class in `H¹(G, 𝔐 + W)` and `β : 𝔐 + W → V` a `G`-equivariant linear map that
vanishes on `W`. -/
theorem mem_ribetClasses_iff_exists_map_universalClass {I : Ideal O}
    (hW : W.toSubmodule ⊓ Submodule.span O (Set.range z) ≤ I • Submodule.span O (Set.range z))
    (hV : Module.IsTorsionBySet O V I) {x : H1 (Rep.of ρ)} :
    x ∈ ribetClasses z ρ ↔
      ∃ β : (cocycleSpan hz ⊔ W).toRepresentation.IntertwiningMap ρ,
        (∀ w (hw : w ∈ W.toSubmodule), β ⟨w, Submodule.mem_sup_right hw⟩ = 0) ∧
          map (MonoidHom.id G) (Rep.ofHom β) 1 (universalClass hz W) = x := by
  rw [mem_ribetClasses_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨β, hβW, hβ, -⟩ := (mem_ribetCocycles_iff_exists_intertwiningMap hz W hW hV).mp hc
    refine ⟨β, hβW, ?_⟩
    rw [map_universalClass]
    congr 1
    ext g
    rw [coe_mapCocycles₁_universalCocycle, Function.comp_apply, hβ g]
  · rintro ⟨β, hβW, rfl⟩
    rw [map_universalClass]
    refine ⟨_, ?_, rfl⟩
    rw [coe_mapCocycles₁_universalCocycle]
    exact (mem_ribetCocycles_iff_exists_intertwiningMap hz W hW hV).mpr
      ⟨β, hβW, fun g ↦ Function.comp_apply, fun _ hg ↦ hg.elim⟩

/-- **One power of `I` serves every Ribet class.** Over a noetherian ring, let `z` be a cocycle
for `σ` with values in a finite module `P`, `𝔐` the span of its values, and `I` an ideal killing
`V`. Then some `k` has `I ^ k P ∩ 𝔐 ⊆ I • 𝔐` (the Artin–Rees lemma), and for this `k` the Ribet
classes in `H¹(G, V)` are exactly the classes `β_*(d)`, for `d` the universal class in
`H¹(G, 𝔐 + I ^ k P)` and `β : 𝔐 + I ^ k P → V` a `G`-equivariant linear map vanishing on
`I ^ k P`. -/
theorem exists_smul_top_inf_le_and_mem_ribetClasses_iff [IsNoetherianRing O] [Module.Finite O P]
    {I : Ideal O} (hV : Module.IsTorsionBySet O V I) :
    ∃ k : ℕ, I ^ k • ⊤ ⊓ Submodule.span O (Set.range z) ≤ I • Submodule.span O (Set.range z) ∧
      ∀ x : H1 (Rep.of ρ), x ∈ ribetClasses z ρ ↔
        ∃ β : Representation.IntertwiningMap
            (cocycleSpan hz ⊔ σ.smulTopSubrepresentation (I ^ k)).toRepresentation ρ,
          (∀ w (hw : w ∈ (σ.smulTopSubrepresentation (I ^ k)).toSubmodule),
            β ⟨w, Submodule.mem_sup_right hw⟩ = 0) ∧
          map (MonoidHom.id G) (Rep.ofHom β) 1 (universalClass hz _) = x := by
  obtain ⟨k, hk⟩ := (Ideal.isArtinRees_of_isNoetherianRing I).exists_pow_smul_inf_le
    (IsNoetherian.noetherian (Submodule.span O (Set.range z))) 1
  rw [pow_one] at hk
  exact ⟨k, hk, fun x ↦ mem_ribetClasses_iff_exists_map_universalClass hz _
    (by rwa [Representation.toSubmodule_smulTopSubrepresentation]) hV⟩

end Classes

section Matrix

variable {G X O n d : Type u} [Group G] [CommRing O] [Fintype n] [DecidableEq n] [Fintype d]
  [DecidableEq d]

/-- **Ribet classes of a family of matrix representations.** Let `I` be an ideal of `O`,
`u_x : G →* GL_n(O)` and `ρ : G →* GL_d(O)` homomorphisms, and `𝔐 ⊆ ∏_x M_n(O)` the span of the
families `(u_x(g) - 1)_x`. If `I ^ k ∏_x M_n(O) ∩ 𝔐 ⊆ I 𝔐`, the Ribet classes in
`H¹(G, O^d / I O^d)` are exactly the classes `β_*(d_k)`, for `d_k` the class of
`g ↦ (u_x(g) - 1)_x` in `H¹(G, 𝔐 + I ^ k ∏_x M_n(O))` and `β` a `G`-equivariant linear map to
`O^d / I O^d` vanishing on `I ^ k ∏_x M_n(O)`. For `O` noetherian and `X` finite such a `k`
exists, by `TauCeti.exists_smul_top_inf_le_and_mem_ribetClasses_iff`. -/
theorem mem_ribetClasses_iff_exists_map_universalClass_ofGL (u : X → G →* GL n O)
    (ρ : G →* GL d O) {I : Ideal O} {k : ℕ}
    (hk : I ^ k • ⊤ ⊓ Submodule.span O (Set.range fun g x ↦ (u x g : Matrix n n O) - 1) ≤
      I • Submodule.span O (Set.range fun g x ↦ (u x g : Matrix n n O) - 1))
    {y : H1 (Rep.of ((Representation.ofGL ρ).quotientSMulTop I))} :
    y ∈ ribetClasses (fun g x ↦ (u x g : Matrix n n O) - 1)
        ((Representation.ofGL ρ).quotientSMulTop I) ↔
      ∃ β : Representation.IntertwiningMap
          (cocycleSpan (sub_one_mul_eq_add_leftMulRepresentation u) ⊔
            (leftMulRepresentation u).smulTopSubrepresentation (I ^ k)).toRepresentation
          ((Representation.ofGL ρ).quotientSMulTop I),
        (∀ w (hw : w ∈ ((leftMulRepresentation u).smulTopSubrepresentation (I ^ k)).toSubmodule),
          β ⟨w, Submodule.mem_sup_right hw⟩ = 0) ∧
        map (MonoidHom.id G) (Rep.ofHom β) 1
          (universalClass (z := fun g x ↦ (u x g : Matrix n n O) - 1)
            (sub_one_mul_eq_add_leftMulRepresentation u) _) = y :=
  mem_ribetClasses_iff_exists_map_universalClass _ _
    (by rwa [Representation.toSubmodule_smulTopSubrepresentation])
    (Module.isTorsionBySet_quotient_ideal_smul _ I)

end Matrix

end TauCeti
