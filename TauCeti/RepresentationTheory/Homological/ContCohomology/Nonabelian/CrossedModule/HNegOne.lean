/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.CrossedModule.Equivariant

/-!
# Degree `-1` cohomology of a crossed module

Let a monoid `G` act on a crossed module `∂ : T → H` of groups. Viewing the crossed module as a
two-term complex with `T` in degree `-1` and `H` in degree `0`, its cohomology in degree `-1` is
the group of `G`-invariants of the kernel of the boundary,

`H⁻¹(G, T → H) = (ker ∂)ᴳ`.

It is commutative, since the kernel of the boundary of a crossed module is central. It is the
first term of the exact sequence

`H⁻¹(G, T → H) → Tᴳ → Hᴳ → H⁰(G, T → H) → H¹(G, T) → H¹(G, H) → H¹(G, T → H)`

of a crossed module: the first map is the inclusion of `(ker ∂)ᴳ` into `Tᴳ`, which is injective,
and its image is the kernel of the boundary `Tᴳ → Hᴳ`
(`TauCeti.CrossedModule.mem_range_hNegOneToFixedPoints_iff`). The next maps are
`TauCeti.CrossedModule.H0.ofFixedPoints` and `TauCeti.CrossedModule.H0.toH1`, in
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/CrossedModule/H0.lean`, and
`TauCeti.CrossedModule.H1.ofH1`, in
`TauCeti/RepresentationTheory/Homological/ContCohomology/Nonabelian/CrossedModule/H1.lean`.

A monoid homomorphism `ψ : G' →* G` and a morphism of crossed modules `f : M.Hom M'` whose
source component is equivariant along `ψ` restrict to a homomorphism
`H⁻¹(G, T → H) →* H⁻¹(G', T' → H')`, compatibly with identities and composition.

## Main definitions

* `TauCeti.CrossedModule.hNegOne G M`: the subgroup `H⁻¹(G, T → H) = (ker ∂)ᴳ` of `T`.
* `TauCeti.CrossedModule.hNegOneToFixedPoints`: the injective homomorphism
  `H⁻¹(G, T → H) →* Tᴳ`.
* `TauCeti.CrossedModule.hNegOneMap`: the homomorphism `H⁻¹(G, T → H) →* H⁻¹(G', T' → H')`
  induced by a compatible pair.

## References

* J.-P. Labesse, *Cohomologie, stabilisation et changement de base*, Astérisque 257 (1999),
  §1.1–1.2.
* M. Kisin, *Mod p points on Shimura varieties of abelian type*, J. Amer. Math. Soc. 30 (2017),
  §3.2.7.
-/

public section

namespace TauCeti

namespace CrossedModule

variable {G T H : Type*} [Monoid G] [Group T] [Group H] [MulDistribMulAction G T]

variable (G) in
/-- The **degree `-1` cohomology** `H⁻¹(G, T → H) = (ker ∂)ᴳ` of the crossed module `M : T → H`:
the elements of the kernel of the boundary fixed by `G`, as a subgroup of `T`. -/
def hNegOne (M : CrossedModule T H) : Subgroup T :=
  M.boundary.ker ⊓ FixedPoints.subgroup G T

variable {M : CrossedModule T H}

/-- An element of `T` lies in `H⁻¹(G, T → H)` exactly when it is killed by the boundary and fixed
by `G`. -/
@[simp]
theorem mem_hNegOne_iff {t : T} : t ∈ hNegOne G M ↔ M.boundary t = 1 ∧ ∀ g : G, g • t = t := by
  rw [hNegOne, Subgroup.mem_inf, MonoidHom.mem_ker, FixedPoints.mem_subgroup]

theorem hNegOne_le_ker : hNegOne G M ≤ M.boundary.ker :=
  inf_le_left

theorem hNegOne_le_fixedPoints : hNegOne G M ≤ FixedPoints.subgroup G T :=
  inf_le_right

/-- `H⁻¹(G, T → H)` is commutative, as it lies in the central kernel of the boundary. -/
instance isMulCommutative_hNegOne : IsMulCommutative (hNegOne G M) :=
  IsMulCommutative.of_setLike_mul_comm fun _ hx y _ ↦
    ((Subgroup.mem_center_iff.mp (M.ker_le_center (hNegOne_le_ker hx)) y)).symm

variable (G M) in
/-- The inclusion `H⁻¹(G, T → H) →* Tᴳ`, the first map of the exact sequence of a crossed
module. -/
def hNegOneToFixedPoints : hNegOne G M →* FixedPoints.subgroup G T :=
  Subgroup.inclusion hNegOne_le_fixedPoints

@[simp]
theorem coe_hNegOneToFixedPoints_apply (t : hNegOne G M) :
    (hNegOneToFixedPoints G M t : T) = t :=
  (rfl)

/-- **Exactness at `H⁻¹(G, T → H)`**: the map `H⁻¹(G, T → H) →* Tᴳ` is injective. -/
theorem hNegOneToFixedPoints_injective : Function.Injective (hNegOneToFixedPoints G M) :=
  Subgroup.inclusion_injective _

/-- **Exactness at `Tᴳ`**: a fixed point of `T` lies in the image of `H⁻¹(G, T → H) →* Tᴳ` exactly
when its boundary is trivial. -/
theorem mem_range_hNegOneToFixedPoints_iff {t : FixedPoints.subgroup G T} :
    t ∈ (hNegOneToFixedPoints G M).range ↔ M.boundary t = 1 := by
  refine ⟨?_, fun ht ↦ ⟨⟨t, mem_hNegOne_iff.mpr ⟨ht, t.property⟩⟩, rfl⟩⟩
  rintro ⟨s, rfl⟩
  exact (mem_hNegOne_iff.mp s.property).1

section Map

variable {G' T' H' : Type*} [Monoid G'] [Group T'] [Group H'] [MulDistribMulAction G' T']
  {M' : CrossedModule T' H'}

/-- The homomorphism `H⁻¹(G, T → H) →* H⁻¹(G', T' → H')`, the restriction of `f.left`, induced by
a monoid homomorphism `ψ : G' →* G` and a morphism of crossed modules `f` whose source component
is equivariant along `ψ`. -/
def hNegOneMap (ψ : G' →* G) (f : M.Hom M')
    (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t) :
    hNegOne G M →* hNegOne G' M' :=
  (f.left.domRestrict (hNegOne G M)).codRestrict (hNegOne G' M') fun t ↦ by
    obtain ⟨ht, hg⟩ := mem_hNegOne_iff.mp t.property
    exact mem_hNegOne_iff.mpr ⟨by simp [ht], fun g ↦ by simp [← hl, hg]⟩

variable (ψ : G' →* G) (f : M.Hom M') (hl : ∀ (g : G') (t : T), f.left (ψ g • t) = g • f.left t)

@[simp]
theorem coe_hNegOneMap_apply (t : hNegOne G M) : (hNegOneMap ψ f hl t : T') = f.left t :=
  (rfl)

/-- The identity pair induces the identity on `H⁻¹(G, T → H)`. -/
@[simp]
theorem hNegOneMap_id :
    hNegOneMap (MonoidHom.id G) (Hom.id M) (fun _ _ ↦ by simp) = MonoidHom.id (hNegOne G M) :=
  MonoidHom.ext fun _ ↦ Subtype.ext (by simp)

/-- The maps induced on `H⁻¹` by compatible pairs compose. -/
theorem hNegOneMap_comp {G'' T'' H'' : Type*} [Monoid G''] [Group T''] [Group H'']
    [MulDistribMulAction G'' T''] {M'' : CrossedModule T'' H''} (ψ' : G'' →* G')
    (f' : M'.Hom M'') (hl' : ∀ (g : G'') (t : T'), f'.left (ψ' g • t) = g • f'.left t) :
    (hNegOneMap ψ' f' hl').comp (hNegOneMap ψ f hl) =
      hNegOneMap (ψ.comp ψ') (f'.comp f) (fun g t ↦ by simp [hl, hl']) :=
  MonoidHom.ext fun _ ↦ Subtype.ext (by simp)

/-- A morphism of crossed modules that is injective on the kernels of the boundaries induces an
injective map on `H⁻¹`. -/
theorem hNegOneMap_injective (hk : Function.Injective f.kerMap) :
    Function.Injective (hNegOneMap ψ f hl) := fun s t hst ↦ by
  have := @hk ⟨s, hNegOne_le_ker s.property⟩ ⟨t, hNegOne_le_ker t.property⟩
    (Subtype.ext (by simpa using congrArg Subtype.val hst))
  exact Subtype.ext (by simpa using this)

variable [MulDistribMulAction G H] [M.IsEquivariant G]

/-- A `G`-equivariant morphism of crossed modules that is bijective on the kernels of the
boundaries induces a surjective map on `H⁻¹`. -/
theorem hNegOneMap_surjective {M' : CrossedModule T' H'} [MulDistribMulAction G T'] (f : M.Hom M')
    (hl : ∀ (g : G) (t : T), f.left (MonoidHom.id G g • t) = g • f.left t)
    (hk : Function.Bijective f.kerMap) :
    Function.Surjective (hNegOneMap (MonoidHom.id G) f hl) := by
  rintro ⟨t', ht'⟩
  obtain ⟨ht'b, ht'g⟩ := mem_hNegOne_iff.mp ht'
  obtain ⟨⟨t, ht⟩, htt'⟩ := hk.2 ⟨t', ht'b⟩
  have hft : f.left t = t' := by simpa using congrArg Subtype.val htt'
  refine ⟨⟨t, mem_hNegOne_iff.mpr ⟨ht, fun g ↦ ?_⟩⟩, Subtype.ext (by simpa using hft)⟩
  have hgt : g • t ∈ M.boundary.ker := by
    rw [MonoidHom.mem_ker, IsEquivariant.boundary_smul, MonoidHom.mem_ker.mp ht, smul_one]
  refine congrArg Subtype.val (@hk.1 ⟨g • t, hgt⟩ ⟨t, ht⟩ (Subtype.ext ?_))
  simpa [hft, ht'g] using hl g t

/-- A `G`-equivariant morphism of crossed modules that is bijective on the kernels of the
boundaries induces a bijection on `H⁻¹`. -/
theorem hNegOneMap_bijective {M' : CrossedModule T' H'} [MulDistribMulAction G T'] (f : M.Hom M')
    (hl : ∀ (g : G) (t : T), f.left (MonoidHom.id G g • t) = g • f.left t)
    (hk : Function.Bijective f.kerMap) : Function.Bijective (hNegOneMap (MonoidHom.id G) f hl) :=
  ⟨hNegOneMap_injective _ f hl hk.1, hNegOneMap_surjective f hl hk⟩

end Map

end CrossedModule

end TauCeti
