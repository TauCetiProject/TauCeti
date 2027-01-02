/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.LinearAlgebra.Span.Basic

public import TauCeti.RingTheory.Connection.Basic

/-!
# Horizontal sections and horizontal homomorphisms

For a derivation `d : Derivation R A Ω` and `A`-modules `M, N` with connections `c, c'`, this file
provides the `R`-module structure on horizontal sections and horizontal maps:

* `TauCeti.ModuleConnection.horizontalSections c`: the `R`-submodule `M^∇ = {m : M | c m = 0}` of
  horizontal sections;
* `TauCeti.ModuleConnection.horizontalHom c c'`: the `R`-submodule of horizontal `A`-linear maps
  `M →ₗ[A] N`;
* closure of `IsHorizontal` under `0`, `+`, `-`, `R`-scalar multiplication, and cancellation along
  horizontal maps that are surjective, or that remain injective after tensoring with `Ω`.

## Main definitions

* `TauCeti.ModuleConnection.horizontalSections`: the `R`-submodule of horizontal sections `M^∇`.
* `TauCeti.ModuleConnection.horizontalHom`: the `R`-submodule of horizontal `A`-linear maps.

## Main results

* `TauCeti.ModuleConnection.isHorizontal_zero`, `TauCeti.ModuleConnection.IsHorizontal.add`,
  `.neg`, `.sub`, `.smul`: `R`-module closure of horizontal maps.
* `TauCeti.ModuleConnection.IsHorizontal.map_mem_horizontalSections`: horizontal maps preserve
  horizontal sections. `TauCeti.ModuleConnection.IsSemilinearHorizontal.apply_eq_zero` is the
  statement for semilinear maps.
* `TauCeti.ModuleConnection.IsHorizontal.mapHorizontalSections`: the `R`-linear map on horizontal
  sections induced by a horizontal map. `TauCeti.ModuleConnection.mapHorizontalSections_id` and
  `TauCeti.ModuleConnection.IsHorizontal.mapHorizontalSections_comp` give its functoriality laws.
* `TauCeti.ModuleConnection.mapHorizontalSections_zero` and
  `TauCeti.ModuleConnection.IsHorizontal.mapHorizontalSections_add`, `_smul`, `_neg`, `_sub`:
  compatibility with linear operations on horizontal maps.
* `TauCeti.ModuleConnection.IsHorizontal.of_comp_injective`, `.of_comp_surjective`,
  `isHorizontal_comp_iff_of_injective`, `isHorizontal_comp_iff_of_surjective`: cancellation
  criteria for horizontality.
* `TauCeti.ModuleConnection.IsHorizontal.span_horizontal_eq_top_of_surjective`: horizontal
  spanning descends along a surjective horizontal map.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Publ. Math. IHÉS **39** (1970),
  §1.0.
-/

public section

open scoped TensorProduct

namespace TauCeti.ModuleConnection

section Semiring

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N P : Type*} [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
  [AddCommMonoid P] [Module A P]

/-- The zero map between modules with connection is horizontal. -/
@[simp]
theorem isHorizontal_zero (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    c.IsHorizontal c' (0 : M →ₗ[A] N) :=
  (isHorizontal_iff ..).mpr fun m ↦ by simp

/-- The sum of two horizontal maps is horizontal. -/
theorem IsHorizontal.add {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f g : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hg : c.IsHorizontal c' g) :
    c.IsHorizontal c' (f + g) :=
  (isHorizontal_iff ..).mpr fun m ↦ by
    simp only [LinearMap.add_apply, map_add, LinearMap.rTensor_add,
      (isHorizontal_iff ..).mp hf m, (isHorizontal_iff ..).mp hg m]

/-- Scaling a horizontal map by an element of the base semiring `R` preserves horizontality. -/
theorem IsHorizontal.smul [Module R N] [IsScalarTower R A N]
    {c : ModuleConnection d M} {c' : ModuleConnection d N} {f : M →ₗ[A] N}
    (hf : c.IsHorizontal c' f) (r : R) : c.IsHorizontal c' (r • f) :=
  (isHorizontal_iff ..).mpr fun m ↦ by
    rw [LinearMap.smul_apply, map_smul_of_tower, (isHorizontal_iff ..).mp hf m,
      ← algebraMap_smul A r f, LinearMap.rTensor_smul, LinearMap.smul_apply, algebraMap_smul]

/-- The `R`-submodule of horizontal sections `M^∇ = ker ∇` of a module with connection. -/
def horizontalSections [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M) :
    Submodule R M :=
  LinearMap.ker c.toLinearMap

@[simp]
theorem mem_horizontalSections [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M)
    {m : M} : m ∈ c.horizontalSections ↔ c m = 0 := by
  rw [horizontalSections, LinearMap.mem_ker, toLinearMap_apply]

/-- A semilinear horizontal map sends each `m` with `∇ m = 0` to an element with `∇' (f m) = 0`. -/
theorem IsSemilinearHorizontal.apply_eq_zero {S B Ω' Q : Type*} [CommSemiring S] [CommSemiring B]
    [Algebra S B] [AddCommMonoid Ω'] [Module B Ω'] [Module S Ω'] {d' : Derivation S B Ω'}
    {g : A →+* B} [AddCommMonoid Q] [Module B Q] {c : ModuleConnection d M}
    {c' : ModuleConnection d' Q} {φ : Ω →ₛₗ[g] Ω'} {f : M →ₛₗ[g] Q}
    (hf : c.IsSemilinearHorizontal c' φ f) {m : M} (hm : c m = 0) : c' (f m) = 0 := by
  rw [(isSemilinearHorizontal_iff c c' φ f).mp hf m, hm, map_zero]

/-- A horizontal map sends horizontal sections to horizontal sections. -/
theorem IsHorizontal.map_mem_horizontalSections [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) {m : M} (hm : m ∈ c.horizontalSections) :
    f m ∈ c'.horizontalSections := by
  rw [mem_horizontalSections] at hm ⊢
  exact ((isSemilinearHorizontal_id_iff c c' f).mpr hf).apply_eq_zero hm

/-- The `R`-submodule of horizontal `A`-linear maps between two modules with connection. -/
def horizontalHom [Module R N] [IsScalarTower R A N] (c : ModuleConnection d M)
    (c' : ModuleConnection d N) : Submodule R (M →ₗ[A] N) where
  carrier := {f | c.IsHorizontal c' f}
  zero_mem' := isHorizontal_zero c c'
  add_mem' hf hg := hf.add hg
  smul_mem' r _ hf := hf.smul r

@[simp]
theorem mem_horizontalHom [Module R N] [IsScalarTower R A N] (c : ModuleConnection d M)
    (c' : ModuleConnection d N) {f : M →ₗ[A] N} :
    f ∈ c.horizontalHom c' ↔ c.IsHorizontal c' f :=
  Iff.rfl

/-- If `g ∘ f` and `g` are horizontal and `g ⊗ id_Ω` is injective, then `f` is horizontal. -/
theorem IsHorizontal.of_comp_injective {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hgf : c.IsHorizontal c'' (g.comp f)) (hg : c'.IsHorizontal c'' g)
    (hinj : Function.Injective (g.rTensor Ω)) : c.IsHorizontal c' f :=
  (isHorizontal_iff ..).mpr fun m ↦ hinj <| by
    rw [← (isHorizontal_iff ..).mp hg (f m), ← LinearMap.comp_apply,
      (isHorizontal_iff ..).mp hgf m, LinearMap.rTensor_comp, LinearMap.comp_apply]

/-- If `g ∘ f` and `f` are horizontal and `f` is surjective, then `g` is horizontal. -/
theorem IsHorizontal.of_comp_surjective {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hgf : c.IsHorizontal c'' (g.comp f)) (hf : c.IsHorizontal c' f)
    (hsurj : Function.Surjective f) : c'.IsHorizontal c'' g :=
  (isHorizontal_iff ..).mpr fun n ↦ by
    obtain ⟨m, rfl⟩ := hsurj n
    rw [← LinearMap.comp_apply, (isHorizontal_iff ..).mp hgf m, LinearMap.rTensor_comp,
      LinearMap.comp_apply, ← (isHorizontal_iff ..).mp hf m]

/-- The `R`-linear map `c.horizontalSections →ₗ[R] c'.horizontalSections` induced by a horizontal
map `f : M →ₗ[A] N`. -/
def IsHorizontal.mapHorizontalSections [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) :
    c.horizontalSections →ₗ[R] c'.horizontalSections :=
  (f.restrictScalars R).restrict fun _ hm ↦ hf.map_mem_horizontalSections hm

@[simp]
theorem IsHorizontal.coe_mapHorizontalSections [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (m : c.horizontalSections) :
    (hf.mapHorizontalSections m : N) = f m :=
  (rfl)

/-- The identity horizontal map induces the identity on horizontal sections. -/
@[simp]
theorem mapHorizontalSections_id [Module R M] [IsScalarTower R A M] (c : ModuleConnection d M) :
    (isHorizontal_id c).mapHorizontalSections = LinearMap.id := by
  ext m
  exact (isHorizontal_id c).coe_mapHorizontalSections m

/-- The induced maps on horizontal sections commute with composition. -/
theorem IsHorizontal.mapHorizontalSections_comp [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] [Module R P] [IsScalarTower R A P]
    {c : ModuleConnection d M} {c' : ModuleConnection d N} {c'' : ModuleConnection d P}
    {f : M →ₗ[A] N} {g : N →ₗ[A] P} (hg : c'.IsHorizontal c'' g) (hf : c.IsHorizontal c' f) :
    (hg.comp hf).mapHorizontalSections =
      hg.mapHorizontalSections.comp hf.mapHorizontalSections := by
  ext m
  simp only [LinearMap.comp_apply, IsHorizontal.coe_mapHorizontalSections]

/-- The zero horizontal map induces zero on horizontal sections. -/
@[simp]
theorem mapHorizontalSections_zero [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] (c : ModuleConnection d M) (c' : ModuleConnection d N) :
    (isHorizontal_zero c c').mapHorizontalSections = 0 := by
  ext m
  simp

/-- The map induced by a sum of horizontal maps is the sum of the induced maps. -/
theorem IsHorizontal.mapHorizontalSections_add [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f g : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hg : c.IsHorizontal c' g) :
    (hf.add hg).mapHorizontalSections = hf.mapHorizontalSections + hg.mapHorizontalSections := by
  ext m
  simp

/-- Scaling a horizontal map scales the induced map on horizontal sections. -/
theorem IsHorizontal.mapHorizontalSections_smul [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (r : R) :
    (hf.smul r).mapHorizontalSections = r • hf.mapHorizontalSections := by
  ext m
  simp

/-- When `g` is horizontal and `g ⊗ id_Ω` is injective, `g ∘ f` is horizontal iff `f` is. -/
theorem isHorizontal_comp_iff_of_injective {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hg : c'.IsHorizontal c'' g) (hinj : Function.Injective (g.rTensor Ω)) :
    c.IsHorizontal c'' (g.comp f) ↔ c.IsHorizontal c' f :=
  ⟨fun hgf ↦ hgf.of_comp_injective hg hinj, fun hf ↦ hg.comp hf⟩

/-- When `f` is horizontal and surjective, `g ∘ f` is horizontal iff `g` is. -/
theorem isHorizontal_comp_iff_of_surjective {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {c'' : ModuleConnection d P} {f : M →ₗ[A] N} {g : N →ₗ[A] P}
    (hf : c.IsHorizontal c' f) (hsurj : Function.Surjective f) :
    c.IsHorizontal c'' (g.comp f) ↔ c'.IsHorizontal c'' g :=
  ⟨fun hgf ↦ hgf.of_comp_surjective hf hsurj, fun hg ↦ hg.comp hf⟩

end Semiring

section Neg

variable {R A Ω : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N : Type*} [AddCommMonoid M] [Module A M] [AddCommGroup N] [Module A N]

/-- The negation of a horizontal map is horizontal. -/
theorem IsHorizontal.neg {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) : c.IsHorizontal c' (-f) :=
  (isHorizontal_iff ..).mpr fun m ↦ by
    rw [LinearMap.neg_apply, map_neg, (isHorizontal_iff ..).mp hf m, LinearMap.rTensor_neg,
      LinearMap.neg_apply]

/-- The difference of two horizontal maps is horizontal. -/
theorem IsHorizontal.sub {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f g : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hg : c.IsHorizontal c' g) :
    c.IsHorizontal c' (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

end Neg

/-- A surjective horizontal map carries a horizontally generated connection to a
horizontally generated connection. -/
theorem IsHorizontal.span_horizontal_eq_top_of_surjective
    {R A Ω M N : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    [AddCommMonoid Ω] [Module A Ω] [Module R Ω]
    [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N]
    {d : Derivation R A Ω} {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hs : Function.Surjective f)
    (h : Submodule.span A {m : M | c m = 0} = ⊤) :
    Submodule.span A {n : N | c' n = 0} = ⊤ := by
  have he := Submodule.span_image_eq_top_of_surjective h hs
  refine top_le_iff.mp (he ▸ Submodule.span_mono (Set.image_subset_iff.2 fun m hm ↦ ?_))
  exact ((isSemilinearHorizontal_id_iff c c' f).mpr hf).apply_eq_zero hm

section SectionsNeg

variable {R A Ω : Type*} [CommRing R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid Ω] [Module A Ω] [Module R Ω] {d : Derivation R A Ω}
  {M N : Type*} [AddCommMonoid M] [Module A M] [AddCommGroup N] [Module A N]

/-- Negating a horizontal map negates the induced map on horizontal sections. -/
theorem IsHorizontal.mapHorizontalSections_neg [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f : M →ₗ[A] N} (hf : c.IsHorizontal c' f) :
    hf.neg.mapHorizontalSections = -hf.mapHorizontalSections := by
  ext m
  simp

/-- The map induced by a difference of horizontal maps is the difference of the induced maps. -/
theorem IsHorizontal.mapHorizontalSections_sub [Module R M] [IsScalarTower R A M]
    [Module R N] [IsScalarTower R A N] {c : ModuleConnection d M} {c' : ModuleConnection d N}
    {f g : M →ₗ[A] N} (hf : c.IsHorizontal c' f) (hg : c.IsHorizontal c' g) :
    (hf.sub hg).mapHorizontalSections = hf.mapHorizontalSections - hg.mapHorizontalSections := by
  ext m
  simp

end SectionsNeg

end TauCeti.ModuleConnection
