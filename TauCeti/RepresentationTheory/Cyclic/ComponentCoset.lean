/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Pointwise
public import TauCeti.LinearAlgebra.FixedSubmodule.Intertwining
public import TauCeti.RepresentationTheory.Cyclic.ZPowers

/-!
# The component coset of a Kottwitz homomorphism

Let `σ` be an endomorphism of a group `G`, let `τ` be an endomorphism of a module `A` over a ring,
for instance of an abelian group, and let `κ : G →* Multiplicative A` satisfy `κ (σ g) = τ (κ g)`.
For `m : A` and `b : G` this file studies the set of solutions of the difference equation

`c_(b,m) = {x ∈ A | τ x - x = m - κ b}`,

as an affine subspace `MonoidHom.componentCoset κ τ m b` of `A`. In the arithmetic application `G`
is the group of points `G(L)` of a reductive group over the completed maximal unramified extension
`L` of a local field, `σ` is its Frobenius, `A = π₁(G)_I` is the inertia coinvariants of the
algebraic fundamental group, `κ` is the Kottwitz homomorphism, and `m = μ_I` is the class of a
cocharacter `μ`. Then `κ` maps the points of the affine Deligne–Lusztig variety of `b` and `μ` into
the component coset `c_(b,μ)`: an element `g` with `κ (g⁻¹ b σ(g)) = m` has
`κ g ∈ c_(b,m)` (`MonoidHom.toAdd_apply_mem_componentCoset_iff`).

An empty component coset is allowed. It is nonempty exactly when `m` and `κ b` have the same class
in the coinvariants of `τ`. In the application, this says that the Kottwitz invariant of `b` is the
class of `μ`. A nonempty component coset is a principal homogeneous space under the fixed subgroup
`A^τ`. It has no distinguished origin: `σ`-conjugating `b` by `g` translates it by `κ g`.

A compatible pair `G → H`, `f : A → B` maps component cosets to component cosets. If the source is
nonempty, the map is surjective exactly when `A^τ → B^τ` is surjective. For a surjection `f` with
kernel `L` and an endomorphism `τ` with finite orbits, this holds if the coinvariants of `L` are
torsion-free, as they are for a permutation module `L`.

## Main definitions

* `MonoidHom.componentCoset κ τ m b`: the affine subspace of all `x` with `τ x - x = m - κ b`.

## Main results

* `MonoidHom.direction_componentCoset`: the direction of a nonempty component coset is the subgroup
  fixed by `τ`, and `MonoidHom.componentCoset_eq_mk'` describes the coset through a chosen solution.
* `MonoidHom.nonempty_componentCoset_iff`: the component coset is nonempty exactly when `κ b` and
  `m` agree in the `τ`-coinvariants.
* `MonoidHom.componentCoset_mul_mul_inv_map`: `σ`-conjugation by `g` translates the component coset
  by `κ g`.
* `MonoidHom.coe_componentCoset_eq_image`: for surjective `κ`, the component coset is the image of
  the elements `g` with `κ (g⁻¹ * b * σ g) = m`.
* `MonoidHom.map_componentCoset_le`, `MonoidHom.map_componentCoset_eq_iff`: functoriality, and the
  criterion for surjectivity.
* `MonoidHom.map_componentCoset_eq_of_isAddTorsionFree`: surjectivity for a kernel with torsion-free
  coinvariants.

## References

* I. Gleason, D. G. Lim, Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §1.1, equations (1.3) and (1.4), and §2.2, for the component coset; Lemma 3.16 for its behaviour
  under a z-extension.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, §7, for the Kottwitz homomorphism.
-/

public section

open Representation
open scoped Pointwise

namespace MonoidHom

variable {R G A : Type*} [Ring R] [Group G] [AddCommGroup A] [Module R A]
  (κ : G →* Multiplicative A) (τ : A →ₗ[R] A) (m : A) (b : G)

/-- **The component coset** of `κ : G →* Multiplicative A` and `τ : A → A` at `m : A` and `b : G`:
the affine subspace of all `x : A` with `τ x - x = m - κ b`. It can be empty. -/
def componentCoset : AffineSubspace R A :=
  ({m - (κ b).toAdd} : AffineSubspace R A).comap (τ - LinearMap.id).toAffineMap

variable {κ τ m b}

@[simp]
theorem mem_componentCoset {x : A} : x ∈ κ.componentCoset τ m b ↔ τ x - x = m - (κ b).toAdd := by
  simp [componentCoset]

/-- The component coset only depends on the difference `m - κ b`. -/
theorem componentCoset_eq_componentCoset {G' : Type*} [Group G'] {κ' : G' →* Multiplicative A}
    {m' : A} {b' : G'} (h : m - (κ b).toAdd = m' - (κ' b').toAdd) :
    κ.componentCoset τ m b = κ'.componentCoset τ m' b' := by
  ext; simp [h]

/-! ### The torsor structure -/

/-- **The direction of a nonempty component coset is the fixed subgroup of `τ`.** So `A^τ` acts
freely and transitively on it by translation (`AffineSubspace.toAddTorsor`). -/
theorem direction_componentCoset (h : (κ.componentCoset τ m b : Set A).Nonempty) :
    (κ.componentCoset τ m b).direction = τ.fixedSubmodule := by
  obtain ⟨x, hx⟩ := h
  ext a
  rw [← AffineSubspace.vadd_mem_iff_mem_direction a hx, LinearMap.mem_fixedSubmodule_iff,
    vadd_eq_add, mem_componentCoset, ← mem_componentCoset.mp hx, map_add, add_sub_add_comm,
    add_eq_right, sub_eq_zero]

/-- A solution `x` identifies the component coset with the translate by `x` of the fixed subgroup
of `τ`. -/
theorem componentCoset_eq_mk' {x : A} (hx : x ∈ κ.componentCoset τ m b) :
    κ.componentCoset τ m b = AffineSubspace.mk' x τ.fixedSubmodule := by
  rw [← direction_componentCoset ⟨x, hx⟩, AffineSubspace.mk'_eq hx]

/-! ### Nonemptiness -/

/-- The component coset is nonempty exactly when `m - κ b` is of the form `τ x - x`. -/
theorem nonempty_componentCoset_iff_mem_range :
    (κ.componentCoset τ m b : Set A).Nonempty ↔
      m - (κ b).toAdd ∈ LinearMap.range (τ - LinearMap.id) := by
  simp [Set.Nonempty]

/-- **Compatibility.** For an automorphism `τ` the component coset is nonempty exactly when `κ b`
and `m` have the same class in the `τ`-coinvariants of `A`. -/
theorem nonempty_componentCoset_iff {τ : A ≃+ A} :
    (κ.componentCoset (τ.toIntLinearEquiv : A →ₗ[ℤ] A) m b : Set A).Nonempty ↔
      (κ.toCoinvariants τ b).toAdd = Coinvariants.mk τ.zpowersRepresentation m := by
  rw [nonempty_componentCoset_iff_mem_range, ← τ.coinvariantsKer_zpowersRepresentation,
    ← Coinvariants.mk_eq_iff, toAdd_toCoinvariants_apply, eq_comm]

/-- For `τ = 1`, a component coset is nonempty only for the difference `0`. -/
theorem nonempty_componentCoset_id_iff :
    (κ.componentCoset (LinearMap.id : A →ₗ[R] A) m b : Set A).Nonempty ↔ (κ b).toAdd = m := by
  simp [Set.Nonempty, eq_comm (a := (0 : A)), eq_comm (a := m), sub_eq_zero]

/-- For `τ = 1` and the difference `0`, the component coset is all of `A`. -/
theorem componentCoset_id_eq_top (h : (κ b).toAdd = m) :
    κ.componentCoset (LinearMap.id : A →ₗ[R] A) m b = ⊤ := by
  ext; simp [h]

/-! ### Changing the representatives -/

/-- Replacing `m` by `m + (τ a - a)` translates the component coset by `a`. -/
theorem componentCoset_add_map_sub (a : A) :
    κ.componentCoset τ (m + (τ a - a)) b = a +ᵥ κ.componentCoset τ m b := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, a +ᵥ y = x := AddAction.surjective a x
  rw [AffineSubspace.vadd_mem_pointwise_vadd_iff, mem_componentCoset, mem_componentCoset,
    vadd_eq_add, map_add, add_sub_add_comm, add_comm (τ a - a), add_sub_right_comm, add_left_inj]

section Conj

variable {σ : G →* G} (hκ : ∀ g, (κ (σ g)).toAdd = τ (κ g).toAdd)
include hκ

/-- **Change of representative.** Replacing `b` by the `σ`-conjugate `g * b * (σ g)⁻¹` translates
the component coset by `κ g`. -/
theorem componentCoset_mul_mul_inv_map (g : G) :
    κ.componentCoset τ m (g * b * (σ g)⁻¹) = (κ g).toAdd +ᵥ κ.componentCoset τ m b := by
  rw [← componentCoset_add_map_sub]
  apply componentCoset_eq_componentCoset
  rw [toAdd_apply_mul_mul_inv_map hκ]
  abel

/-- The `σ`-centralizer of `b` acts on the component coset through elements fixed by `τ`. -/
theorem toAdd_apply_mem_fixedSubmodule {g : G} (hg : g * b * (σ g)⁻¹ = b) :
    (κ g).toAdd ∈ τ.fixedSubmodule := by
  have h := toAdd_apply_mul_mul_inv_map hκ g b
  rw [hg] at h
  rw [LinearMap.mem_fixedSubmodule_iff]
  grind

/-- **The component map.** The value `κ g` lies in the component coset of `b` and `m` exactly when
`κ (g⁻¹ * b * σ g) = m`. -/
theorem toAdd_apply_mem_componentCoset_iff {g : G} :
    (κ g).toAdd ∈ κ.componentCoset τ m b ↔ (κ (g⁻¹ * b * σ g)).toAdd = m := by
  simp only [mem_componentCoset, map_mul, map_inv, toAdd_mul, toAdd_inv, hκ]
  grind

/-- For surjective `κ`, the component coset is the image under `κ` of the elements `g` with
`κ (g⁻¹ * b * σ g) = m`. -/
theorem coe_componentCoset_eq_image (hs : Function.Surjective κ) :
    (κ.componentCoset τ m b : Set A) =
      (fun g ↦ (κ g).toAdd) '' {g | (κ (g⁻¹ * b * σ g)).toAdd = m} := by
  simp only [← toAdd_apply_mem_componentCoset_iff hκ]
  exact (Set.image_preimage_eq _ (Multiplicative.toAdd.surjective.comp hs)).symm

end Conj

/-! ### Functoriality -/

section Map

variable {H B : Type*} [Group H] [AddCommGroup B] [Module R B]
  {κ' : H →* Multiplicative B} {υ : B →ₗ[R] B} {f : A →ₗ[R] B} {b' : H}

/-- **Functoriality.** A linear map `f` which intertwines `τ` and `υ` and carries `κ b` to `κ' b'`
maps the component coset of `b` and `m` into that of `b'` and `f m`. -/
theorem map_componentCoset_le (hf : f ∘ₗ τ = υ ∘ₗ f) (hb : f (κ b).toAdd = (κ' b').toAdd) :
    (κ.componentCoset τ m b).map f.toAffineMap ≤ κ'.componentCoset υ (f m) b' := by
  rw [AffineSubspace.map_le_iff_le_comap]
  intro x hx
  rw [mem_componentCoset] at hx
  have h := LinearMap.congr_fun hf x
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
  rw [AffineSubspace.mem_comap, LinearMap.coe_toAffineMap, mem_componentCoset, ← h, ← map_sub, hx,
    map_sub, hb]

/-- **Surjectivity on component cosets.** If the component coset of `b` and `m` is nonempty, it maps
onto that of `b'` and `f m` exactly when the fixed subgroup of `τ` maps onto that of `υ`. -/
theorem map_componentCoset_eq_iff (hf : f ∘ₗ τ = υ ∘ₗ f) (hb : f (κ b).toAdd = (κ' b').toAdd)
    (h : (κ.componentCoset τ m b : Set A).Nonempty) :
    (κ.componentCoset τ m b).map f.toAffineMap = κ'.componentCoset υ (f m) b' ↔
      Function.Surjective (f.restrictFixed hf) := by
  have hle := map_componentCoset_le (m := m) hf hb
  have hmap : ((κ.componentCoset τ m b).map f.toAffineMap : Set B).Nonempty := h.image _
  have hdir : ((κ.componentCoset τ m b).map f.toAffineMap).direction =
      τ.fixedSubmodule.map f := by
    rw [AffineSubspace.map_direction, direction_componentCoset h, LinearMap.toAffineMap_linear]
  have hdir' := direction_componentCoset (hmap.mono hle)
  have hsurj : Function.Surjective (f.restrictFixed hf) ↔
      υ.fixedSubmodule ≤ τ.fixedSubmodule.map f := by
    simp [Function.Surjective, IsMemLE.le_iff_mem_imp_mem, Subtype.ext_iff]
  rw [hsurj, ← hdir, ← hdir']
  exact ⟨fun h ↦ h ▸ le_rfl, fun h ↦ AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
    ((AffineSubspace.direction_le hle).antisymm h) hmap hle⟩

/-- **Lifting component cosets along a central extension.** Let `L → A → B → 0` be exact and
compatible with the endomorphisms `c`, `τ` and `υ`, let the kernel of `L → A` be torsion, let every
element of `A` be periodic under `τ`, and let the coinvariants `L ⧸ (c - 1) L` be torsion-free.
Then a nonempty component coset in `A` maps onto its image component coset in `B`. -/
theorem map_componentCoset_eq_of_isAddTorsionFree (hf : f ∘ₗ τ = υ ∘ₗ f)
    (hb : f (κ b).toAdd = (κ' b').toAdd) (h : (κ.componentCoset τ m b : Set A).Nonempty)
    {L : Type*} [AddCommGroup L] [Module R L] {i : L →ₗ[R] A} {c : L →ₗ[R] L} (hc : i ∘ₗ c = τ ∘ₗ i)
    (hi : ∀ z, i z = 0 → IsOfFinAddOrder z) (hif : Function.Exact i f)
    (hs : Function.Surjective f) (hτ : ∀ x, x ∈ Function.periodicPts τ)
    [IsAddTorsionFree (L ⧸ LinearMap.range (c - LinearMap.id))] :
    (κ.componentCoset τ m b).map f.toAffineMap = κ'.componentCoset υ (f m) b' :=
  (map_componentCoset_eq_iff hf hb h).mpr
    (f.restrictFixed_surjective_of_isAddTorsionFree hf hc hi hif hs hτ)

end Map

end MonoidHom
