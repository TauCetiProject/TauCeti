/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Irreducible.Absolute

/-!
# The normalizer of a faithful representation

Let `ρ` be a faithful representation of a group `G` on a module `V` over `k`, so that `G` is
identified with its image in the group `(V →ₗ[k] V)ˣ` of invertible endomorphisms of `V`. An
invertible endomorphism `T` that normalizes this image induces an automorphism `α` of `G`, the
one with `ρ (α g) = T ρ(g) T⁻¹`. This file studies the resulting homomorphism

`N(ρ(G)) → Aut(G)`,

`Representation.normalizerHom`, from the normalizer of the image.

* The operators `ρ h` normalize the image (`Representation.asGroupHom_mem_normalizer_range`),
  and the value of the homomorphism at `ρ h` is conjugation by `h`, so its range contains the
  inner automorphisms (`Representation.normalizerHom_asGroupHom`).
* The range of the homomorphism consists of the automorphisms `α` that preserve the isomorphism
  class of `ρ`: those for which `ρ` is equivalent to `ρ ∘ α`
  (`Representation.mem_range_normalizerHom_iff`).
* The kernel is the centralizer of the image (`Representation.ker_normalizerHom`). When the
  operators `ρ g` span `Module.End k V`, as they do for an absolutely irreducible representation
  (`Representation.IsAbsolutelyIrreducible.span_range_eq_top`), the centralizer of the image is
  the centre of `(V →ₗ[k] V)ˣ`
  (`Representation.centralizer_range_asGroupHom_of_span_range_eq_top`). When moreover
  `Module.End k V` is a central algebra, for instance for free `V`, the kernel consists of the
  scalar operators (`Representation.normalizerHom_eq_one_iff`), so two invertible endomorphisms
  that induce the same automorphism of `G` differ by a scalar
  (`Representation.normalizerHom_eq_normalizerHom_iff`).

Together these say that, for a faithful absolutely irreducible representation over a field, the
normalizer of `ρ(G)` modulo the scalar operators is the group of the automorphisms of `G` that
preserve the isomorphism class of `ρ`. This is the mechanism by which a group of automorphisms of
`G` is realized by operators on `V`, each determined up to a scalar. In Conway's construction of
the Monster, the group of shape `2^{1+24}.Co₁` is obtained in this way from the extraspecial group
`2^{1+24}` and its irreducible representation of degree `4096`.

## Main definitions

* `Representation.normalizerHom`: the homomorphism from the normalizer of the image of a faithful
  representation of `G` to the automorphism group of `G`.

## Main results

* `Representation.centralizer_range_asGroupHom_of_span_range_eq_top`: the centralizer of the image
  of a representation whose operators span the endomorphisms is the centre of the group of
  invertible endomorphisms.
* `Representation.apply_normalizerHom_apply`, `Representation.apply_normalizerHom_apply_mul`,
  `Representation.normalizerHom_eq_iff`: the automorphism `α` induced by `T` satisfies
  `ρ (α g) = T ρ(g) T⁻¹`, and it is the one with `ρ (α g) T = T ρ(g)`.
* `Representation.mem_normalizer_range_asGroupHom`: an invertible endomorphism that intertwines
  `ρ` with `ρ ∘ α` normalizes the image.
* `Representation.mem_range_normalizerHom_iff`: the range of the homomorphism.
* `Representation.ker_normalizerHom`, `Representation.ker_normalizerHom_of_span_range_eq_top`,
  `Representation.normalizerHom_eq_one_iff`, `Representation.normalizerHom_eq_normalizerHom_iff`:
  the kernel of the homomorphism, and the uniqueness up to a scalar of the operator inducing a
  given automorphism.

## References

* J. H. Conway, *A simple construction for the Fischer–Griess monster group*, Invent. Math. 79
  (1985), 513–540, for the group `2^{1+24}.Co₁` as a group of operators on the representation of
  degree `4096` of an extraspecial group that normalize the image of that group.
-/

public section

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)

/-- A faithful representation of a group is injective as a homomorphism to the group of invertible
endomorphisms. -/
theorem asGroupHom_injective (hρ : Function.Injective ρ) : Function.Injective ρ.asGroupHom :=
  fun g h hgh ↦ hρ (by simpa only [asGroupHom_apply] using congrArg Units.val hgh)

/-- **The centralizer of a representation with spanning image**: if the operators `ρ g` span
`Module.End k V`, then an invertible endomorphism commuting with all of them commutes with every
invertible endomorphism, so the centralizer of the image of `ρ` in `(V →ₗ[k] V)ˣ` is the centre
of that group. -/
theorem centralizer_range_asGroupHom_of_span_range_eq_top
    (hspan : Submodule.span k (Set.range ρ) = ⊤) :
    Subgroup.centralizer (Set.range ρ.asGroupHom) = Subgroup.center (V →ₗ[k] V)ˣ := by
  refine le_antisymm (fun T hT ↦ ?_) (Subgroup.center_le_centralizer _)
  have hcomm (S : V →ₗ[k] V) : Commute S (T : V →ₗ[k] V) := by
    refine Commute.span_left ?_ S (hspan ▸ Submodule.mem_top)
    rintro _ ⟨g, rfl⟩
    refine (commute_iff_eq _ _).mpr ?_
    simpa only [Units.val_mul, asGroupHom_apply] using
      congrArg Units.val (Subgroup.mem_centralizer_iff.mp hT (ρ.asGroupHom g) ⟨g, rfl⟩)
  exact Subgroup.mem_center_iff.mpr fun S ↦ Units.ext (hcomm S).eq

/-- An invertible endomorphism that intertwines `ρ` with `ρ ∘ α`, for an automorphism `α` of
`G`, normalizes the image of `ρ`. -/
theorem mem_normalizer_range_asGroupHom {ρ : Representation k G V} {T : (V →ₗ[k] V)ˣ}
    {α : MulAut G} (h : ∀ g, ρ (α g) * (T : V →ₗ[k] V) = (T : V →ₗ[k] V) * ρ g) :
    T ∈ Subgroup.normalizer (Set.range ρ.asGroupHom) := by
  have key (g : G) : T * ρ.asGroupHom g * T⁻¹ = ρ.asGroupHom (α g) :=
    mul_inv_eq_of_eq_mul (Units.ext (by simpa [asGroupHom_apply] using (h g).symm))
  refine Subgroup.mem_set_normalizer_iff.mpr fun S ↦ ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨g, rfl⟩
    exact ⟨α g, (key g).symm⟩
  · obtain ⟨g, hg⟩ := hS
    have hS' := key (α.symm g)
    rw [MulEquiv.apply_symm_apply, hg] at hS'
    exact ⟨α.symm g, mul_left_cancel (mul_right_cancel hS')⟩

/-- The operators of a representation normalize its image. -/
theorem asGroupHom_mem_normalizer_range (h : G) :
    ρ.asGroupHom h ∈ Subgroup.normalizer (Set.range ρ.asGroupHom) := by
  rw [← MonoidHom.coe_range]
  exact Subgroup.le_normalizer (MonoidHom.mem_range.mpr ⟨h, rfl⟩)

/-- **The action of the normalizer of a faithful representation on the group**: an invertible
endomorphism `T` of `V` normalizing the image of a faithful representation `ρ` of `G` induces
the automorphism `α` of `G` with `ρ (α g) = T ρ(g) T⁻¹`
(`Representation.asGroupHom_normalizerHom_apply`). -/
noncomputable def normalizerHom (hρ : Function.Injective ρ) :
    Subgroup.normalizer (Set.range ρ.asGroupHom) →* MulAut G :=
  (MulAut.congr (MonoidHom.ofInjective (ρ.asGroupHom_injective hρ)).symm).toMonoidHom.comp
    (ρ.asGroupHom.range.normalizerMonoidHom.comp
      (Subgroup.inclusion (congrArg Subgroup.normalizer ρ.asGroupHom.coe_range.symm).le))

variable {ρ} (hρ : Function.Injective ρ)

/-- The automorphism induced by `T` carries `g` to the element that `ρ` sends to
`T ρ(g) T⁻¹`. -/
@[simp]
theorem asGroupHom_normalizerHom_apply (T : Subgroup.normalizer (Set.range ρ.asGroupHom))
    (g : G) :
    ρ.asGroupHom (ρ.normalizerHom hρ T g) = T * ρ.asGroupHom g * (T : (V →ₗ[k] V)ˣ)⁻¹ := by
  simp only [normalizerHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.congr_apply,
    MulEquiv.trans_apply, MulEquiv.symm_symm, MonoidHom.apply_ofInjective_symm,
    Subgroup.normalizerMonoidHom_apply_apply_coe, Subgroup.coe_inclusion,
    MonoidHom.ofInjective_apply]

/-- The automorphism `α` induced by `T` satisfies `ρ (α g) = T ρ(g) T⁻¹` as endomorphisms of
`V`. -/
theorem apply_normalizerHom_apply (T : Subgroup.normalizer (Set.range ρ.asGroupHom)) (g : G) :
    ρ (ρ.normalizerHom hρ T g) =
      ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) * ρ g * ((T : (V →ₗ[k] V)ˣ)⁻¹ : (V →ₗ[k] V)ˣ) := by
  simpa only [asGroupHom_apply, Units.val_mul] using
    congrArg Units.val (asGroupHom_normalizerHom_apply hρ T g)

/-- The automorphism `α` induced by `T` satisfies `ρ (α g) T = T ρ(g)`: the operator `T`
intertwines `ρ` with `ρ ∘ α`. -/
theorem apply_normalizerHom_apply_mul (T : Subgroup.normalizer (Set.range ρ.asGroupHom))
    (g : G) :
    ρ (ρ.normalizerHom hρ T g) * ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) =
      ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) * ρ g := by
  simp only [apply_normalizerHom_apply, mul_assoc, Units.inv_mul, mul_one]

/-- The automorphism induced by `T` is the unique automorphism `α` of `G` such that `T`
intertwines `ρ` with `ρ ∘ α`. -/
theorem normalizerHom_eq_iff (T : Subgroup.normalizer (Set.range ρ.asGroupHom)) (α : MulAut G) :
    ρ.normalizerHom hρ T = α ↔
      ∀ g, ρ (α g) * ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) =
        ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) * ρ g := by
  refine ⟨fun h g ↦ h ▸ apply_normalizerHom_apply_mul hρ T g, fun h ↦ MulEquiv.ext fun g ↦ hρ ?_⟩
  exact (Units.mul_left_inj (T : (V →ₗ[k] V)ˣ)).mp
    ((apply_normalizerHom_apply_mul hρ T g).trans (h g).symm)

/-- The operator `ρ h` induces conjugation by `h`, so the range of
`Representation.normalizerHom` contains the inner automorphisms of `G`. -/
@[simp]
theorem normalizerHom_asGroupHom (h : G) :
    ρ.normalizerHom hρ ⟨ρ.asGroupHom h, ρ.asGroupHom_mem_normalizer_range h⟩ = MulAut.conj h := by
  refine (normalizerHom_eq_iff hρ _ _).mpr fun g ↦ ?_
  simp [asGroupHom_apply, ← map_mul]

/-- **The range of the action of the normalizer**: an automorphism `α` of `G` is induced by an
invertible endomorphism normalizing the image of the faithful representation `ρ` exactly when
`ρ` is equivalent to `ρ ∘ α`. -/
theorem mem_range_normalizerHom_iff {α : MulAut G} :
    α ∈ (ρ.normalizerHom hρ).range ↔ Nonempty (ρ.Equiv (ρ.comp (α : G →* G))) := by
  constructor
  · rintro ⟨T, rfl⟩
    exact ⟨Equiv.mk (LinearMap.GeneralLinearGroup.toLinearEquiv (T : (V →ₗ[k] V)ˣ)) fun g ↦
      (apply_normalizerHom_apply_mul hρ T g).symm⟩
  · rintro ⟨e⟩
    have h (g : G) : ρ (α g) *
        (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv : V →ₗ[k] V) =
          (LinearMap.GeneralLinearGroup.ofLinearEquiv e.toLinearEquiv : V →ₗ[k] V) * ρ g :=
      (e.isIntertwining' g).symm
    exact ⟨⟨_, mem_normalizer_range_asGroupHom h⟩, (normalizerHom_eq_iff hρ _ _).mpr h⟩

/-- The kernel of the action of the normalizer of a faithful representation is the centralizer
of the image. -/
theorem ker_normalizerHom :
    (ρ.normalizerHom hρ).ker =
      (Subgroup.centralizer (Set.range ρ.asGroupHom)).subgroupOf
        (Subgroup.normalizer (Set.range ρ.asGroupHom)) := by
  ext T
  rw [MonoidHom.mem_ker, normalizerHom_eq_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  simp only [MulAut.one_apply, Units.ext_iff, Units.val_mul, asGroupHom_apply]

/-- **The kernel of the action of the normalizer**: for a faithful representation whose operators
span `Module.End k V`, the invertible endomorphisms normalizing the image and inducing the
trivial automorphism of `G` are the central ones. -/
theorem ker_normalizerHom_of_span_range_eq_top (hspan : Submodule.span k (Set.range ρ) = ⊤) :
    (ρ.normalizerHom hρ).ker =
      (Subgroup.center (V →ₗ[k] V)ˣ).subgroupOf
        (Subgroup.normalizer (Set.range ρ.asGroupHom)) := by
  rw [ker_normalizerHom, centralizer_range_asGroupHom_of_span_range_eq_top ρ hspan]

/-- For a faithful representation whose operators span `Module.End k V`, a central algebra, an
invertible endomorphism normalizing the image induces the trivial automorphism of `G` exactly
when it is a scalar operator. -/
theorem normalizerHom_eq_one_iff [Algebra.IsCentral k (Module.End k V)]
    (hspan : Submodule.span k (Set.range ρ) = ⊤)
    (T : Subgroup.normalizer (Set.range ρ.asGroupHom)) :
    ρ.normalizerHom hρ T = 1 ↔
      ∃ c : k, c • (1 : V →ₗ[k] V) = ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) := by
  rw [normalizerHom_eq_iff]
  refine ⟨fun h ↦ exists_smul_eq_of_commute_of_span_range_eq_top hspan fun g ↦ (h g).symm, ?_⟩
  rintro ⟨c, hc⟩ g
  simp [← hc]

/-- **Uniqueness up to a scalar of the operator inducing an automorphism**: for a faithful
representation whose operators span `Module.End k V`, a central algebra, two invertible
endomorphisms normalizing the image induce the same automorphism of `G` exactly when one is a
scalar multiple of the other. -/
theorem normalizerHom_eq_normalizerHom_iff [Algebra.IsCentral k (Module.End k V)]
    (hspan : Submodule.span k (Set.range ρ) = ⊤)
    (T T' : Subgroup.normalizer (Set.range ρ.asGroupHom)) :
    ρ.normalizerHom hρ T = ρ.normalizerHom hρ T' ↔
      ∃ c : k, c • ((T : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) = ((T' : (V →ₗ[k] V)ˣ) : V →ₗ[k] V) := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, normalizerHom_eq_one_iff hρ hspan]
  refine exists_congr fun c ↦ ?_
  rw [← Units.mul_right_inj (T : (V →ₗ[k] V)ˣ)]
  simp only [mul_smul_comm, mul_one, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul,
    Units.mul_inv_cancel_left]

end Representation
