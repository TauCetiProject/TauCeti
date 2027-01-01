/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.RepresentationTheory.Basic
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.GroupTheory.QuotientGroup.KerEquiv

/-!
# Faithful quotient representations and factorization along surjections

Mathlib's `Representation.ofQuotient` descends a representation through a normal subgroup
acting trivially. The kernel always acts trivially, and quotienting by it gives a faithful
representation on the original module, with the caller's scalar and additive structures.
Likewise, a normal subgroup `N` acts trivially on the coset permutation module `R[G ⧸ N]`
(`Representation.instIsTrivialOfMulActionQuotientCompSubtype`). More generally, when the kernel of
a surjective group homomorphism `φ : G →* H` acts trivially, transporting `ofQuotient` across the
first isomorphism theorem factors the representation through `φ` (`Representation.ofSurjective`).

Factoring through a quotient also extends representations across a normal subgroup: a
representation of `H₁ ≤ G₁ ≤ G` trivial on the elements of `H₁` in a normal subgroup `N` of `G` with
`N ∩ G₁ ≤ H₁` extends to `H = N H₁`, trivially on `N`
(`Representation.exists_extension_of_forall_mem_trivial`).

The kernel of the trivial representation is the whole group (`Representation.ker_trivial`), and
the kernel of a product is the intersection of the kernels (`Representation.ker_prod`).

## Main declarations

* `Representation.ker_trivial` and `Representation.ker_prod`: kernels of trivial and product
  representations.
* `Representation.isTrivial_comp_ker`: restriction to the kernel is trivial.
* `Representation.isTrivial_comp_subtype_iff_le_ker`: restriction to a subgroup is trivial
  exactly when the subgroup lies in the kernel.
* `Representation.instIsTrivialOfMulActionQuotientCompSubtype`: a normal subgroup `N` acts
  trivially on `R[G ⧸ N]`.
* `Representation.ofQuotient_comp_mk'`: restricting `ofQuotient` along the quotient map recovers
  the original representation.
* `Representation.injective_ofQuotient_iff`: `ofQuotient` is faithful iff the subgroup is the
  entire kernel.
* `Representation.ofSurjective`: factor a representation through a surjective group homomorphism
  whose kernel acts trivially, with characteristic lemmas `Representation.ofSurjective_apply` and
  `Representation.ofSurjective_comp`.
* `Representation.exists_comp_eq_iff_ker_le`: a representation factors through a surjective group
  homomorphism exactly when it is trivial on the kernel.
* `Representation.exists_extension_of_forall_mem_trivial`: a representation of `H₁ ≤ G₁` trivial
  on `H₁ ∩ N`, for `N` normal with `N ∩ G₁ ≤ H₁`, extends to `N H₁`, trivially on `N`.
-/

public section

namespace Representation

variable {R G M : Type*} [Semiring R] [Group G] [AddCommMonoid M] [Module R M]
    (ρ : Representation R G M)

/-- The trivial representation has kernel the whole group. -/
@[simp]
theorem ker_trivial : (trivial R G M).ker = ⊤ :=
  MonoidHom.ker_one

/-- The kernel of a product is the intersection of the kernels. -/
@[simp]
theorem ker_prod {N : Type*} [AddCommMonoid N] [Module R N] (σ : Representation R G N) :
    (ρ.prod σ).ker = ρ.ker ⊓ σ.ker := by
  ext g
  simp only [Subgroup.mem_inf, MonoidHom.mem_ker]
  refine ⟨fun h ↦ ⟨LinearMap.ext fun x ↦ congr_arg Prod.fst (LinearMap.congr_fun h (x, 0)),
    LinearMap.ext fun y ↦ congr_arg Prod.snd (LinearMap.congr_fun h (0, y))⟩,
    fun h ↦ LinearMap.ext fun x ↦ by simp [h.1, h.2]⟩

/-- Restriction to the kernel is a trivial representation. -/
instance isTrivial_comp_ker : IsTrivial (ρ.comp ρ.ker.subtype) where
  out g := MonoidHom.mem_ker.mp g.property

/-- The restriction to a subgroup is trivial exactly when the subgroup lies in the kernel. -/
theorem isTrivial_comp_subtype_iff_le_ker {H : Subgroup G} :
    IsTrivial (ρ.comp H.subtype) ↔ H ≤ ρ.ker :=
  ⟨fun _ g hg ↦ MonoidHom.mem_ker.mpr (isTrivial_def (ρ.comp H.subtype) ⟨g, hg⟩),
    fun h ↦ ⟨fun g ↦ MonoidHom.mem_ker.mp (h g.property)⟩⟩

/-- For a normal subgroup `N` of `G`, the restriction of the coset permutation representation
`R[G ⧸ N]` to `N` is trivial. -/
instance instIsTrivialOfMulActionQuotientCompSubtype (N : Subgroup G) [N.Normal] :
    IsTrivial ((ofMulAction R G (G ⧸ N)).comp N.subtype) where
  out n := by
    ext x
    simp [TauCeti.smul_quotient_eq_self_of_mem n.property]

/-- Restricting a quotient representation along the quotient map recovers the original
representation, on the same module with the caller's scalar and additive structures. -/
@[simp]
theorem ofQuotient_comp_mk' (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] :
    (ρ.ofQuotient S).comp (QuotientGroup.mk' S) = ρ :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ ρ.ofQuotient_coe_apply S g v

/-- A quotient representation is faithful exactly when the subgroup removed is the entire
kernel. -/
theorem injective_ofQuotient_iff (S : Subgroup G) [S.Normal]
    [IsTrivial (ρ.comp S.subtype)] :
    Function.Injective (ρ.ofQuotient S) ↔ S = ρ.ker := by
  have hS : S ≤ ρ.ker := fun g hg ↦
    MonoidHom.mem_ker.mpr (isTrivial_def (ρ.comp S.subtype) ⟨g, hg⟩)
  have h : ρ.ofQuotient S = QuotientGroup.lift S ρ hS := by
    ext q x
    simp
  rw [h, QuotientGroup.injective_lift_iff]

/-- Factor a representation through a surjective group homomorphism whose kernel acts
trivially. -/
noncomputable def ofSurjective {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ)
    [IsTrivial (ρ.comp φ.ker.subtype)] :
    Representation R H M :=
  (ρ.ofQuotient φ.ker).comp (QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.toMonoidHom

/-- Evaluating `ρ.ofSurjective φ hφ` on `φ g` recovers the action of `g`. -/
@[simp]
theorem ofSurjective_apply {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ)
    [IsTrivial (ρ.comp φ.ker.subtype)] (g : G) :
    ρ.ofSurjective φ hφ (φ g) = ρ g := by
  ext v
  simp [ofSurjective]

/-- Restricting `ρ.ofSurjective φ hφ` along `φ` recovers `ρ`. -/
@[simp]
theorem ofSurjective_comp {H : Type*} [Group H] (φ : G →* H) (hφ : Function.Surjective φ)
    [IsTrivial (ρ.comp φ.ker.subtype)] :
    (ρ.ofSurjective φ hφ).comp φ = ρ :=
  MonoidHom.ext (ρ.ofSurjective_apply φ hφ)

/-- **A representation factors through a surjection exactly when it is trivial on the kernel.** -/
theorem exists_comp_eq_iff_ker_le {H : Type*} [Group H] {φ : G →* H}
    (hφ : Function.Surjective φ) :
    (∃ σ : Representation R H M, σ.comp φ = ρ) ↔ φ.ker ≤ ρ.ker := by
  have hinj : Function.Injective fun σ : Representation R H M ↦ σ.comp φ :=
    fun _ _ ↦ (MonoidHom.cancel_right hφ).1
  rw [← hinj.existsUnique_iff_exists, MonoidHom.existsUnique_comp_eq_iff_ker_le ρ φ hφ]

/-- **Extending a representation across a normal subgroup.** Let `N` be a normal subgroup of `G`
and `H₁` a subgroup of a subgroup `G₁` with `N ∩ G₁ ≤ H₁`. A representation `σ` of `H₁` trivial on
the elements of `H₁` lying in `N` extends to `H = N H₁`: there is a subgroup `H ≥ N` with
`H ∩ G₁ = H₁` and a representation of `H` trivial on `N` and restricting to `σ`. Here `H` is the
preimage of the image of `H₁` in `G ⧸ N`, and it acts through that image
(`Representation.ofSurjective`). -/
theorem exists_extension_of_forall_mem_trivial {G₁ : Subgroup G} {H₁ : Subgroup G₁}
    {N : Subgroup G} [N.Normal] (hN : ∀ g₁ : G₁, (g₁ : G) ∈ N → g₁ ∈ H₁)
    (σ : Representation R H₁ M) (hσ : ∀ h : H₁, ((h : G₁) : G) ∈ N → σ h = 1) :
    ∃ (H : Subgroup G) (hH₁ : ∀ g₁ : G₁, g₁ ∈ H₁ ↔ (g₁ : G) ∈ H) (hNH : N ≤ H)
      (τ : Representation R H M), (∀ h : H₁, σ h = τ ⟨h, (hH₁ h).mp h.property⟩) ∧
        ∀ n (hn : n ∈ N), τ ⟨n, hNH hn⟩ = 1 := by
  let π := QuotientGroup.mk' N
  let f : H₁ →* G ⧸ N := π.comp (G₁.subtype.comp H₁.subtype)
  -- `σ` factors through the image `f.range` of `H₁` in `G ⧸ N`.
  have : IsTrivial (σ.comp f.rangeRestrict.ker.subtype) := ⟨fun h ↦ hσ h <| by
    simpa [f, π, MonoidHom.ker_rangeRestrict, QuotientGroup.eq_one_iff] using h.property⟩
  let σ' := σ.ofSurjective f.rangeRestrict f.rangeRestrict_surjective
  let H := f.range.comap π
  have hmem (g : G) : g ∈ H ↔ ∃ h : H₁, π ((h : G₁) : G) = π g := by
    simp [H, f]
  have hH₁ (g₁ : G₁) : g₁ ∈ H₁ ↔ (g₁ : G) ∈ H := by
    refine ⟨fun hg ↦ (hmem _).mpr ⟨⟨g₁, hg⟩, rfl⟩, fun hg ↦ ?_⟩
    obtain ⟨h, hh⟩ := (hmem _).mp hg
    have hn : ((h⁻¹ * g₁ : G₁) : G) ∈ N := by
      simpa [π, QuotientGroup.eq] using hh
    simpa using H₁.mul_mem h.property (hN _ hn)
  have hNH : N ≤ H := fun n hn ↦ (hmem n).mpr
    ⟨1, by simp [π, (QuotientGroup.eq_one_iff n).mpr hn]⟩
  let π' : H →* f.range := (π.comp H.subtype).codRestrict f.range fun h ↦ h.property
  have hπ' (x : H) : (π' x : G ⧸ N) = π x := congrArg Subtype.val (MonoidHom.codRestrict_apply ..)
  refine ⟨H, hH₁, hNH, σ'.comp π', fun h ↦ ?_, fun n hn ↦ ?_⟩
  · have : π' ⟨h, (hH₁ h).mp h.property⟩ = f.rangeRestrict h := Subtype.ext (by simp [hπ', f])
    rw [MonoidHom.comp_apply, this, ofSurjective_apply]
  · have : π' ⟨n, hNH hn⟩ = 1 := Subtype.ext (by simpa [hπ', π] using hn)
    rw [MonoidHom.comp_apply, this, map_one]

end Representation
