/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RepresentationTheory.Coinvariants
public import TauCeti.RepresentationTheory.Coset
public import TauCeti.RepresentationTheory.Rep.ChangeOfGroup
public import TauCeti.GroupTheory.QuotientGroup.Basic
import TauCeti.Algebra.Module.NatInt
import TauCeti.GroupTheory.FiniteAbelian.SubgroupAverage
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Stabilizer

/-!
# The relative norm and the relative transfer of a subgroup

Let `ρ : Representation R G V` and let `H ≤ G` be a subgroup of finite index. Summing the action
over a left transversal of `H` gives two endomorphisms of `V`,

`relNorm ρ H = ∑ q : G ⧸ H, ρ q.out`   and   `relTransfer ρ H = ∑ q : G ⧸ H, ρ q.out⁻¹`,

which refine the norm `Representation.norm ρ = ∑ g : G, ρ g` of a finite group: the norm of `G`
is the relative norm composed with the norm of `H`, and it is also the norm of `H` composed with
the relative transfer.

Neither endomorphism is canonical — each depends on the chosen transversal, here `Quotient.out` —
but each becomes canonical on an appropriate submodule or quotient. The relative norm is
independent of the transversal on the invariants `V^H`, where it takes values in `V^G` and
restricts to multiplication by `[G : H]` on `V^G`; the relative transfer is independent of the
transversal modulo the augmentation submodule of `H`, into which it carries the augmentation
submodule of `G`. Modulo the larger augmentation submodule of `G`, the relative transfer is
multiplication by `[G : H]`.

These are the two maps that give restriction and corestriction on the Tate cohomology of a
subgroup in the two degrees where Tate cohomology is not ordinary group cohomology or homology.

## Main definitions

* `Representation.relNorm`: the relative norm `∑ q : G ⧸ H, ρ q.out`.
* `Representation.relTransfer`: the relative transfer `∑ q : G ⧸ H, ρ q.out⁻¹`.

## Main results

* `Representation.relNorm_comp_norm`: `N_{G/H} ∘ N_H = N_G`.
* `Representation.norm_comp_relTransfer`: `N_H ∘ N_{G/H}' = N_G`.
* `Representation.IntertwiningMap.map_relNorm`, `Representation.IntertwiningMap.map_relNorm_comp`:
  intertwining maps commute with the relative norm, also of restricted representations.
* `Representation.relNorm_apply_eq_self`: the relative norm carries `H`-fixed vectors to `G`-fixed
  vectors, over any semiring.
* `Representation.relNorm_apply_eq_sum_of_bijective`: on `H`-fixed vectors the relative norm is
  the sum over any transversal of `H`.
* `Representation.map_relNorm_of_mulEquiv`: on `H`-fixed vectors the relative norm commutes with a
  map of representations along a group isomorphism carrying `H` to `H'`.
* `Representation.relNorm_apply_conj`: on fixed vectors the relative norm commutes with conjugation
  of the subgroups by an element of the group.
* `Representation.relNorm_relNorm_apply`: on fixed vectors the relative norm is transitive along a
  tower `U'' ≤ U' ≤ U` of subgroups.
* `Representation.relNorm_apply_of_forall_apply_eq`: on `G`-fixed vectors the relative norm is
  `[G : H] • ·`, over any semiring.
* `Representation.map_relNorm_of_forall_apply_eq`: a linear map that is constant on the orbit of `x`
  takes the value `[G : H] • φ x` at the relative norm of `x`.
* `Representation.relNorm_apply_eq_relIndex_nsmul_relNorm_apply`,
  `Representation.inverse_index_smul_relNorm_apply_of_le`: along a tower `H' ≤ H`, on `H`-fixed
  vectors the relative norm of `H'` is `[H : H']` times the relative norm of `H`, so the relative
  norm normalized by the index does not depend on the subgroup.
* `Representation.relNorm_apply_apply`: on `H`-fixed vectors in the same orbit the relative norm
  takes the same value.
* `Representation.relNorm_sub_index_nsmul_mem`: modulo the augmentation submodule of `G` the
  relative norm is `[G : H] • ·`.
* `Representation.relNorm_linHom_apply`, `Representation.relNorm_linHom_apply_comm`,
  `Representation.relNorm_linHom_mem`, `Representation.relNorm_linHom_apply_of_mem`: relative-norm
  averaging of linear maps under conjugation, sending `H`-equivariant maps to `G`-equivariant maps
  and scaling projections onto `G`-invariant submodules by `[G : H]`.
* `Representation.isProj_inv_index_smul_relNorm_linHom`: when `[G : H]` is invertible, the
  normalized relative norm of a projection onto a `G`-invariant submodule is again a projection
  onto it.
* `Representation.relTransfer_mem_coinvariantsKer`: the relative transfer carries the augmentation
  submodule of `G` into the augmentation submodule of `H`.
* `Representation.relTransfer_sub_index_nsmul_mem`: modulo the augmentation submodule of `G` the
  relative transfer is `[G : H] • ·`.
* `Representation.relTransfer_sub_sum_mem`: modulo the augmentation submodule of `H` the relative
  transfer is the sum over any transversal of `H`.
* `Representation.relTransfer_map_sub_mem`: modulo the augmentation submodule of `H'` the relative
  transfer commutes with a map of representations along a group isomorphism carrying `H` to `H'`.
* `Representation.relTransfer_relTransfer_sub_relTransfer_mem`: modulo the augmentation submodule
  of `K` the relative transfer is transitive along a tower `K ≤ H ≤ G`.
* `Representation.sum_inv_relNorm_apply`: finite Fourier inversion for representations `σ`, `τ`
  of commutative groups commuting up to a bicharacter: conjugating the relative norm of `σ` by
  `τ(b)` and summing over `b` recovers `[K_Q : N_Q]` times the vector.

## References

* K. S. Brown, *Cohomology of Groups*, Chapter III, §9.
* J. S. Milne, *Class Field Theory*, v4.03, Chapter II, §1.
-/

public noncomputable section

namespace Representation

variable {R G V : Type*} [Group G]

section Semiring

variable [Semiring R] [AddCommMonoid V] [Module R V]
  (ρ : Representation R G V) (H : Subgroup G)

section Defs

variable [Fintype (G ⧸ H)]

/-- The relative norm of a finite-index subgroup `H ≤ G`: the sum of `ρ` over the transversal of
`H` given by `Quotient.out`. On the `H`-invariants it does not depend on that choice and lands in
the `G`-invariants; see `Representation.relNorm_apply_eq_self`. -/
def relNorm : Module.End R V := ∑ q : G ⧸ H, ρ q.out

/-- The relative transfer of a finite-index subgroup `H ≤ G`: the sum of `ρ` over the inverses of
the transversal of `H` given by `Quotient.out`, which form a transversal of the right cosets.
Modulo the augmentation submodule of `H` it does not depend on that choice; see
`Representation.relTransfer_sub_sum_mem`. -/
def relTransfer : Module.End R V := ∑ q : G ⧸ H, ρ q.out⁻¹

variable {ρ H}

/-- The relative norm sends `x` to `∑_{q ∈ G ⧸ H} ρ(q.out) x`, a sum over the chosen coset
representatives. -/
theorem relNorm_apply (x : V) : relNorm ρ H x = ∑ q : G ⧸ H, ρ q.out x := by
  simp [relNorm]

/-- The relative transfer sends `x` to `∑_{q ∈ G ⧸ H} ρ(q.out⁻¹) x`, a sum over the inverses of the
chosen coset representatives. -/
theorem relTransfer_apply (x : V) : relTransfer ρ H x = ∑ q : G ⧸ H, ρ q.out⁻¹ x := by
  simp [relTransfer]

variable (H) in
/-- An intertwining map commutes with the relative norm. -/
@[simp]
theorem IntertwiningMap.map_relNorm {W : Type*} [AddCommMonoid W] [Module R W]
    {σ : Representation R G W} (f : IntertwiningMap ρ σ) (x : V) :
    f (relNorm ρ H x) = relNorm σ H (f x) := by
  simp only [relNorm_apply, map_sum, f.isIntertwining]

/-- An intertwining map of representations of `G` commutes with the relative norm of the
restrictions along `φ : K →* G`. -/
@[simp]
theorem IntertwiningMap.map_relNorm_comp {K W : Type*} [Group K] [AddCommMonoid W] [Module R W]
    {σ : Representation R G W} (f : IntertwiningMap ρ σ) (φ : K →* G) (L : Subgroup K)
    [Fintype (K ⧸ L)] (x : V) :
    f (relNorm (ρ.comp φ) L x) = relNorm (σ.comp φ) L (f x) := by
  simpa only [IntertwiningMap.coe_res] using (f.res φ).map_relNorm L x

end Defs

section Norm

variable [Fintype G] {ρ H}

attribute [local instance] Subgroup.fintypeOfFinite Subgroup.fintypeQuotientOfFiniteIndex

/-- The norm of `G` is the relative norm of `H` evaluated on the norm of `H`. -/
theorem relNorm_norm_apply (x : V) :
    relNorm ρ H (Representation.norm (ρ.comp H.subtype) x) = ρ.norm x := by
  conv_rhs => rw [Representation.norm, LinearMap.sum_apply, H.sum_eq_sum_leftCosets fun g => ρ g x]
  rw [relNorm_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Representation.norm, map_sum, ← _root_.mul_apply_eq_comp, ← map_mul]

/-- The norm of `G` is the relative norm of `H` composed with the norm of `H`. -/
theorem relNorm_comp_norm :
    relNorm ρ H ∘ₗ Representation.norm (ρ.comp H.subtype) = ρ.norm :=
  LinearMap.ext relNorm_norm_apply

/-- The norm of `G` is the norm of `H` evaluated on the relative transfer of `H`. -/
theorem norm_relTransfer_apply (x : V) :
    Representation.norm (ρ.comp H.subtype) (relTransfer ρ H x) = ρ.norm x := by
  conv_rhs => rw [Representation.norm, LinearMap.sum_apply, H.sum_eq_sum_rightCosets fun g => ρ g x]
  rw [relTransfer_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp [Representation.norm, ← mul_apply_eq_comp, ← map_mul]

/-- The norm of `G` is the norm of `H` composed with the relative transfer of `H`. -/
theorem norm_comp_relTransfer :
    Representation.norm (ρ.comp H.subtype) ∘ₗ relTransfer ρ H = ρ.norm :=
  LinearMap.ext norm_relTransfer_apply

/-- The image of the norm of `G` is contained in the image of the norm of `H`. -/
theorem range_norm_le_range_norm_comp_subtype :
    LinearMap.range ρ.norm ≤ LinearMap.range (Representation.norm (ρ.comp H.subtype)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨relTransfer ρ H x, norm_relTransfer_apply x⟩

/-- The kernel of the norm of `H` is contained in the kernel of the norm of `G`. -/
theorem ker_norm_comp_subtype_le_ker_norm :
    LinearMap.ker (Representation.norm (ρ.comp H.subtype)) ≤ LinearMap.ker ρ.norm := by
  intro x hx
  rw [LinearMap.mem_ker, ← relNorm_norm_apply (H := H) x, LinearMap.mem_ker.mp hx, map_zero]

variable (ρ H)

/-- The relative transfer maps the kernel of the norm of `G` to the kernel of the norm of `H`. -/
def relTransferKerNorm :
    LinearMap.ker ρ.norm →ₗ[R]
      LinearMap.ker (Representation.norm (ρ.comp H.subtype)) :=
  (relTransfer ρ H).restrict fun x hx =>
    LinearMap.mem_ker.2 <| (norm_relTransfer_apply x).trans (LinearMap.mem_ker.mp hx)

/-- On underlying elements, `relTransferKerNorm` is the relative transfer. -/
@[simp]
theorem coe_relTransferKerNorm (x : LinearMap.ker ρ.norm) :
    (relTransferKerNorm ρ H x : V) = relTransfer ρ H x := by
  unfold relTransferKerNorm
  rfl

end Norm

section FixedVectors

variable {H}

variable [Fintype (G ⧸ H)]

/-- The relative norm sends `H`-fixed vectors to `G`-fixed vectors. -/
theorem relNorm_apply_eq_self {x : V} (hx : ∀ h : H, ρ h x = x) (g : G) :
    ρ g (relNorm ρ H x) = relNorm ρ H x := by
  rw [relNorm_apply, map_sum]
  refine Fintype.sum_bijective (g • ·) (MulAction.bijective g) _ _ fun q => ?_
  rw [← _root_.mul_apply_eq_comp, ← map_mul]
  exact ρ.apply_eq_apply_of_quotientGroup_mk_eq hx (QuotientGroup.mk_out_smul g q).symm

/-- **The relative norm of an `H`-fixed vector is computed by any transversal.** For a family `f`
whose classes exhaust `G ⧸ H` bijectively, the relative norm of an `H`-fixed vector `x` is
`∑ i, ρ (f i) x`. -/
theorem relNorm_apply_eq_sum_of_bijective {ι : Type*} [Fintype ι] (f : ι → G)
    (hf : Function.Bijective fun i ↦ ((f i : G) : G ⧸ H)) {x : V} (hx : ∀ h : H, ρ h x = x) :
    relNorm ρ H x = ∑ i, ρ (f i) x := by
  rw [relNorm_apply]
  exact (Fintype.sum_equiv (Equiv.ofBijective _ hf) _ _ fun i ↦
    ρ.apply_eq_apply_of_quotientGroup_mk_eq hx (QuotientGroup.out_eq' _).symm).symm

variable {ρ} in
/-- **The relative norm commutes with a map of representations along a group isomorphism**, on
`H`-fixed vectors. Here `e : G ≃* G'` carries `H` onto `H'` and `φ` intertwines `ρ` with `ρ'` along
`e`. -/
theorem map_relNorm_of_mulEquiv {G' V' : Type*} [Group G'] [AddCommMonoid V'] [Module R V']
    {ρ' : Representation R G' V'} (e : G ≃* G') (φ : V →ₗ[R] V')
    (hφ : ∀ g x, φ (ρ g x) = ρ' (e g) (φ x)) {H' : Subgroup G'} (he : ∀ g, e g ∈ H' ↔ g ∈ H)
    [Fintype (G' ⧸ H')] {x : V} (hx : ∀ h : H, ρ h x = x) :
    φ (relNorm ρ H x) = relNorm ρ' H' (φ x) := by
  have hx' (h' : H') : ρ' h' (φ x) = φ x := by
    have hh' : e.symm h' ∈ H := (he _).1 (by simp)
    simpa [hx ⟨_, hh'⟩] using (hφ (e.symm h') x).symm
  rw [relNorm_apply_eq_sum_of_bijective ρ' _ (Subgroup.mk_mulEquiv_out_bijective e he) hx',
    relNorm_apply, map_sum]
  simp only [hφ]

open scoped Pointwise in
/-- **The relative norm commutes with conjugation.** For the conjugates `W' = g U' g⁻¹` and
`W = g U g⁻¹` and a vector `x` fixed by `U'`, the relative norm of `W'` in `W` at `g x` is `g`
applied to the relative norm of `U'` in `U` at `x`. -/
theorem relNorm_apply_conj {U' U W' W : Subgroup G} [Fintype (U ⧸ U'.subgroupOf U)]
    [Fintype (W ⧸ W'.subgroupOf W)] {g : G} (h' : MulAut.conj g • U' = W')
    (h : MulAut.conj g • U = W) {x : V} (hx : ∀ u : U', ρ u x = x) :
    relNorm (ρ.comp W.subtype) (W'.subgroupOf W) (ρ g x) =
      ρ g (relNorm (ρ.comp U.subtype) (U'.subgroupOf U) x) := by
  subst h' h
  refine (map_relNorm_of_mulEquiv (Subgroup.equivSMul (MulAut.conj g) U) (ρ g) (fun u y ↦ ?_)
    (fun u ↦ ?_) fun u ↦ hx ⟨_, Subgroup.mem_subgroupOf.1 u.property⟩).symm
  · simp [← _root_.mul_apply_eq_comp, ← map_mul]
  · rw [Subgroup.mem_subgroupOf, Subgroup.mem_subgroupOf, Subgroup.equivSMul_apply_coe,
      Subgroup.smul_mem_pointwise_smul_iff]

/-- **The relative norm is transitive along a tower.** For subgroups `U'' ≤ U' ≤ U` and a vector `x`
fixed by `U''`, the relative norm of `U'` in `U` at the relative norm of `U''` in `U'` at `x` is the
relative norm of `U''` in `U` at `x`. -/
theorem relNorm_relNorm_apply {U'' U' U : Subgroup G} [Fintype (U' ⧸ U''.subgroupOf U')]
    [Fintype (U ⧸ U'.subgroupOf U)] [Fintype (U ⧸ U''.subgroupOf U)] (h' : U'' ≤ U') (h : U' ≤ U)
    {x : V} (hx : ∀ u : U'', ρ u x = x) :
    relNorm (ρ.comp U.subtype) (U'.subgroupOf U)
        (relNorm (ρ.comp U'.subtype) (U''.subgroupOf U') x) =
      relNorm (ρ.comp U.subtype) (U''.subgroupOf U) x := by
  have hfix (W : Subgroup G) (u : U''.subgroupOf W) : (ρ.comp W.subtype) u x = x := by
    simpa using hx ⟨_, Subgroup.mem_subgroupOf.1 u.property⟩
  have hle : U''.subgroupOf U ≤ U'.subgroupOf U := Subgroup.subgroupOf_mono U h'
  have : (U''.subgroupOf U).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U'.subgroupOf U ⧸ (U''.subgroupOf U).subgroupOf (U'.subgroupOf U))
  -- Read the inner relative norm inside `U`, through `U'.subgroupOf U ≃* U'`.
  have key := map_relNorm_of_mulEquiv (ρ := (ρ.comp U.subtype).comp (U'.subgroupOf U).subtype)
    (ρ' := ρ.comp U'.subtype) (H := (U''.subgroupOf U).subgroupOf (U'.subgroupOf U))
    (H' := U''.subgroupOf U') (Subgroup.subgroupOfEquivOfLe h) LinearMap.id (fun _ _ ↦ by simp)
    (fun _ ↦ by simp [Subgroup.mem_subgroupOf])
    fun u ↦ hfix U ⟨_, Subgroup.mem_subgroupOf.1 u.property⟩
  rw [LinearMap.id_apply, LinearMap.id_apply] at key
  rw [← key, relNorm_apply_eq_sum_of_bijective _ _ (Subgroup.mk_out_mul_out_bijective hle) (hfix U),
    relNorm_apply, relNorm_apply, Fintype.sum_prod_type]
  simp

/-- A linear map `φ` that is constant on the orbit of `x` takes the value `[G : H] • φ x` at the
relative norm of `x`. -/
theorem map_relNorm_of_forall_apply_eq {W : Type*} [AddCommMonoid W] [Module R W] (φ : V →ₗ[R] W)
    {x : V} (hφ : ∀ g : G, φ (ρ g x) = φ x) : φ (relNorm ρ H x) = H.index • φ x := by
  rw [relNorm_apply, map_sum, Finset.sum_congr rfl fun q _ => hφ q.out,
    Finset.sum_const, Finset.card_univ]
  simp [Subgroup.index, Nat.card_eq_fintype_card]

/-- On `G`-fixed vectors the relative norm is multiplication by the index. -/
theorem relNorm_apply_of_forall_apply_eq {x : V} (hx : ∀ g : G, ρ g x = x) :
    relNorm ρ H x = H.index • x :=
  map_relNorm_of_forall_apply_eq ρ LinearMap.id hx

/-- **The relative norm along a tower.** For subgroups `H' ≤ H` of finite index and an `H`-fixed
vector `x`, the relative norm of `H'` is `[H : H']` times the relative norm of `H`: each coset of
`H` is the union of `[H : H']` cosets of `H'`. -/
theorem relNorm_apply_eq_relIndex_nsmul_relNorm_apply {H' : Subgroup G} [Fintype (G ⧸ H')]
    (hle : H' ≤ H) {x : V} (hx : ∀ h : H, ρ h x = x) :
    relNorm ρ H' x = H'.relIndex H • relNorm ρ H x := by
  -- Let `G` act on `V` through `ρ`, so that `g • y` is `ρ g y` by definition.
  let _ : MulAction G V := MulAction.compHom V ρ
  have hsmul (g : G) (y : V) : g • y = ρ g y := rfl
  have key := Subgroup.sum_out_smul_eq_relIndex_nsmul hle (m := x) fun h hh ↦
    (hsmul h x).trans (hx ⟨h, hh⟩)
  simp only [hsmul] at key
  rw [relNorm_apply, relNorm_apply, key]

/-- **The normalized relative norm does not depend on the subgroup.** For subgroups `H' ≤ H` with
`[G : H']` invertible and an `H`-fixed vector `x`, dividing the relative norm by the index gives
the same vector for `H'` and for `H`. -/
theorem inverse_index_smul_relNorm_apply_of_le {H' : Subgroup G} [Fintype (G ⧸ H')]
    (hle : H' ≤ H) (hu : IsUnit (H'.index : R)) {x : V} (hx : ∀ h : H, ρ h x = x) :
    Ring.inverse (H'.index : R) • relNorm ρ H' x = Ring.inverse (H.index : R) • relNorm ρ H x := by
  rw [← Subgroup.relIndex_mul_index hle, Nat.cast_mul] at hu
  have hr := ((Nat.cast_commute _ _).isUnit_mul_iff.1 hu).1
  rw [relNorm_apply_eq_relIndex_nsmul_relNorm_apply ρ hle hx, ← Subgroup.relIndex_mul_index hle,
    Nat.cast_mul, Ring.inverse_mul (Or.inl hr), mul_smul, Ring.inverse_natCast_smul_nsmul hr]

/-- **The relative norm is constant on the `H`-fixed vectors of an orbit.** If `H` fixes both `x` and
`ρ g x`, their relative norms agree. The element `g` need not normalize `H`. -/
theorem relNorm_apply_apply {x : V} {g : G} (hx : ∀ h : H, ρ h x = x)
    (hgx : ∀ h : H, ρ h (ρ g x) = ρ g x) : relNorm ρ H (ρ g x) = relNorm ρ H x := by
  have hS : H ≤ ρ.stabilizer x := fun h hh ↦ mem_stabilizer.2 (hx ⟨h, hh⟩)
  have hS' : H ≤ ρ.stabilizer (ρ g x) := fun h hh ↦ mem_stabilizer.2 (hgx ⟨h, hh⟩)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le hS
  have := Subgroup.finiteIndex_of_le hS'
  have := Fintype.ofFinite (G ⧸ ρ.stabilizer x)
  have := Fintype.ofFinite (G ⧸ ρ.stabilizer (ρ g x))
  -- Conjugation by `g` carries the stabilizer of `x` onto that of `ρ g x`, so they have the same
  -- index.
  have hindex : H.relIndex (ρ.stabilizer (ρ g x)) = H.relIndex (ρ.stabilizer x) := by
    refine Nat.eq_of_mul_eq_mul_right
      (Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := ρ.stabilizer x))) ?_
    rw [Subgroup.relIndex_mul_index hS, ← Subgroup.relIndex_mul_index hS', stabilizer_conj]
    simp
  have hfix (h : ρ.stabilizer x) : ρ h x = x := mem_stabilizer.1 h.property
  rw [relNorm_apply_eq_relIndex_nsmul_relNorm_apply ρ hS hfix, ← hindex,
    relNorm_apply_eq_relIndex_nsmul_relNorm_apply ρ hS' fun h ↦ mem_stabilizer.1 h.property,
    ← map_relNorm_of_mulEquiv (MulAut.conj g) (ρ g) (fun u y ↦ ?_) (fun u ↦ ?_) hfix,
    relNorm_apply_eq_self ρ hfix]
  · simp [← _root_.mul_apply_eq_comp, ← map_mul]
  · simp [stabilizer_conj]

end FixedVectors

end Semiring

section LinHom

variable [CommSemiring R] [AddCommMonoid V] [Module R V] {H : Subgroup G} [Fintype (G ⧸ H)]

/-- The relative norm of the conjugation action on linear maps between two representations sums
`σ q.out ∘ f ∘ ρ q.out⁻¹` over the chosen coset representatives of `H`. -/
theorem relNorm_linHom_apply {W : Type*} [AddCommMonoid W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W) (f : V →ₗ[R] W) (x : V) :
    relNorm (linHom ρ σ) H f x = ∑ q : G ⧸ H, σ q.out (f (ρ q.out⁻¹ x)) := by
  simp only [relNorm_apply, LinearMap.sum_apply, linHom_apply, LinearMap.comp_apply]

/-- Averaging an `H`-equivariant linear map `f` over a left transversal of `H` via `relNorm`
produces a `G`-equivariant linear map. -/
theorem relNorm_linHom_apply_comm {W : Type*} [AddCommMonoid W] [Module R W]
    (ρ : Representation R G V) (σ : Representation R G W)
    {f : V →ₗ[R] W} (hf : ∀ h : H, ∀ x : V, f (ρ h x) = σ h (f x))
    (g : G) (x : V) :
    relNorm (linHom ρ σ) H f (ρ g x) = σ g (relNorm (linHom ρ σ) H f x) := by
  have hfix (h : H) : linHom ρ σ h f = f := by
    ext y
    rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← hf h,
      ← mul_apply_eq_comp (ρ h), ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have h := LinearMap.congr_fun (relNorm_apply_eq_self (linHom ρ σ) hfix g) (ρ g x)
  rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← mul_apply_eq_comp (ρ g⁻¹),
    ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h
  exact h.symm

/-- If `S` is a `G`-invariant submodule and `f` maps into `S`, then `relNorm (linHom ρ ρ) H f`
also maps into `S`. -/
theorem relNorm_linHom_mem (ρ : Representation R G V) {S : Submodule R V}
    (hS : ∀ g : G, ∀ x ∈ S, ρ g x ∈ S) {f : V →ₗ[R] V} (hf : ∀ x : V, f x ∈ S) (x : V) :
    relNorm (linHom ρ ρ) H f x ∈ S := by
  rw [relNorm_linHom_apply]
  exact Submodule.sum_mem S fun q _ ↦ hS q.out _ (hf _)

/-- If `S` is a `G`-invariant submodule and `f` fixes `S` pointwise, then `relNorm (linHom ρ ρ) H f`
acts on `S` as multiplication by the index `[G : H]`. -/
theorem relNorm_linHom_apply_of_mem (ρ : Representation R G V) {S : Submodule R V}
    (hS : ∀ g : G, ∀ x ∈ S, ρ g x ∈ S) {f : V →ₗ[R] V} (hf : ∀ x ∈ S, f x = x)
    {x : V} (hx : x ∈ S) :
    relNorm (linHom ρ ρ) H f x = H.index • x := by
  have hterm (q : G ⧸ H) : ρ q.out (f (ρ q.out⁻¹ x)) = x := by
    rw [hf _ (hS q.out⁻¹ x hx), ← mul_apply_eq_comp (ρ q.out), ← map_mul, mul_inv_cancel, map_one,
      one_apply_eq_self]
  rw [relNorm_linHom_apply, Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const,
    Finset.card_univ, Subgroup.index_eq_card, Nat.card_eq_fintype_card]

end LinHom

section Semifield

variable [Semifield R] [AddCommMonoid V] [Module R V] {H : Subgroup G} [Fintype (G ⧸ H)]

/-- **Averaging a projection.** If `S` is a `G`-invariant submodule, `f` is a projection onto `S`
and the index `[G : H]` is invertible, then `[G : H]⁻¹ • relNorm (linHom ρ ρ) H f` is again a
projection onto `S`. It is `G`-equivariant when `f` is `H`-equivariant, by
`Representation.relNorm_linHom_apply_comm`. -/
theorem isProj_inv_index_smul_relNorm_linHom (ρ : Representation R G V) {S : Submodule R V}
    (hS : ∀ g : G, ∀ x ∈ S, ρ g x ∈ S)
    {f : V →ₗ[R] V} (hf : LinearMap.IsProj S f) (hH : (H.index : R) ≠ 0) :
    LinearMap.IsProj S ((H.index : R)⁻¹ • relNorm (linHom ρ ρ) H f) where
  map_mem x := S.smul_mem _ (relNorm_linHom_mem ρ hS hf.map_mem x)
  map_id x hx := by
    rw [LinearMap.smul_apply, relNorm_linHom_apply_of_mem ρ hS hf.map_id hx,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, inv_mul_cancel₀ hH, one_smul]

end Semifield

section Ring

variable [CommRing R] [AddCommGroup V] [Module R V]
  (ρ : Representation R G V) (H : Subgroup G)

section Invariants

variable [Fintype (G ⧸ H)]

/-- The relative norm as a linear map from the `H`-invariants to the `G`-invariants. -/
def relNormInvariants :
    Representation.invariants (ρ.comp H.subtype) →ₗ[R] ρ.invariants :=
  (relNorm ρ H).restrict fun x hx =>
    (mem_invariants ρ _).2 (ρ.relNorm_apply_eq_self ((mem_invariants _ x).1 hx))

/-- On underlying elements, `relNormInvariants` is the relative norm. -/
@[simp]
theorem coe_relNormInvariants (x : Representation.invariants (ρ.comp H.subtype)) :
    (relNormInvariants ρ H x : V) = relNorm ρ H x := by
  unfold relNormInvariants
  rfl

end Invariants

section Coinvariants

variable {ρ H}

variable [Fintype (G ⧸ H)]

/-- Modulo the augmentation submodule of `G`, the relative transfer is multiplication by the
index. -/
theorem relTransfer_sub_index_nsmul_mem (x : V) :
    relTransfer ρ H x - H.index • x ∈ Coinvariants.ker ρ := by
  rw [relTransfer_apply, H.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact sum_apply_sub_card_nsmul_mem_coinvariantsKer ρ _ (fun q : G ⧸ H ↦ (q.out : G)⁻¹) x

/-- Modulo the augmentation submodule of `G`, the relative norm is multiplication by the index. -/
theorem relNorm_sub_index_nsmul_mem (x : V) :
    relNorm ρ H x - H.index • x ∈ Coinvariants.ker ρ := by
  rw [relNorm_apply, H.index_eq_card, Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact sum_apply_sub_card_nsmul_mem_coinvariantsKer ρ _ (fun q : G ⧸ H ↦ q.out) x

/-- The relative transfer carries the augmentation submodule of `G` into the augmentation
submodule of `H`; it is therefore the transfer of `H` on coinvariants. -/
theorem relTransfer_mem_coinvariantsKer {x : V} (hx : x ∈ Coinvariants.ker ρ) :
    relTransfer ρ H x ∈ Coinvariants.ker (ρ.comp H.subtype) := by
  have hmem : ∀ (g : G) (q : G ⧸ H), (g * ((g⁻¹ • q).out : G))⁻¹ * (q.out : G) ∈ H := by
    intro g q
    refine QuotientGroup.eq.mp ?_
    rw [← QuotientGroup.mk_out_smul, smul_inv_smul, QuotientGroup.out_eq']
  have hgrp : ∀ (g : G) (q : G ⧸ H),
      ((g * ((g⁻¹ • q).out : G))⁻¹ * (q.out : G))⁻¹ * ((g⁻¹ • q).out : G)⁻¹ =
        (q.out : G)⁻¹ * g := fun g q => by group
  have hmap : (Coinvariants.ker ρ).map (relTransfer ρ H) ≤
      Coinvariants.ker (ρ.comp H.subtype) := by
    rw [Coinvariants.ker, Submodule.map_span_le]
    rintro _ ⟨⟨g, y⟩, rfl⟩
    have hreindex : ∑ q : G ⧸ H, ρ (q.out : G)⁻¹ y =
        ∑ q : G ⧸ H, ρ (((g⁻¹ • q).out : G))⁻¹ y :=
      (Fintype.sum_bijective (g⁻¹ • ·) (MulAction.bijective _) _ _ fun _ => rfl).symm
    have hsum : relTransfer ρ H (ρ g y - y) =
        ∑ q : G ⧸ H, (ρ (q.out : G)⁻¹ (ρ g y) - ρ (((g⁻¹ • q).out : G))⁻¹ y) := by
      rw [map_sub, relTransfer_apply, relTransfer_apply, hreindex, ← Finset.sum_sub_distrib]
    rw [hsum]
    refine Submodule.sum_mem _ fun q _ => ?_
    refine Coinvariants.mem_ker_of_eq
      (⟨(g * ((g⁻¹ • q).out : G))⁻¹ * (q.out : G), hmem g q⟩⁻¹)
      (ρ (((g⁻¹ • q).out : G))⁻¹ y) _ ?_
    congr 1
    rw [MonoidHom.comp_apply, ← _root_.mul_apply_eq_comp, ← map_mul, ← _root_.mul_apply_eq_comp,
      ← map_mul]
    congr 1
    exact congrArg ρ (hgrp g q)
  exact hmap ⟨x, hx, rfl⟩

/-- **The relative transfer is computed by any transversal, modulo the augmentation submodule of
`H`.** `relTransfer` sums `ρ q.out⁻¹` over the transversal `Quotient.out`; any family `f` whose
classes exhaust `G ⧸ H` bijectively computes the same element of the coinvariants. -/
theorem relTransfer_sub_sum_mem {ι : Type*} [Fintype ι] (f : ι → G)
    (hf : Function.Bijective fun i => ((f i : G) : G ⧸ H)) (x : V) :
    relTransfer ρ H x - ∑ i, ρ (f i)⁻¹ x ∈ Coinvariants.ker (ρ.comp H.subtype) := by
  set e : ι ≃ G ⧸ H := Equiv.ofBijective _ hf
  rw [relTransfer_apply, ← Equiv.sum_comp e.symm fun i => ρ (f i)⁻¹ x, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun q _ => ?_
  -- Two representatives of the coset `q` differ by an element of `H`.
  have hq : (f (e.symm q))⁻¹ * (q.out : G) ∈ H :=
    QuotientGroup.eq.mp ((e.apply_symm_apply q).trans q.out_eq'.symm)
  have hg : H.subtype ⟨(f (e.symm q))⁻¹ * (q.out : G), hq⟩⁻¹ * (f (e.symm q))⁻¹ =
      ((q.out : G))⁻¹ := by
    rw [Subgroup.subtype_apply, InvMemClass.coe_inv, Subgroup.coe_mk]
    group
  refine Coinvariants.mem_ker_of_eq (ρ := ρ.comp H.subtype) ⟨_, hq⟩⁻¹
    (ρ (f (e.symm q))⁻¹ x) _ ?_
  congr 1
  rw [MonoidHom.comp_apply, ← _root_.mul_apply_eq_comp, ← map_mul, hg]

/-- **The relative transfer commutes with a map of representations along a group isomorphism**,
modulo the augmentation submodule of `H'`. Here `e : G ≃* G'` carries `H` onto `H'` and `φ`
intertwines `ρ` with `ρ'` along `e`. -/
theorem relTransfer_map_sub_mem {G' V' : Type*} [Group G'] [AddCommGroup V'] [Module R V']
    {ρ' : Representation R G' V'} (e : G ≃* G') (φ : V →ₗ[R] V')
    (hφ : ∀ g x, φ (ρ g x) = ρ' (e g) (φ x)) {H' : Subgroup G'}
    (he : H.map (e : G →* G') = H') [Fintype (G' ⧸ H')] (x : V) :
    φ (relTransfer ρ H x) - relTransfer ρ' H' (φ x) ∈ Coinvariants.ker (ρ'.comp H'.subtype) := by
  subst he
  -- Carrying the `Quotient.out` transversal of `H` across `e` gives a transversal of `H'`, but
  -- not the one `Quotient.out` picks there.
  simpa [relTransfer_apply, hφ, sub_mem_comm_iff] using relTransfer_sub_sum_mem _
    (Subgroup.mk_mulEquiv_out_bijective e fun _ => by simp) (φ x)

/-- **The relative transfer is transitive along a tower `K ≤ H ≤ G`, modulo the augmentation
submodule of `K`.** Transferring from `G` to `H` and then from `H` to `K` agrees with the
transfer from `G` to `K`. -/
theorem relTransfer_relTransfer_sub_relTransfer_mem {K : Subgroup G} (hKH : K ≤ H)
    [Fintype (G ⧸ K)] [Fintype (H ⧸ K.subgroupOf H)] (x : V) :
    relTransfer (ρ.comp H.subtype) (K.subgroupOf H) (relTransfer ρ H x) - relTransfer ρ K x ∈
      Coinvariants.ker (ρ.comp K.subtype) := by
  -- The composite transfer sums over the products `p.out * k.out` of the two chosen
  -- transversals, which form a transversal of `K` in `G` but not the one `Quotient.out` picks.
  -- Squeezed: unsqueezed, this `simpa` roughly doubles the elaboration time of the proof.
  simpa only [relTransfer_apply, map_sum, MonoidHom.coe_comp, Subgroup.coe_subtype,
    Function.comp_apply, InvMemClass.coe_inv, sub_mem_comm_iff, mul_inv_rev, map_mul,
    _root_.mul_apply_eq_comp, Fintype.sum_prod_type] using
    relTransfer_sub_sum_mem _ (Subgroup.mk_out_mul_out_bijective hKH) x

end Coinvariants

end Ring

/-! ### Finite Fourier inversion for operators commuting up to a bicharacter -/

section Fourier

variable {k E P Q : Type*} [Field k] [AddCommGroup E] [Module k E] [CommGroup P] [CommGroup Q]
  {σ : Representation k P E} {τ : Representation k Q E} {c : P → Q →* k}
  {KP NP : Subgroup P} {KQ NQ : Subgroup Q}
  [Fintype (KP ⧸ NP.subgroupOf KP)] [Fintype (KQ ⧸ NQ.subgroupOf KQ)]

/-- **Finite Fourier inversion.** Let `σ` and `τ` be representations of commutative groups `P` and
`Q` on the same space with `σ(p) τ(q) = c (p, q) τ(q) σ(p)`. Let `N_P ≤ K_P` and `N_Q ≤ K_Q` be
pairs of subgroups of finite index for which `c` is trivial on `N_P × K_Q` and on `K_P × N_Q`, and
such that `N_P` is the subgroup of `K_P` orthogonal to `K_Q`. For `v` fixed by `σ(N_P)`,
`∑_{b ∈ K_Q / N_Q} τ(b)⁻¹ ∑_{a ∈ K_P / N_P} σ(a) τ(b) v = [K_Q : N_Q] v`. -/
theorem sum_inv_relNorm_apply
    (hc : ∀ p q (ξ : E), σ p (τ q ξ) = c p q • τ q (σ p ξ))
    (h₁ : ∀ p ∈ NP, ∀ q ∈ KQ, c p q = 1) (h₂ : ∀ p ∈ KP, ∀ q ∈ NQ, c p q = 1)
    (h₃ : ∀ p ∈ KP, (∀ q ∈ KQ, c p q = 1) → p ∈ NP) {v : E} (hv : ∀ p ∈ NP, σ p v = v) :
    ∑ b : KQ ⧸ NQ.subgroupOf KQ,
        τ (b.out : Q)⁻¹ (relNorm (σ.comp KP.subtype) (NP.subgroupOf KP) (τ (b.out : Q) v)) =
      Fintype.card (KQ ⧸ NQ.subgroupOf KQ) • v := by
  classical
  have hconj (p : P) (q : Q) : τ q⁻¹ (σ p (τ q v)) = c p q • σ p v := by
    rw [hc, map_smul, inv_self_apply]
  -- The trivial coset is the only one whose representative is orthogonal to `K_Q`.
  have hone (a : KP ⧸ NP.subgroupOf KP) : (∀ q ∈ KQ, c (a.out : P) q = 1) ↔ a = 1 := by
    conv_rhs => rw [← QuotientGroup.out_eq' a]
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    exact ⟨h₃ _ a.out.property, fun h q hq ↦ h₁ _ h q hq⟩
  simp_rw [relNorm_apply, map_sum, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    hconj]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, MonoidHom.sum_quotient_subgroupOf_out _ (h₂ _ (Subtype.prop _)),
    hone, ite_smul, zero_smul, Finset.sum_ite_eq' Finset.univ (1 : KP ⧸ NP.subgroupOf KP),
    Finset.mem_univ, ite_true, Nat.cast_smul_eq_nsmul]
  rw [hv _ (h₃ _ (Subtype.prop _) ((hone 1).2 rfl))]

end Fourier

end Representation
