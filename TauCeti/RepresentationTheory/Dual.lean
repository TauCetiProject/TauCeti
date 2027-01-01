/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Tensor.External
public import TauCeti.LinearAlgebra.LinearEquiv.Basic
public import TauCeti.RepresentationTheory.Invariants
public import TauCeti.RingTheory.PicardGroup.Contraction
import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.Algebra.Module.Torsion.Free.Quotient
import TauCeti.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.SpecialLinearGroup
import TauCeti.RepresentationTheory.Coinvariants
import TauCeti.RepresentationTheory.LinHom.Basic

/-!
# Invariants of the dual representation

The inverse automorphism of the dual representation is the transpose of the original
representation's automorphism.

The dual `ρ.dual` of a representation acts on functionals by `ψ ↦ ψ ∘ ρ g⁻¹`, so a functional
invariant for it is exactly one that the action of `G` on the space leaves unchanged:
`ψ (ρ g u) = ψ u`.  That characterization of membership in `ρ.dual.invariants` is all a
construction out of an invariant functional, or of one, ever needs.

The invariant functionals are exactly the functionals killing the coinvariant kernel, so over a
field and in finite dimensions they are the `k`-dual of the coinvariants `V ⧸ ⟨ρ g v - v⟩`;
in particular there are as many of them as the dimension of the coinvariants, for every group.
Over a domain the coinvariants can have torsion, which no functional sees. More generally, let an
invariant pairing identify a representation `Y` with the dual of a finitely generated `X`, as the
characters and the cocharacters of a torus. Then the map from the coinvariants of `X` to the dual of
the invariants of `Y` has the torsion as its kernel, and it is surjective over a principal ideal
domain.

Counting those invariants against `ρ.invariants` needs only an invertible `|G|`. An invariant
functional factors through the averaging projection onto `ρ.invariants`, and every functional on
`ρ.invariants` extends through it, so the invariant functionals are the `k`-dual of
`ρ.invariants`. Over a field the two spaces of invariants have the same `finrank`, hence the same
dimension if `ρ.invariants` is finite-dimensional.

For a one-dimensional representation the dual is the inverse character: `Dual V ⊗ V` is the trivial
line.

If `g` fixes pointwise the hyperplane `ker ℓ` cut out by a linear form `ℓ`, then `ρ.dual g` moves
every linear form by a multiple of `ℓ`, and conversely. This is the divisibility behind the
divided-difference operator of a pseudoreflection.

Applied to `Dual X ⊗ Y`, whose invariants are the intertwiners `X → Y` and whose dual is
`Dual Y ⊗ X`, this counts intertwiners in both directions alike. The invariant bilinear forms of `ρ`
are the intertwiners into `ρ.dual`, so counting them is counting invariants of a dual.

For finite projective modules, duality also distributes over the internal tensor product:
the tensor product of the duals is the dual of the tensor product, through
`TensorProduct.dualDistribEquiv`.

## Main results

* `TauCeti.Representation.mem_invariants_dual_iff`: a functional is invariant for `ρ.dual` exactly
  when the action of `G` leaves it unchanged, with
  `TauCeti.Representation.apply_of_mem_invariants_dual` the elimination direction.
* `Representation.dualAnnihilator_coinvariantsKer`,
  `Representation.finrank_coinvariants_eq_finrank_invariants_dual`: the invariant
  functionals are the annihilator of the coinvariant kernel. So over a field **the coinvariants and
  the invariants of the dual have the same `finrank`**, for any group. The equality holds over a
  commutative ring if the coinvariants modulo torsion are free, for instance for finitely generated
  modules over a principal ideal domain.
* `Representation.coinvariantsPairing`: the pairing of coinvariants with invariants given by an
  invariant pairing of two representations.
* `Representation.ker_coinvariantsPairing_eq_torsion`,
  `Representation.coinvariantsPairing_surjective`: let a pairing identify `Y` with the dual of `X`.
  Over a domain, the coinvariants of `X` modulo torsion embed into the dual of the invariants of `Y`
  if they are finitely generated. The map onto this dual is surjective if they are reflexive. So
  **for finitely generated `X` over a principal ideal domain the coinvariants of `X` modulo torsion
  are the dual of the invariants of `Y`**. This isomorphism is
  `Representation.coinvariantsQuotTorsionEquiv`.
* `Representation.dualRestrict_comp_subtype_bijective_of_isUnit_natCard`,
  `Representation.dualInvariantsEquivOfIsUnit`: if `|G|` is invertible in the commutative ring `k`,
  **the invariants of the dual are the dual of the invariants**, by restriction of functionals.
* `TauCeti.Representation.finrank_invariants_dual`: if `|G|` is invertible in the field `k`, **the
  invariants of the dual and those of the representation have the same `finrank`**, hence the same
  dimension if the latter are finite-dimensional.
* `Representation.dualInvariantsEquivOfProjection`: a projection onto the fixed space identifies
  invariant functionals with its dual when precomposition by the action preserves the projection
  and precomposition by the projection preserves every invariant functional.
* `Representation.sub_dual_apply_mem_span_singleton`: if `g` fixes the hyperplane `ker ℓ`
  pointwise, then `ρ.dual g` moves every linear form by a multiple of `ℓ`; by
  `Representation.forall_sub_dual_apply_mem_span_singleton_iff`, this characterizes the elements
  fixing `ker ℓ` pointwise.
* `Representation.finrank_intertwiningMap_dual_linHom`: if the `k`-module `Hom_k(V, W)` is
  reflexive, for instance finitely generated and projective, the intertwiners `ρ → σ` have the same
  rank as the intertwiners from the dual of `Hom_k(ρ, σ)` to the trivial representation on `k`.
* `Representation.dual_comp`: restricting along a group homomorphism commutes with taking duals.
* `Representation.dual_apply_eq_one_iff`: over a field, `g` acts trivially on the dual exactly
  when it acts trivially on the space, so `Representation.dual_injective_iff`: the dual is
  faithful exactly when the representation is.
* `Representation.dualHomEquiv_surjective_iff`: for finite-dimensional `V`, an intertwining map
  `V → W^*` is injective exactly when its transpose `W → V^*` is surjective.
* `Representation.range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff`: on a finite free module
  `V`, the image of the dual contains `SL(V*)` exactly when the image of `ρ` contains `SL(V)`.
* `Representation.mem_invariants_dual_tprod_iff`: when `dualTensorHom` is injective, a tensor in
  `Dual V ⊗ W` is invariant exactly when its linear map `V → W` is equivariant.
* `Representation.dualTprodEquivDualDualTprod`: `Dual W ⊗ V` is the dual of `Dual V ⊗ W` as
  representations.
* `Representation.tprodDual`: for finite projective modules, the internal tensor product of
  the duals is the dual of the internal tensor product, with
  `Representation.tprodDual_tmul_apply_tmul` its evaluation on pure tensors.
* `Representation.dualTprodEquivTrivial`: for an invertible module `V`, such as a line, the
  contraction `Dual V ⊗ V → k` is an equivalence onto the trivial representation.
* `FDRep.finrank_invariants_dual_tprod`: the intertwiners `X → Y` are as many as the invariants
  of `Dual X ⊗ Y`.
* `FDRep.finrank_hom_comm`: when `|G|` is invertible in `k`, there are as many
  intertwiners `X → Y` as `Y → X`.
-/

public section

namespace Representation

/-- The inverse linear automorphism of the dual representation is the transpose of the
original representation's linear automorphism. -/
theorem generalLinearEquiv_dual_asGroupHom_symm
    {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V] [Module R V]
    (ρ : Representation R G V) (g : G) :
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (Module.Dual R V))
      (ρ.dual.asGroupHom g)).symm =
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R V) (ρ.asGroupHom g)).dualMap := by
  rw [LinearEquiv.symm_eq_inv, ← map_inv, ← map_inv]
  ext φ v
  simp only [LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
    asGroupHom_apply, dual_apply, inv_inv, Module.Dual.transpose_apply,
    LinearEquiv.dualMap_apply, LinearMap.comp_apply]

/-- The dual of a representation restricted along `f` is the restriction of the dual along `f`. -/
@[simp]
theorem dual_comp {R G H V : Type*} [CommSemiring R] [Group G] [Group H] [AddCommMonoid V]
    [Module R V] (ρ : Representation R G V) (f : H →* G) :
    dual (ρ.comp f) = ρ.dual.comp f := by
  ext
  simp

/-- An element acting trivially on a module also acts trivially on its dual. -/
theorem ker_le_ker_dual {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V]
    [Module R V] (ρ : Representation R G V) : ρ.ker ≤ ρ.dual.ker := by
  intro g hg
  rw [MonoidHom.mem_ker]
  have hinv := MonoidHom.mem_ker.mp (ρ.ker.inv_mem hg)
  ext ℓ x
  simp [dual_apply, hinv, Module.End.one_eq_id, Module.Dual.transpose_apply]

/-- **Containing the special linear group is invariant under duality.** For a representation `ρ` of
a group on a finite free module `V`, the image of the dual representation contains `SL(V*)` exactly
when the image of `ρ` contains `SL(V)`. -/
theorem range_toGeneralLinearGroup_le_range_asGroupHom_dual_iff {R G V : Type*} [CommRing R]
    [Group G] [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]
    (ρ : Representation R G V) :
    (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := Module.Dual R V)).range ≤
        ρ.dual.asGroupHom.range ↔
      (SpecialLinearGroup.toGeneralLinearGroup (R := R) (V := V)).range ≤ ρ.asGroupHom.range := by
  -- `g` acts on the dual by the transpose of `A` exactly when `g⁻¹` acts on `V` by `A`.
  have key (A : SpecialLinearGroup R V) (g : G) :
      ρ.dual.asGroupHom g = SpecialLinearGroup.toGeneralLinearGroup A.dualMap ↔
        ρ.asGroupHom g⁻¹ = SpecialLinearGroup.toGeneralLinearGroup A := by
    simp only [Units.ext_iff, LinearMap.ext_iff, SpecialLinearGroup.coe_toGeneralLinearGroup_apply,
      asGroupHom_apply]
    rw [forall_comm]
    refine forall_congr' fun v ↦ ?_
    rw [← (Module.eval_apply_injective (V := V) R).eq_iff, LinearMap.ext_iff]
    simp [Module.Dual.transpose_apply]
  simp only [IsMemLE.le_iff_mem_imp_mem, MonoidHom.mem_range, forall_exists_index,
    forall_apply_eq_imp_iff, SpecialLinearGroup.dualMap_surjective.forall, key]
  exact forall_congr' fun A ↦
    (inv_surjective.exists (p := (ρ.asGroupHom · = SpecialLinearGroup.toGeneralLinearGroup A))).symm

/-- The dual action sends a linear form `f` to `f ∘ ρ g⁻¹`. -/
theorem dual_apply_apply {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V]
    [Module R V] (ρ : Representation R G V) (g : G) (f : Module.Dual R V) (v : V) :
    ρ.dual g f v = f (ρ g⁻¹ v) :=
  (rfl)

open scoped _root_.TensorProduct in
/-- **`dualTensorHom` is equivariant**, evaluated at a vector: the linear map `V → W` attached to
`g x`, for `x : Dual V ⊗ W`, sends `v` to `σ g` applied to the value of the one attached to `x` at
`ρ g⁻¹ v`. The unapplied form is `Representation.dualTensorHom_comm`. -/
theorem dualTensorHom_dual_tprod_apply {R G V W : Type*} [CommSemiring R] [Group G]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W] (ρ : Representation R G V)
    (σ : Representation R G W) (g : G) (x : Module.Dual R V ⊗[R] W) (v : V) :
    dualTensorHom R V W (ρ.dual.tprod σ g x) v = σ g (dualTensorHom R V W x (ρ g⁻¹ v)) := by
  simpa only [tprod_apply, LinearMap.comp_apply, linHom_apply] using
    LinearMap.congr_fun (LinearMap.congr_fun (dualTensorHom_comm ρ σ g) x) v

open scoped _root_.TensorProduct in
/-- A tensor in `Dual V ⊗ W` is invariant exactly when the linear map `V → W` attached to it is
equivariant, provided that `dualTensorHom : Dual V ⊗ W → Hom(V, W)` is injective. This holds for
finite projective `V` (`dualTensorHom_bijective`), and for arbitrary `V` when `W` is the total
fraction ring of `R` (`TauCeti.dualTensorHom_injective_of_isFractionRing`). -/
theorem mem_invariants_dual_tprod_iff {R G V W : Type*} [CommRing R] [Group G]
    [AddCommMonoid V] [Module R V] [AddCommGroup W] [Module R W] {ρ : Representation R G V}
    {σ : Representation R G W} (h : Function.Injective (dualTensorHom R V W))
    {x : Module.Dual R V ⊗[R] W} :
    x ∈ (ρ.dual.tprod σ).invariants ↔
      ∀ (g : G) (v : V), dualTensorHom R V W x (ρ g v) = σ g (dualTensorHom R V W x v) := by
  rw [mem_invariants]
  refine ⟨fun hx g v ↦ ?_, fun hx g ↦ h (LinearMap.ext fun v ↦ ?_)⟩
  · rw [← hx g, dualTensorHom_dual_tprod_apply, hx g, inv_self_apply]
  · rw [dualTensorHom_dual_tprod_apply, ← hx, self_inv_apply]

section Field

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
variable (ρ : Representation K G V) {g : G} {ℓ : Module.Dual K V}

/-- If `g` fixes pointwise the hyperplane `ker ℓ`, then under the contragredient action `g` moves
every linear form `φ` by a multiple of `ℓ`: the form `φ - g • φ` vanishes on `ker ℓ`. -/
theorem sub_dual_apply_mem_span_singleton (hℓ : LinearMap.ker ℓ ≤ LinearMap.ker (ρ g - 1))
    (φ : Module.Dual K V) : φ - ρ.dual g φ ∈ K ∙ ℓ := by
  rw [← LinearMap.range_dualMap_dual_eq_span_singleton,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
  intro v hv
  have hgv : ρ g v = v := by
    simpa [sub_eq_zero] using hℓ hv
  have hginv : ρ g⁻¹ v = v := ρ.inv_apply_eq_iff.2 hgv.symm
  simp [Module.Dual.transpose_apply, hginv]

variable {ρ} in
/-- Under the contragredient action, `g` moves every linear form by a multiple of `ℓ` exactly
when `g` fixes pointwise the hyperplane `ker ℓ`. -/
theorem forall_sub_dual_apply_mem_span_singleton_iff :
    (∀ φ : Module.Dual K V, φ - ρ.dual g φ ∈ K ∙ ℓ) ↔
      LinearMap.ker ℓ ≤ LinearMap.ker (ρ g - 1) := by
  refine ⟨fun h v hv ↦ ?_, fun hℓ ↦ ρ.sub_dual_apply_mem_span_singleton hℓ⟩
  -- Every linear form takes the same value at `ρ g⁻¹ v` as at `v`, since `ℓ v = 0`.
  have hginv : ρ g⁻¹ v = v := by
    rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (h φ)
    have hcv := LinearMap.congr_fun hc v
    simp only [LinearMap.smul_apply, LinearMap.mem_ker.1 hv, smul_zero, LinearMap.sub_apply,
      dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply] at hcv
    rw [map_sub, ← neg_sub, ← hcv, neg_zero]
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
  exact (ρ.inv_apply_eq_iff.1 hginv).symm

variable {ρ} in
/-- Over a field, `g` acts trivially on the dual exactly when it acts trivially on `V`, since
linear forms separate the points of `V`. This is the case `ℓ = 0` of
`Representation.forall_sub_dual_apply_mem_span_singleton_iff`. -/
theorem dual_apply_eq_one_iff : ρ.dual g = 1 ↔ ρ g = 1 := by
  have h := forall_sub_dual_apply_mem_span_singleton_iff (ρ := ρ) (g := g) (ℓ := 0)
  rw [LinearMap.ker_zero, top_le_iff, LinearMap.ker_eq_top, sub_eq_zero] at h
  simp only [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot, sub_eq_zero] at h
  rw [← h, LinearMap.ext_iff]
  exact forall_congr' fun φ ↦ eq_comm

/-- A representation over a field and its dual have the same kernel. -/
@[simp]
theorem ker_dual : ρ.dual.ker = ρ.ker := by
  ext g
  simp only [MonoidHom.mem_ker, dual_apply_eq_one_iff]

/-- Over a field, the dual representation is faithful exactly when the representation is. -/
theorem dual_injective_iff : Function.Injective ρ.dual ↔ Function.Injective ρ := by
  simp only [injective_iff_map_eq_one, dual_apply_eq_one_iff]

/-- For a finite-dimensional `V`, an intertwining map `f : V → W^*` is injective exactly when its
transpose `W → V^*` is surjective: every linear form on `V` is then `v ↦ f v w` for some `w`. -/
@[simp]
theorem dualHomEquiv_surjective_iff {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K V] {ρ : Representation K G V} {σ : Representation K G W}
    {f : IntertwiningMap ρ σ.dual} :
    Function.Surjective (dualHomEquiv ρ σ f) ↔ Function.Injective f := by
  have h : ⇑(dualHomEquiv ρ σ f) = f.toLinearMap.flip :=
    funext fun w ↦ LinearMap.ext fun v ↦ by simp
  rw [h, LinearMap.flip_surjective_iff₁, IntertwiningMap.coe_toLinearMap]

end Field

end Representation

namespace TauCeti

open _root_.Module (finrank)

namespace Representation

/-! ### Invariant functionals -/

section Group

variable {k G V : Type*} [CommRing k] [Group G] [AddCommMonoid V] [Module k V]

/-- **A functional is invariant for the dual of a representation exactly when the action of `G`
leaves it unchanged.** -/
theorem mem_invariants_dual_iff {ρ : Representation k G V} {ψ : Module.Dual k V} :
    ψ ∈ ρ.dual.invariants ↔ ∀ (g : G) (u : V), ψ (ρ g u) = ψ u := by
  constructor
  · intro hψ g u
    have h := DFunLike.congr_fun (hψ g⁻¹) u
    simpa [Representation.dual_apply, Module.Dual.transpose_apply] using h
  · refine fun h g => LinearMap.ext fun u => ?_
    simpa [Representation.dual_apply, Module.Dual.transpose_apply] using h g⁻¹ u

/-- A functional invariant for the dual of a representation is unchanged by the action. -/
@[grind =]
theorem apply_of_mem_invariants_dual {ρ : Representation k G V} {ψ : Module.Dual k V}
    (hψ : ψ ∈ ρ.dual.invariants) (g : G) (u : V) : ψ (ρ g u) = ψ u :=
  mem_invariants_dual_iff.mp hψ g u

end Group

/-! ### Counting the invariants of a dual -/

section Averaging

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **An invariant functional factors through the averaging projection**: averaging `u` over the
group does not change its value under a functional the action leaves unchanged. -/
theorem apply_averageMap_of_mem_invariants_dual [Fintype G] [Invertible (Fintype.card G : k)]
    {ρ : Representation k G V} {ψ : Module.Dual k V} (hψ : ψ ∈ ρ.dual.invariants) (u : V) :
    ψ (ρ.averageMap u) = ψ u := by
  rw [Representation.averageMap_apply, map_smul, map_sum]
  simp only [apply_of_mem_invariants_dual hψ, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    nsmul_eq_mul, ← mul_assoc, invOf_mul_self, one_mul]

end Averaging

section Projection

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) {p : V →ₗ[k] V} (hp : LinearMap.IsProj ρ.invariants p)
  (hact : ∀ g v, p (ρ g v) = p v) (hdual : ∀ ψ ∈ ρ.dual.invariants, ∀ v, ψ (p v) = ψ v)

include hact hdual in
/-- The invariant functionals are those that precomposition with the projection fixes. Every
invariant functional is fixed by `hdual`. A fixed functional is invariant by `hact`. -/
private theorem _root_.Representation.invariants_dual_eq_fixedSubmodule :
    ρ.dual.invariants = (LinearMap.lcomp k k p).fixedSubmodule := by
  ext ψ
  rw [LinearMap.mem_fixedSubmodule_iff]
  refine ⟨fun hψ ↦ LinearMap.ext (hdual ψ hψ), fun h ↦ mem_invariants_dual_iff.2 fun g v ↦ ?_⟩
  have hv (w : V) : ψ (p w) = ψ w := LinearMap.congr_fun h w
  rw [← hv, hact, hv]

/-- Restriction identifies invariant functionals with the dual of the fixed space given a
projection onto the fixed space that is unchanged by precomposition with the action and leaves
every invariant functional unchanged under precomposition. The inverse extends a functional
by precomposing with the projection. -/
noncomputable def _root_.Representation.dualInvariantsEquivOfProjection :
    ρ.dual.invariants ≃ₗ[k] Module.Dual k ρ.invariants :=
  (LinearEquiv.ofEq _ _ (ρ.invariants_dual_eq_fixedSubmodule hact hdual)).trans
    hp.fixedSubmoduleLcompEquiv

/-- The projection equivalence restricts an invariant functional to the fixed space. -/
@[simp]
theorem _root_.Representation.dualInvariantsEquivOfProjection_apply (ψ : ρ.dual.invariants)
    (v : ρ.invariants) :
    ρ.dualInvariantsEquivOfProjection hp hact hdual ψ v = ψ.val v := by
  simp [Representation.dualInvariantsEquivOfProjection]

/-- The inverse projection equivalence extends a functional by precomposing with the
projection onto the fixed space. -/
@[simp]
theorem _root_.Representation.dualInvariantsEquivOfProjection_symm_apply
    (χ : Module.Dual k ρ.invariants) (v : V) :
    ((ρ.dualInvariantsEquivOfProjection hp hact hdual).symm χ).val v = χ (hp.codRestrict v) := by
  simp [Representation.dualInvariantsEquivOfProjection]

end Projection

section InvertibleOrder

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **Invariant functionals are the functionals on the invariants** when `|G|` is invertible in `k`:
restricting an invariant functional to `ρ.invariants` is a bijection onto the `k`-dual of
`ρ.invariants`. An invariant functional factors through the averaging projection onto
`ρ.invariants` (`apply_averageMap_of_mem_invariants_dual`), and every functional on `ρ.invariants`
extends through that projection to an invariant one. For a group that acts through finitely many
operators, see `Representation.dualRestrict_comp_subtype_bijective_of_isUnit_ncard_range`. -/
theorem _root_.Representation.dualRestrict_comp_subtype_bijective_of_isUnit_natCard
    (hG : IsUnit (Nat.card G : k)) (ρ : Representation k G V) :
    Function.Bijective (ρ.invariants.dualRestrict ∘ₗ ρ.dual.invariants.subtype) := by
  cases finite_or_infinite G
  · let _ := Fintype.ofFinite G
    let _ : Invertible (Fintype.card G : k) := (Nat.card_eq_fintype_card (α := G) ▸ hG).invertible
    let e := ρ.dualInvariantsEquivOfProjection ρ.isProj_averageMap
      (fun g ↦ LinearMap.congr_fun (ρ.averageMap_comp_ρ g))
      fun _ hψ ↦ apply_averageMap_of_mem_invariants_dual hψ
    have he : ρ.invariants.dualRestrict ∘ₗ ρ.dual.invariants.subtype = e.toLinearMap := by
      ext
      simp [e, Submodule.dualRestrict_apply]
    rw [he]
    exact e.bijective
  · -- The order of an infinite group is `0`, which is invertible only in the zero ring.
    have : Subsingleton k := subsingleton_of_zero_eq_one (by simpa using hG)
    have := Module.subsingleton k ρ.dual.invariants
    have := Module.subsingleton k (Module.Dual k ρ.invariants)
    exact Function.bijective_of_subsingleton' _

/-- **The invariants of the dual are the dual of the invariants** when `|G|` is invertible in `k`.
Restricting functionals to the invariants identifies the invariant functionals with the `k`-dual of
`ρ.invariants`, by `Representation.dualRestrict_comp_subtype_bijective_of_isUnit_natCard`. -/
noncomputable def _root_.Representation.dualInvariantsEquivOfIsUnit (hG : IsUnit (Nat.card G : k))
    (ρ : Representation k G V) : ρ.dual.invariants ≃ₗ[k] Module.Dual k ρ.invariants :=
  LinearEquiv.ofBijective _ (ρ.dualRestrict_comp_subtype_bijective_of_isUnit_natCard hG)

/-- The equivalence `Representation.dualInvariantsEquivOfIsUnit` restricts an invariant functional
to the invariants. -/
@[simp]
theorem _root_.Representation.dualInvariantsEquivOfIsUnit_apply (hG : IsUnit (Nat.card G : k))
    (ρ : Representation k G V) (ψ : ρ.dual.invariants) (v : ρ.invariants) :
    ρ.dualInvariantsEquivOfIsUnit hG ψ v = ψ.val v :=
  (rfl)

/-- The inverse of `Representation.dualInvariantsEquivOfIsUnit` extends a functional on the
invariants. -/
@[simp]
theorem _root_.Representation.dualInvariantsEquivOfIsUnit_symm_apply_coe
    (hG : IsUnit (Nat.card G : k)) (ρ : Representation k G V) (φ : Module.Dual k ρ.invariants)
    (v : ρ.invariants) : ((ρ.dualInvariantsEquivOfIsUnit hG).symm φ).val v = φ v := by
  rw [← ρ.dualInvariantsEquivOfIsUnit_apply hG, LinearEquiv.apply_symm_apply]

end InvertibleOrder

section Finite

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
variable [Invertible (Nat.card G : k)]

/-- **The invariants of the dual have the `finrank` of the invariants**, whenever `|G|` is
invertible in `k`, by `Representation.dualInvariantsEquivOfIsUnit`. So the two spaces have the same
dimension if the invariants are finite-dimensional. Otherwise both `finrank`s are `0`, by
convention. -/
theorem finrank_invariants_dual (ρ : Representation k G V) :
    finrank k ρ.dual.invariants = finrank k ρ.invariants := by
  have hG : IsUnit (Nat.card G : k) := isUnit_of_invertible _
  rw [(ρ.dualInvariantsEquivOfIsUnit hG).finrank_eq, Subspace.dual_finrank_eq]

end Finite

end Representation

end TauCeti

/-! ### Coinvariants and invariant functionals -/

namespace Representation

open Module (finrank)

section CommRing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **The invariant functionals are the annihilator of the coinvariant kernel**: a functional is
invariant for `ρ.dual` exactly when it kills every `ρ g v - v`. -/
theorem dualAnnihilator_coinvariantsKer (ρ : Representation k G V) :
    (Coinvariants.ker ρ).dualAnnihilator = ρ.dual.invariants := by
  ext ψ
  rw [Submodule.mem_dualAnnihilator, TauCeti.Representation.mem_invariants_dual_iff]
  constructor
  · intro h g u
    have := h (ρ g u - u) (Coinvariants.sub_mem_ker g u)
    rwa [map_sub, sub_eq_zero] at this
  · intro h w hw
    rw [Coinvariants.ker] at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨g, u⟩, rfl⟩ := hx
      simp [h]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hx]

end CommRing

section Pairing

variable {k G X Y N : Type*} [CommRing k] [Group G] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [AddCommGroup N] [Module k N]

/-- An invariant pairing `B : Y × X → N` of two representations of `G` descends to a pairing between
the coinvariants of `X` and the invariants of `Y`. -/
noncomputable def coinvariantsPairing (σ : Representation k G Y) (ρ : Representation k G X)
    (B : Y →ₗ[k] X →ₗ[k] N) (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x) :
    ρ.Coinvariants →ₗ[k] σ.invariants →ₗ[k] N :=
  Coinvariants.lift ρ (B.domRestrict σ.invariants).flip fun g ↦ by
    ext x y
    simpa [(σ.mem_invariants y).mp y.property g] using hB g y x

/-- The class of `x` pairs with an invariant `y` as `x` does. -/
@[simp]
theorem coinvariantsPairing_mk_apply (σ : Representation k G Y) (ρ : Representation k G X)
    (B : Y →ₗ[k] X →ₗ[k] N) (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x) (x : X)
    (y : σ.invariants) :
    coinvariantsPairing σ ρ B hB (Coinvariants.mk ρ x) y = B y x := by
  simp [coinvariantsPairing]

/-- If an invariant pairing identifies `Y` with the linear maps `X → N`, then it identifies the
invariants of `Y` with the linear maps out of the coinvariants of `X`. -/
theorem coinvariantsPairing_flip_bijective (σ : Representation k G Y) (ρ : Representation k G X)
    {B : Y →ₗ[k] X →ₗ[k] N} (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x)
    (hb : Function.Bijective B) :
    Function.Bijective (coinvariantsPairing σ ρ B hB).flip := by
  refine ⟨fun y y' h ↦ Subtype.ext (hb.injective (LinearMap.ext fun x ↦ ?_)), fun f ↦ ?_⟩
  · simpa using LinearMap.congr_fun h (Coinvariants.mk ρ x)
  · obtain ⟨y, hy⟩ := hb.surjective (f ∘ₗ Coinvariants.mk ρ)
    have hy' (x : X) : B y x = f (Coinvariants.mk ρ x) := by rw [hy, LinearMap.comp_apply]
    have hyσ : y ∈ σ.invariants := (σ.mem_invariants y).mpr fun g ↦
      hb.injective <| LinearMap.ext fun x ↦ by
        have h := hB g y (ρ g⁻¹ x)
        rwa [self_inv_apply, hy' (ρ g⁻¹ x), Coinvariants.mk_self_apply, ← hy'] at h
    exact ⟨⟨y, hyσ⟩, Coinvariants.hom_ext (LinearMap.ext fun x ↦ by simp [hy'])⟩

/-- Suppose an invariant pairing identifies `Y` with the dual of `X`. The induced map from
the coinvariants of `X` to the dual of the invariants of `Y` is bijective exactly when the
coinvariants are reflexive. -/
theorem coinvariantsPairing_bijective_iff (σ : Representation k G Y) (ρ : Representation k G X)
    {B : Y →ₗ[k] X →ₗ[k] k} (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x)
    (hb : Function.Bijective B) :
    Function.Bijective (coinvariantsPairing σ ρ B hB) ↔ Module.IsReflexive k ρ.Coinvariants := by
  have h := coinvariantsPairing_flip_bijective σ ρ hB hb
  constructor
  · intro h'
    let : (coinvariantsPairing σ ρ B hB).IsPerfPair := ⟨h', h⟩
    exact Module.IsReflexive.of_isPerfPair (coinvariantsPairing σ ρ B hB)
  · intro h'
    exact (LinearMap.IsPerfPair.of_bijective _ h).bijective_right

variable {B : Y →ₗ[k] X →ₗ[k] k}

/-- The map from the coinvariants of `X` to the dual of the invariants of `Y` is the evaluation map
of the coinvariants into their double dual, followed by an isomorphism. -/
private theorem coinvariantsPairing_eq_dualMap_comp_eval (σ : Representation k G Y)
    (ρ : Representation k G X) (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x)
    (hb : Function.Bijective B) :
    coinvariantsPairing σ ρ B hB =
      (LinearEquiv.ofBijective _ (coinvariantsPairing_flip_bijective σ ρ hB hb)).dualMap.toLinearMap
        ∘ₗ Module.Dual.eval k ρ.Coinvariants := by
  refine LinearMap.ext fun c ↦ LinearMap.ext fun y ↦ ?_
  simp

/-- **Coinvariants modulo torsion embed into the dual of the invariants.** Let an invariant pairing
identify `Y` with the dual of a module `X` over a domain `k`, and let the coinvariants of `X` modulo
torsion be finitely generated. Then the kernel of the map from the coinvariants of `X` to the dual
of the invariants of `Y` is the torsion of the coinvariants. The group `G` is arbitrary. -/
theorem ker_coinvariantsPairing_eq_torsion [IsDomain k]
    (σ : Representation k G Y) (ρ : Representation k G X)
    [Module.Finite k (ρ.Coinvariants ⧸ Submodule.torsion k ρ.Coinvariants)]
    (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x) (hb : Function.Bijective B) :
    LinearMap.ker (coinvariantsPairing σ ρ B hB) = Submodule.torsion k ρ.Coinvariants := by
  rw [coinvariantsPairing_eq_dualMap_comp_eval σ ρ hB hb, LinearEquiv.ker_comp,
    TauCeti.Module.Dual.ker_eval_eq_torsion]

/-- Let an invariant pairing identify `Y` with the dual of `X`. If the coinvariants of `X` modulo
torsion are reflexive, then every functional on the invariants of `Y` is the pairing with a
coinvariant class of `X`. The hypothesis holds for finitely generated `X` over a principal ideal
domain. -/
theorem coinvariantsPairing_surjective
    (σ : Representation k G Y) (ρ : Representation k G X)
    [Module.IsReflexive k (ρ.Coinvariants ⧸ Submodule.torsion k ρ.Coinvariants)]
    (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x) (hb : Function.Bijective B) :
    Function.Surjective (coinvariantsPairing σ ρ B hB) := by
  rw [coinvariantsPairing_eq_dualMap_comp_eval σ ρ hB hb, LinearMap.coe_comp]
  exact (LinearEquiv.surjective _).comp
    (TauCeti.Module.Dual.eval_surjective_of_isReflexive_quotient_torsion k ρ.Coinvariants)

/-- **Coinvariants modulo torsion are the dual of the invariants.** Let an invariant pairing
identify `Y` with the dual of `X`, and let the coinvariants of `X` modulo torsion be reflexive. Then
`Representation.coinvariantsPairing` induces an isomorphism from the coinvariants of `X` modulo
torsion to the dual of the invariants of `Y`. The hypothesis holds for finitely generated `X` over a
principal ideal domain. -/
noncomputable def coinvariantsQuotTorsionEquiv
    (σ : Representation k G Y) (ρ : Representation k G X)
    [Module.IsReflexive k (ρ.Coinvariants ⧸ Submodule.torsion k ρ.Coinvariants)]
    (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x) (hb : Function.Bijective B) :
    (ρ.Coinvariants ⧸ Submodule.torsion k ρ.Coinvariants) ≃ₗ[k] Module.Dual k σ.invariants :=
  -- The invariants of `Y` are the dual of the coinvariants, and so of the coinvariants modulo
  -- torsion, which are reflexive.
  (Module.evalEquiv k _).trans
    ((LinearEquiv.ofBijective _ (coinvariantsPairing_flip_bijective σ ρ hB hb)).trans
      (LinearEquiv.ofBijective _ (TauCeti.bijective_lcomp_mkQ_torsion (N := k))).symm).dualMap

/-- The isomorphism `coinvariantsQuotTorsionEquiv` is induced by `coinvariantsPairing`. -/
@[simp]
theorem coinvariantsQuotTorsionEquiv_mk
    (σ : Representation k G Y) (ρ : Representation k G X)
    [Module.IsReflexive k (ρ.Coinvariants ⧸ Submodule.torsion k ρ.Coinvariants)]
    (hB : ∀ g y x, B (σ g y) (ρ g x) = B y x) (hb : Function.Bijective B) (c : ρ.Coinvariants) :
    coinvariantsQuotTorsionEquiv σ ρ hB hb (Submodule.Quotient.mk c) =
      coinvariantsPairing σ ρ B hB c := by
  refine LinearMap.ext fun y ↦ ?_
  have h := LinearMap.congr_fun ((LinearEquiv.ofBijective _
    (TauCeti.bijective_lcomp_mkQ_torsion (M := ρ.Coinvariants) (N := k) (S := k))).apply_symm_apply
      ((coinvariantsPairing σ ρ B hB).flip y)) c
  rw [LinearEquiv.ofBijective_apply, LinearMap.lcomp_apply, Submodule.mkQ_apply] at h
  simpa [coinvariantsQuotTorsionEquiv] using h

/-- The integers with the sign action of `ℤˣ`: the coinvariants are `ℤ/2`, but no nonzero functional
is invariant. So the pairing with the invariant functionals is not injective, and the torsion in
`Representation.ker_coinvariantsPairing_eq_torsion` can be nonzero. -/
example : ¬ Function.Injective
    (coinvariantsPairing (ofDistribMulAction ℤ ℤˣ ℤ).dual (ofDistribMulAction ℤ ℤˣ ℤ)
      LinearMap.id fun g ψ x ↦ by
        rw [LinearMap.id_apply, LinearMap.id_apply, dual_apply, Module.Dual.transpose_apply,
          LinearMap.comp_apply, inv_self_apply]) := by
  intro h
  have h1 : Coinvariants.mk (ofDistribMulAction ℤ ℤˣ ℤ) 1 = 0 := by
    refine h (LinearMap.ext fun ψ ↦ ?_)
    have := TauCeti.Representation.mem_invariants_dual_iff.mp ψ.property (-1) 1
    rw [ofDistribMulAction_apply_apply, Units.neg_smul, one_smul, map_neg] at this
    rw [coinvariantsPairing_mk_apply, map_zero, LinearMap.zero_apply, LinearMap.id_apply]
    lia
  -- the class of `1` is not zero, because the coinvariant kernel of the sign action is `2ℤ`
  have hneg : ofDistribMulAction ℤ ℤˣ ℤ (-1) = -1 := LinearMap.ext fun x ↦ by
    rw [ofDistribMulAction_apply_apply, Units.neg_smul, one_smul, LinearMap.neg_apply,
      one_apply_eq_self]
  have hsign (u : ℤˣ) : ofDistribMulAction ℤ ℤˣ ℤ u = 1 ∨ ofDistribMulAction ℤ ℤˣ ℤ u = -1 :=
    (Int.units_eq_one_or u).imp (fun h ↦ by rw [h, map_one]) fun h ↦ by rw [h, hneg]
  rw [Coinvariants.mk_eq_zero, coinvariantsKer_eq_span_two_smul_top hsign hneg,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨v, -, hv⟩ := h1
  rw [smul_eq_mul] at hv
  lia

end Pairing

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V]

/-- **The coinvariants have the rank of the invariant functionals**, for any group `G`, if the
coinvariants `V ⧸ ⟨ρ g v - v⟩` modulo their torsion are free. This holds for every representation
over a field, and for a finitely generated module over a principal ideal domain. -/
theorem finrank_coinvariants_eq_finrank_invariants_dual (ρ : Representation k G V)
    [Module.Free k (ρ.Coinvariants ⧸ Submodule.torsion k ρ.Coinvariants)] :
    finrank k ρ.Coinvariants = finrank k ρ.dual.invariants := by
  rw [← dualAnnihilator_coinvariantsKer,
    ← TauCeti.Module.dual_finrank_eq_of_free_quotient_torsion]
  -- `ρ.Coinvariants` is by definition the quotient `V ⧸ Coinvariants.ker ρ`.
  exact (Coinvariants.ker ρ).dualQuotEquivDualAnnihilator.finrank_eq

end Representation

/-! ### Intertwiners in both directions -/

namespace Representation

/-- If the `k`-module `Hom_k(V, W)` is reflexive (for instance, finitely generated and projective),
then the intertwining maps from `ρ` to `σ` and those from the dual of `Hom_k(ρ, σ)` to the trivial
representation on `k` have the same rank: both spaces are the invariants of `Hom_k(ρ, σ)`. -/
theorem finrank_intertwiningMap_dual_linHom {k G V W : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Module.IsReflexive k (V →ₗ[k] W)] (ρ : Representation k G V) (σ : Representation k G W) :
    Module.finrank k (IntertwiningMap (linHom ρ σ).dual (trivial k G k)) =
      Module.finrank k (IntertwiningMap ρ σ) := by
  rw [← (invariantsEquivIntertwiningMap _ _).finrank_eq,
    ← (invariantsEquivIntertwiningMap ρ σ).finrank_eq, linHom_trivial_eq_dual,
    ← (dualDualEquiv (linHom ρ σ)).invariantsLinearEquiv.finrank_eq]

variable {k G V W : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] [FiniteDimensional k V] [FiniteDimensional k W]

/-- **`Dual W ⊗ V` is the dual of `Dual V ⊗ W`** as representations,
`η ⊗ v ↦ (ξ ⊗ w ↦ ξ v · η w)`: the duality of tensor products `TensorProduct.dualDistribEquiv`
after the double-dual identification `Module.evalEquiv`. -/
noncomputable def dualTprodEquivDualDualTprod (ρ : Representation k G V)
    (σ : Representation k G W) :
    (tprod (dual σ) ρ).Equiv (dual (tprod (dual ρ) σ)) :=
  .mk ((_root_.TensorProduct.comm k _ _).trans
      ((_root_.TensorProduct.congr (Module.evalEquiv k V) (LinearEquiv.refl k _)).trans
        (_root_.TensorProduct.dualDistribEquiv k (Module.Dual k V) W))) fun g => by
    refine _root_.TensorProduct.ext' fun η v => _root_.TensorProduct.ext' fun ξ w => ?_
    simp [dual_apply, Module.Dual.transpose_apply, _root_.TensorProduct.dualDistribEquiv, mul_comm]

/-- The equivalence `dualTprodEquivDualDualTprod` sends a pure tensor to the functional obtained
by evaluating the two dual factors. -/
@[simp]
theorem dualTprodEquivDualDualTprod_tmul_apply (ρ : Representation k G V)
    (σ : Representation k G W) (η : Module.Dual k W) (v : V) (ξ : Module.Dual k V) (w : W) :
    dualTprodEquivDualDualTprod ρ σ (η ⊗ₜ[k] v) (ξ ⊗ₜ[k] w) = ξ v * η w := by
  simp [dualTprodEquivDualDualTprod, _root_.TensorProduct.dualDistribEquiv, mul_comm]

end Representation

/-! ### Duals of internal tensor products -/

namespace Representation

section TprodDual

variable {k G V W : Type*} [CommSemiring k] [Group G]
  [AddCommMonoid V] [Module k V] [AddCommMonoid W] [Module k W]
  [Module.Finite k V] [Module.Projective k V] [Module.Finite k W] [Module.Projective k W]

/-- **Duals of internal tensor products.** For finite projective modules, the internal tensor
product of the duals is the dual of the internal tensor product, through
`TensorProduct.dualDistribEquiv`, which sends `f ⊗ g` to the linear form
`v ⊗ w ↦ f v * g w`. This is the diagonal restriction of
`Representation.externalTensorDual`: the internal tensor product is the external one
restricted along the diagonal `G → G × G` (`Representation.externalTensor_comp_diag`), so the
equivariance is the one `Representation.externalTensorDual` already carries. -/
noncomputable def tprodDual (ρ : Representation k G V) (σ : Representation k G W) :
    Equiv (ρ.dual.tprod σ.dual) (ρ.tprod σ).dual :=
  .mk ((ρ.externalTensorDual σ).res ((MonoidHom.id G).prod (MonoidHom.id G))).toLinearEquiv
    fun g ↦ by
      rw [← externalTensor_comp_diag ρ.dual σ.dual, ← externalTensor_comp_diag ρ σ,
        dual_comp]
      exact ((ρ.externalTensorDual σ).res
        ((MonoidHom.id G).prod (MonoidHom.id G))).isIntertwining' g

@[simp]
theorem tprodDual_tmul_apply_tmul (ρ : Representation k G V) (σ : Representation k G W)
    (f : Module.Dual k V) (g : Module.Dual k W) (v : V) (w : W) :
    ρ.tprodDual σ (f ⊗ₜ g) (v ⊗ₜ w) = f v * g w := by
  simp [tprodDual]

@[simp]
theorem toLinearEquiv_tprodDual (ρ : Representation k G V) (σ : Representation k G W) :
    (ρ.tprodDual σ).toLinearEquiv = TensorProduct.dualDistribEquiv k V W := by
  refine LinearEquiv.toLinearMap_injective ?_
  refine TensorProduct.ext' fun f g ↦ LinearMap.ext fun x ↦
    TensorProduct.inductionOn x (fun v w ↦ by
      simp [tprodDual_tmul_apply_tmul]) fun x y hx hy ↦ by
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy

end TprodDual

end Representation

/-! ### The dual of a line -/

namespace Representation

variable {k G V : Type*} [CommSemiring k] [Group G] [AddCommMonoid V] [Module k V]
  [Module.Invertible k V]

/-- **The dual of a line tensored with the line is trivial.** For a representation on an
invertible module, such as a line over a field (`Module.Invertible.of_finrank_eq_one`), the
contraction `Dual V ⊗ V ≃ k`, `f ⊗ v ↦ f v` (`Module.Invertible.linearEquiv`), is an equivalence
onto the trivial representation. -/
noncomputable def dualTprodEquivTrivial (ρ : Representation k G V) :
    (tprod (dual ρ) ρ).Equiv (trivial k G k) :=
  .mk (Module.Invertible.linearEquiv k V) fun g ↦
    _root_.TensorProduct.ext' fun f v ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, tprod_apply, TensorProduct.map_tmul,
        LinearEquiv.coe_toLinearMap, Module.Invertible.linearEquiv_tmul, dual_apply,
        Module.Dual.transpose_apply, trivial_apply]
      rw [inv_self_apply]

@[simp]
theorem dualTprodEquivTrivial_tmul (ρ : Representation k G V) (f : Module.Dual k V) (v : V) :
    dualTprodEquivTrivial ρ (f ⊗ₜ v) = f v :=
  Module.Invertible.linearEquiv_tmul f v

end Representation

namespace FDRep

open CategoryTheory Module

universe u

variable {k G : Type u} [Field k] [Group G]

/-- **The intertwiners `X → Y` are as many as the invariants of `Dual X ⊗ Y`**: Mathlib's
contraction `Representation.Equiv.dualTensorHom` identifies `Dual X ⊗ Y` with `Hom_k(X, Y)` as
representations, whose invariants are the intertwiners
(`Representation.linHom.invariantsEquivFDRepHom`). -/
theorem finrank_invariants_dual_tprod (X Y : FDRep k G) :
    finrank k (Representation.invariants (V := TensorProduct k (Module.Dual k X) Y)
      (Representation.tprod (Representation.dual X.ρ) Y.ρ)) = finrank k (X ⟶ Y) :=
  ((Representation.Equiv.dualTensorHom X.ρ Y.ρ).invariantsLinearEquiv.trans
    (Representation.linHom.invariantsEquivFDRepHom X Y)).finrank_eq

/-- **There are as many intertwiners `X → Y` as `Y → X`** when `|G|` is invertible in `k`. The
intertwiners `X → Y` are the invariants of `Dual X ⊗ Y`, and those `Y → X` the invariants of its
dual `Dual Y ⊗ X` (`Representation.dualTprodEquivDualDualTprod`), which are as many
(`TauCeti.Representation.finrank_invariants_dual`). Over a semisimple group algebra this is the
symmetry of the multiplicity pairing of `X` and `Y`. -/
theorem finrank_hom_comm [Invertible (Nat.card G : k)] (X Y : FDRep k G) :
    finrank k (X ⟶ Y) = finrank k (Y ⟶ X) := by
  rw [← finrank_invariants_dual_tprod X Y, ← finrank_invariants_dual_tprod Y X,
    (Representation.Equiv.invariantsLinearEquiv (V := TensorProduct k (Module.Dual k Y) X)
      (Representation.dualTprodEquivDualDualTprod X.ρ Y.ρ)).finrank_eq,
    TauCeti.Representation.finrank_invariants_dual (V := TensorProduct k (Module.Dual k X) Y)]

end FDRep
